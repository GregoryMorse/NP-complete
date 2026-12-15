// Gate symbols follow the stored circuit, including explicit inversion nodes.
// Values come from the selected input witness. Missing signals stay unknown.
function gateSignals(p,word){
  const n=p.ninputs, gates=p.gates, levels=[Array.from({length:n},(_,i)=>i)];
  const depth=Array(n).fill(0), signal=Array.from({length:n},(_,i)=>word?.[i]);
  for(const [op,args] of gates){
    const inputs=args.map(v=>signal[v]), level=1+Math.max(0,...args.map(v=>depth[v]));
    (levels[level]??=[]).push(depth.length);
    depth.push(level);
    signal.push(op==='true'?true:op==='false'?false:
      op==='and'&&inputs.includes(false)?false:op==='or'&&inputs.includes(true)?true:
      inputs.includes(undefined)?undefined:op==='and'?true:op==='or'?false:
      op==='not'?!inputs[0]:inputs[0]!==inputs[1]);
  }
  return {signal,levels,depth};
}
function gateDiagram(p,word){
  const {signal,levels,depth}=gateSignals(p,word);
  const n=p.ninputs,gates=p.gates;
  const label=i=>i<n?scaleVariable(i+1):'g'+(i-n);
  const bit=x=>x==null?'?':String(Number(x));
  const color=x=>x==null?'#74809b':x?'#00846f':'#9a5860';
  const constant=typeof p.output==='boolean';
  const span=Math.max(2,levels.length), widest=Math.max(1,...levels.map(a=>a.length));
  const width=Math.max(540,198+132*(span-1)), height=Math.max(330,102*widest+56);
  const gap=(width-(span===2?310:212))/(span-1), pos=[];
  levels.forEach((ids,d)=>ids.forEach((v,i)=>{
    const step=Math.min(130,(height-38)/ids.length);
    pos[v]=[d?74+d*gap:48,height/2+step*(i-(ids.length-1)/2)];
  }));
  const ink='#39386e';
  const shapes={
    and:'M-31 -25H1A25 25 0 0 1 1 25H-31Z',
    not:'M-26 -23L17 0L-26 23Z',
    or:'M-31 -25Q10 -26 30 0Q10 26 -31 25Q-12 0 -31 -25Z',
    xor:'M-31 -25Q10 -26 30 0Q10 26 -31 25Q-12 0 -31 -25Z'
  };
  let links='', nodes='';
  function wire(from,to,value,lane,skip){
    const [x,y]=from,[u,v]=to;
    const d=y===v&&!skip?`M${x} ${y}H${u}`:skip?`M${x} ${y}h13V${lane}H${u-14}V${v}H${u}`:
      `M${x} ${y}H${lane}V${v}H${u}`;
    links+=`<path d="${d}" fill="none" stroke="${color(value)}" stroke-width="2.2" stroke-linejoin="round"/>`;
  }
  function tag(x,y,text,value){
    return `<g transform="translate(${x},${y})"><rect x="-33" y="-16" width="66" height="32" rx="8" fill="white" stroke="${color(value)}" stroke-width="1.6"/>
      <text x="-10" y="5" font-weight="600">${text}</text><text x="19" y="5" fill="${color(value)}" font-weight="750">${bit(value)}</text></g>`;
  }
  for(const [i,[x,y]] of pos.entries()){
    if(i<n){
      nodes+=`<g data-lit="${i+1}" tabindex="0"><title>Input ${label(i)}</title>${tag(x,y,label(i),signal[i])}</g>`;
      continue;
    }
    const [op,ids]=gates[i-n], neg=op==='not', parity=op==='xor';
    const args=Array.from(ids).sort((a,b)=>pos[a][1]-pos[b][1]);
    args.forEach((j,k)=>{
      const [a,b]=pos[j], dy=(k-(args.length-1)/2)*Math.min(25,40/args.length);
      const left=x-(op==='and'?31:neg?26:21.5+9.5*(dy/25)**2);
      // Keep a bypass in the nearest open channel above or below the intervening gates.
      const skip=depth[i]-depth[j]>1;
      const lane=b>height/2?height-12-5*(j%4):12+5*(j%4);
      wire([a+33,b],[left,y+dy],signal[j],skip?lane:left-24+dy*.43,skip);
    });
    const shape=shapes[op]?`<path d="${shapes[op]}" fill="#f3f2ff"/>`:
      '<rect x="-28" y="-20" width="56" height="40" rx="6" fill="#f3f2ff"/>';
    nodes+=`<g data-gate="${op}" transform="translate(${x},${y})"><title>${label(i)} = ${op.toUpperCase()}(${args.map(label).join(', ')})</title>
      <g stroke="${ink}" stroke-width="2.4" fill="none" stroke-linejoin="round">
        <path stroke="${color(signal[i])}" d="M${neg?27:op==='and'?26:shapes[op]?30:28} 0H33"/>
        ${shape}${neg?'<circle cx="22" r="5" fill="white"/>':''}${parity?'<path d="M-39 -25Q-20 0 -39 25"/>':''}
      </g>
      <text font-size="12" font-weight="650" y="5" x="${neg?-10:0}">${neg?'':op.toUpperCase()}</text>
      <text y="-33" fill="#626982" font-size="13">${label(i)} = <tspan fill="${color(signal[i])}" font-weight="700">${bit(signal[i])}</tspan></text></g>`;
  }
  const value=constant?p.output:signal[p.output], end=width-48;
  const [x,y]=constant?[width/2,height/2]:pos[p.output];
  if(constant)nodes+=tag(x,y,'K',value);
  wire([x+33,y],[end-33,y],value,13,!constant&&depth[p.output]<levels.length-1);
  nodes+=tag(end,y,'Out',value);
  return `<svg class="plot schematic" role="img" aria-label="Logic gates and signal values" viewBox="0 0 ${width} ${height}" xmlns="http://www.w3.org/2000/svg" font-family="system-ui,sans-serif" text-anchor="middle" fill="${ink}" font-size="15">${links}${nodes}</svg>`+zoomTools();
}

function zoomTools(){
  return `<div class="zoom">${mini('minus','Zoom out','data-zoom="out"')}${mini('plus','Zoom in','data-zoom="in"')}${mini('fit','Reset view','data-zoom="fit"')}</div>`;
}

// Graph coordinates do not depend on the selected solution. The Hamiltonian
// compiler records row intervals in logical IDs, even after the triple split.
function portLevels(n,{stride,spans,clauses,inputs}){
  const pos=[], names=new Map(), pitch=246/spans.length;
  const maxWidth=Math.max(...spans.map(([,a,b])=>b-a+1));
  const radius=Math.min(11,pitch*.2,152/(maxWidth*stride));
  const place=(v,x,y)=>{
    for(let d=0;d<stride;d++)pos[stride*v+d]=[x+(d-(stride-1)/2)*radius*2.35,y];
  };
  let labels='';
  spans.forEach(([id,a,b],i)=>{
    const y=42+(i+.5)*pitch;
    const label=id<=inputs?scaleVariable(id):'a'+(id-inputs);
    labels+=`<text x="12" y="${y+4}" font-size="12" fill="${id<=inputs?'#5047cd':'#16796c'}">${label}</text>`;
    for(let v=a;v<=b;v++)place(v,60+322*(v-a)/(b-a),y);
  });
  const first=spans.at(-1)[2]+1, bridge=first+clauses.length;
  place(0,221,18);
  clauses.forEach((v,i)=>{
    const y=31+(i+.5)*248/clauses.length;
    place(v,470,y);
    labels+=`<text x="499" y="${y+4}" font-size="${Math.min(12,200/clauses.length)}" fill="#995112">C${i+1}</text>`;
    for(let d=0;d<stride;d++)names.set(stride*v+d,'C'+(i+1));
  });
  for(let i=1;i<=spans.length;i++)place(bridge+i-1,221,42+i*pitch);
  if(pos.length+1===n)pos.push([221,315]);
  if(pos.length!==n||pos.includes(undefined))return null;
  return {pos,labels,radius,names,seam:stride*(bridge+spans.length)-1};
}

// Directed acyclic graphs follow their topological layers. Inside cycles and
// undirected components, use distance from a stable root.
function graphLevels(n,edges,directed){
  const next=Array.from({length:n},()=>[]), indeg=Array(n).fill(0);
  for(const [a,b] of edges){next[a].push(b);indeg[b]++;if(!directed)next[b].push(a)}
  const depth=Array(n).fill(0),queue=[];
  if(directed){
    indeg.forEach((d,i)=>{if(!d)queue.push(i)});
    for(const a of queue)for(const b of next[a]){
      depth[b]=Math.max(depth[b],depth[a]+1);
      if(!--indeg[b])queue.push(b);
    }
  }
  if(queue.length<n){
    depth.fill(-1);
    for(let root=0;root<n;root++){
      if(depth[root]>=0)continue;
      depth[root]=0;
      const bfs=[root];
      for(const a of bfs)for(const b of next[a])if(depth[b]<0){depth[b]=depth[a]+1;bfs.push(b)}
    }
  }
  const levels=Array.from({length:Math.max(...depth)+1},()=>[]);
  depth.forEach((d,i)=>levels[d].push(i));
  const pos=[], radius=Math.min(17,188/levels.length,115/Math.max(...levels.map(r=>r.length)));
  levels.forEach((row,j)=>row.forEach((v,i)=>{
    pos[v]=[levels.length===1?270:38+464*j/(levels.length-1),30+260*(i+.5)/row.length];
  }));
  return {pos,radius,labels:'',names:new Map()};
}

function viewChoices(obj,w,opts){
  const p=obj.fields;
  if(!opts.trimmed&&isMatching(obj)&&smallMatching(p))return [['matching','Three parts'],['table','Triples']];
  if(!opts.trimmed&&setModels.has(obj.model)&&smallSets(p))return [['incidence','Incidence'],['table','Sets']];
  if(opts.ports?.kind==='digits'&&fitsDigits(opts.ports))return [['digits','Digit columns'],['table','Items']];
  if(obj.model==='CircuitSAT'){
    const fits=p.ninputs+p.gates.length<=44&&p.gates.every(([,args])=>args.length<=8);
    return fits?[['gates','Gates'],['table','Wire table']]:[];
  }
  const g=p.graph?.fields||(obj.model==='Graph'?p:null);
  if(!g||g.nvertices<3)return [];
  const n=g.nvertices, ports=opts.ports;
  const choices=[];
  if(ports?.kind==='choices'&&p.kind!=='clique'&&ports.inputs<=4&&ports.rows.length<=3&&
     ports.rows.every(r=>r.length<=3))choices.push(['choices','Variable & clause blocks']);
  if(ports?.kind==='square'&&ports.copies&&!opts.trimmed)choices.push(['square','Wire gadget']);
  if(ports?.kind==='rows'&&ports.spans.length<=14&&w&&n>20)choices.push(['rows','Tour rows']);
  if(ports?.kind==='rows'&&ports.spans.length<=28&&n<=800)choices.push(['levels','Gadget layers']);
  if(ports?.kind==='palette'||opts.starts)choices.push(['auto','Gadget']);
  if(n<=120&&!choices.some(([key])=>key==='levels'))choices.push(['levels','Levels']);
  if(n<=120||ports?.kind==='rows'||ports?.kind==='square')choices.push(['graph',w&&['Graph','HamiltonianPath','STPath','LongestWalk'].includes(obj.model)?'Tour order':'Graph']);
  if(!choices.length)return [];
  if(!ports&&obj.model!=='Graph'&&!['HamiltonianPath','STPath','LongestWalk'].includes(obj.model))choices.reverse();
  return choices;
}

// Read one private square from the exported adjacency. Keep the actual IDs
// so the same five vertices can also be inspected in the full graph.
function squareView(graph,word,ports,index){
  const c=ports.base+3*index,u=c+1,v=c+2;
  const edges=graph.edges.filter(e=>e.some(x=>x>=c&&x<=v));
  const links=edges.flat().filter(x=>x<ports.base);
  const a=links.find(x=>links.indexOf(x)===links.lastIndexOf(x));
  const b=links.find(x=>x!==a), opposite=edges.some(e=>e.includes(b)&&e.includes(c));
  // Keep the outside bits fixed and optimize only the two private helpers.
  // With no displayed witness, show the adverse case where flipping earns a point.
  const ref=word?Number(word[b]):0, desired=ref^Number(opposite);
  const contact=word?Number(word[a]):desired;
  function best(clone){
    let high=-1, ways=0;
    for(let bits=0;bits<4;bits++){
      const side={[a]:contact,[b]:ref,[c]:clone,[u]:bits&1,[v]:bits>>1};
      const value=edges.reduce((s,[i,j])=>s+Number(side[i]!==side[j]),0);
      if(value>high){high=value;ways=1}
      else if(value===high)ways++;
    }
    return {high,ways};
  }
  const right=best(desired), wrong=best(1-desired);
  const bar=(y,label,{high,ways},fill)=>`<g transform="translate(22,${y})" data-best="${high}" data-ways="${ways}">
    <title>${label} · ${ways} maximizing helper ${ways===1?'assignment':'assignments'}</title>
    <text x="0" y="4" text-anchor="start" fill="#404961">${label}</text>
    ${Array.from({length:5},(_,i)=>`<rect x="${76+i*19}" y="-7" width="16" height="13" rx="3" fill="${i<high?fill:'#e5e9f4'}"/>`).join('')}
    <text x="187" y="4" fill="#263250" font-weight="700">${high}</text></g>`;
  const tally=`<g data-square-score="${right.high-wrong.high}">
    <text x="22" y="34" text-anchor="start" font-weight="650" fill="#263250">${word?'Best local cut':'Adverse case'} · 5 edges</text>
    ${bar(59,'Required',right,'#008671')}${bar(84,'Flipped',wrong,'#af4c87')}</g>`;
  const pos=new Map([[a,[68,163]],[c,[212,163]]]);
  pos.set(opposite?b:u,[330,70]);
  pos.set(opposite?v:b,[448,163]);
  pos.set(opposite?u:v,[330,256]);
  const lines=edges.map(([i,j])=>{
    const [x,y]=pos.get(i),[s,t]=pos.get(j);
    const active=word&&word[i]!==word[j], soft=i===a||j===a;
    return `<path d="M${x} ${y}L${s} ${t}" stroke="${active?'#008671':'#9ba6c2'}" stroke-width="3" ${soft?'stroke-dasharray="6 4"':''}/>`;
  }).join('');
  const dots=[...pos].map(([i,[x,y]])=>{
    const role=i===a?'Contact':i===b?'Reference':i===c?'Clone':'';
    const color=word?colors[Number(word[i])]:'#66718d';
    return `<g data-node="${i}" transform="translate(${x},${y})">
      <title>Vertex ${i}${word?' · side '+Number(word[i]):''}</title>
      <circle r="19" fill="${color}" stroke="#fff" stroke-width="2"/>
      <text y="5" fill="white" font-weight="650">${i}</text>
      <text y="${y===70?-28:39}" fill="#3c4561">${role}</text></g>`;
  }).join('');
  return `<svg class="plot" role="img" aria-label="Private square and one contact edge. Best score ${right.high}, or ${wrong.high} with the clone flipped." viewBox="0 0 540 330" xmlns="http://www.w3.org/2000/svg" font-family="system-ui,sans-serif" text-anchor="middle" font-size="14">
    ${tally}${lines}${dots}<text x="270" y="310" fill="#404961">Clone ${c} must ${opposite?'oppose':'match'} vertex ${b} · dashed edge scores if cut</text></svg>`;
}
