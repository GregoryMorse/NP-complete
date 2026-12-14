// Rendering is separate from the model codec. Never turn untrusted strings into HTML.
const $ = id => document.getElementById(id);
const esc = value => String(value).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const symbols = {
  gadget:'M4 5h6v6H4zM14 13h6v6h-6zM7 11v5h7M17 13V8h-7',
  upload:'M12 16V3m-5 5 5-5 5 5M4 16v5h16v-5',
  proof:'M3 5h7l2 2 2-2h7v14h-7l-2 2-2-2H3zM12 7v14M6 9h3M15 9h3M6 13h3M15 13h3',
  link:'M10 13a5 5 0 0 0 7 0l3-3a5 5 0 0 0-7-7l-2 2M14 11a5 5 0 0 0-7 0l-3 3a5 5 0 0 0 7 7l2-2',
  out:'M14 4h6v6M20 4 9 15M11 5H5a1 1 0 0 0-1 1v13a1 1 0 0 0 1 1h13a1 1 0 0 0 1-1v-6',
  swap:'M3 8h18l-5-5M21 16H3l5 5',copy:'M9 9h12v12H9zM5 15H3V3h12v2',
  help:'M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0M9 9a3 3 0 1 1 4 3l-1 2M12 17v.1',
  close:'M5 5 19 19M19 5 5 19',download:'M12 3v12m-5-5 5 5 5-5M4 16v5h16v-5',
  prev:'M15 5 8 12l7 7',next:'M9 5l7 7-7 7',arrow:'M3 12h17M14 6l6 6-6 6',
  plus:'M4 12h16M12 4v16',minus:'M4 12h16',fit:'M9 4H4v5m11-5h5v5M4 15v5h5m6 0h5v-5'
};
const icon = name => `<svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.85" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="${symbols[name]}"/></svg>`;
const mini = (name,title,attr) => `<button ${attr} title="${title}" aria-label="${title}">${icon(name)}</button>`;
const strip = id => id.replace(/^normalized-/,'');
const special = {'sat':'SAT','3sat':'3SAT','1-in-3sat':'1-in-3SAT','nae-3sat':'NAE-3SAT',
 'positive-1-in-3sat':'Positive 1-in-3SAT','positive-nae-3sat':'Positive NAE-3SAT',
 'circuit-sat':'Circuit SAT','maxsat':'MaxSAT','weighted-partial-maxsat':'Weighted Partial MaxSAT',
 'binary-ilp':'Binary ILP','tsp':'Traveling Salesman (TSP)','x3c':'Exact Cover by 3-Sets (X3C)',
 'binary-csp':'Binary CSP','finite-csp':'Finite CSP','3-coloring':'3-Coloring',
 'list-3-coloring':'List 3-Coloring','precoloring-extension-3':'Precoloring Extension (3)',
 'pseudo-boolean-sat':'Pseudo-Boolean SAT','qubo-threshold':'QUBO Threshold','max-cut':'Max-Cut',
 'st-directed-hamiltonian-path':'s–t Directed Hamiltonian Path','3-dimensional-matching':'3D Matching',
 'perfect-3-dimensional-matching':'Perfect 3D Matching'};
function title(id){
  const k=strip(id);
  return (k===id?'':'Normalized ')+(special[k]||k.split('-').map(t=>t[0].toUpperCase()+t.slice(1)).join(' '));
}
const colors=['#5145c4','#008671','#d85639','#436cb4','#994fad','#916000'];
const num=(n,s)=>`${n.toLocaleString('en-US')} ${s}${n===1?'':s==='vertex'?'':'s'}`;
const plural=(n,s)=>s==='vertex'&&n!==1?n.toLocaleString('en-US')+' vertices':num(n,s);
const smallText = (t,n=110) => String(t).length>n?String(t).slice(0,n)+'…':String(t);
const note = t=>`<div class="note">${esc(t)}</div>`;
const chip = (t,active=false)=>`<span class="chip ${active?'yes':''}">${esc(t)}</span>`;
const empty = text => `<div class="viewport"><div class="center">${note(text)}</div></div>`;
const table = (heads,rows,on=[])=>`<table><thead><tr>${heads.map(h=>'<th>'+esc(h)+'</th>').join('')}</tr></thead><tbody>${rows.map((r,i)=>`<tr class="${on[i]?'hit':''}">${r.map(x=>'<td>'+esc(x)+'</td>').join('')}</tr>`).join('')}</tbody></table>`;
const crop=(total,shown) => total>shown?`<div class="warning">Preview of ${shown} of ${total.toLocaleString('en-US')}. Export for the complete instance.</div>`:'';
const symbol=lit=>`<span class="lit" tabindex="0" data-lit="${Math.abs(lit)}">${lit<0?'¬':''}x<sub>${Math.abs(lit)}</sub></span>`;
const scaleVariable = (i)=>'x'+String(i).split('').map(d=>'₀₁₂₃₄₅₆₇₈₉'[d]).join('');
const wrapMath=t=>`<div class="viewport"><div class="center">${t}</div></div>`;
function formula(p,kind,word){
  const slots=kind==='TripleFormula', rows=p.clauses, op=slots?', ':' ∨ ';
  const name=slots?(p.kind.includes('nae')?'NAE':'ExactlyOne'):'';
  const expr=rows.slice(0,40).map(row=>{
    if(!row.length)return '⊥';
    const bits=row.slice(0,38).map(symbol).join(`<span class="op">${op}</span>`);
    return `<span>${name}(${bits}${row.length>38?' …':''})</span>`;
  }).join('<span class="op">∧</span>');
  const n=rows.reduce((s,c)=>s+c.length,0);
  const size=n>18?19:n>6||slots?24:35;
  const assignment=word?.length?`<div class="chips">${word.slice(0,15).map((b,i)=>`<span class="chip ${b?'yes':'no'}" data-lit="${i+1}">${scaleVariable(i+1)} = ${Number(b)}</span>`).join('')}${word.length>15?'…':''}</div>`:'';
  return crop(rows.length,40)+wrapMath(`<div class="formula" style="font-size:${size}px">${expr||'⊤'}</div>${!rows.length?note('Empty conjunction · always true'):''}${assignment}${p.kind?.startsWith('normalized')&&p.nvars?note('First variable pinned to 0'):''}`);
}

// Reproducible layout. Use explicit positions for the palette gadget, circular
// ordering for tours and a bounded spring layout for other small graphs.
function positions(n,edges,tour,binary){
  if(binary)return [[66,126],[77,241],[312,151],[294,42],[480,118],[431,241],[188,232],[126,42],[187,96],[308,289]];
  if(n===1)return [[270,160]];
  if(n===2)return [[172,160],[368,160]];
  const pts=Array.from({length:n},(_,i)=>{
    const a=2*Math.PI*i/n-Math.PI/2;
    return [Math.cos(a),Math.sin(a)];
  });
  if(tour){
    const sequence=tour.concat(Array.from({length:n},(_,i)=>i).filter(i=>!tour.includes(i)));
    const copy=pts.slice();
    sequence.forEach((v,i)=>{pts[v]=copy[i]});
  }else if(n>3&&n<85&&edges.length&&edges.length<n*4){
    for(let iter=0;iter<110;iter++){
      const delta=pts.map(()=>[0,0]);
      const move=(a,b,f)=>{
        for(let j=0;j<2;j++){const v=(pts[a][j]-pts[b][j])*f;delta[a][j]+=v;delta[b][j]-=v}
      };
      for(let a=0;a<n;a++)for(let b=0;b<a;b++){
        const d=(pts[a][0]-pts[b][0])**2+(pts[a][1]-pts[b][1])**2;
        move(a,b,.042/(.001+d));
      }
      for(const [a,b] of edges)move(a,b,-.31);
      pts.forEach((p,i)=>{
        const d=delta[i], len=Math.max(.001,Math.hypot(...d));
        for(let j=0;j<2;j++)p[j]+=(d[j]-.04*p[j])*Math.min(.5,.12*(1-iter/110)/len);
      });
    }
  }
  const limits=[0,1].map(j=>{const col=pts.map(p=>p[j]);return [Math.min(...col),Math.max(...col)]});
  return pts.map(p=>p.map((x,j)=>42+(x-limits[j][0])/Math.max(.0001,limits[j][1]-limits[j][0])*(j?240:456)));
}

// Read the actual tour in root order. In the undirected construction a
// forced in/middle/out triple contracts to a single logical vertex.
function logicalTour(stride,word){
  const cycle=stride===3&&word[1]!==1?[word[0],...word.slice(1).reverse()]:word;
  return cycle.filter((_,i)=>i%stride===0).map(v=>Math.floor(v/stride));
}
function tourRows({spans,clauses,stride,inputs},word){
  const path=logicalTour(stride,word);
  const ys=Math.min(35,244/spans.length);
  const items=spans.map(([id,left,right],i)=>{
    const start=path.indexOf(left),end=path.indexOf(right),forward=start<end;
    const detours=path.slice(Math.min(start,end),Math.max(start,end)+1)
      .filter(v=>clauses.includes(v)).map(v=>'C'+(clauses.indexOf(v)+1)).join('  ');
    const source=id<=inputs;
    const label=source?scaleVariable(id):'aux '+(id-inputs);
    const ink=source?'#5047cd':'#16796c';
    const a=forward?148:318,b=forward?318:148,d=forward?1:-1;
    return `<g transform="translate(0,${50+ys*i})" ${source?'data-lit="'+id+'" tabindex="0"':''}>
      <title>${label} · vertices ${stride*left}–${stride*(right+1)-1} · ${forward?'forward':'reverse'}</title>
      <rect x="12" y="${-ys*.44}" width="514" height="${ys*.88}" rx="6" fill="${source?'#ebeaff':'#eef4f7'}"/>
      <text x="24" fill="${ink}" font-weight="650">${label}</text><text x="101">${Number(forward)}</text>
      <path d="M${a} 0H${b}m${-7*d} -5l${7*d} 5l${-7*d} 5" stroke="${ink}" stroke-width="2.1" fill="none"/>
      <circle cx="${a}" r="3.3" fill="${ink}"/><text x="361" font-size="12">${detours||'–'}</text></g>`;
  }).join('');
  return `<svg class="plot tour" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 540 330" role="img"
    aria-label="Tour by variable row with traversal direction and constraint visits" font-family="system-ui,sans-serif"
    font-size="${Math.min(14,ys*.75)}" fill="#353c5e" dominant-baseline="middle">
    <g font-size="12" fill="#626b82"><text x="24" y="21">Row</text><text x="94" y="21">Bit</text>
      <text x="146" y="21">Traversal direction</text><text x="361" y="21">Visits</text></g>
    ${items}<text x="19" y="308" font-size="12">${spans.length} rows · ${clauses.length} constraints · ${stride===3?'Each logical vertex represents 3 vertices':'One vertex per logical position'}</text>
  </svg>`;
}

// Keep starts fixed across witnesses. A single block is a ring with
// a central root for cycles and no root for paths.
function ringPositions(n,cycle){
  if(n<=2)return positions(n,[],null,false);
  if(cycle&&n===3)return [[270,53],[430,245],[110,245]];
  const q=n-Number(cycle);
  const pts=cycle?[[270,165]]:[];
  for(let i=0;i<q;i++){
    const angle=2*Math.PI*i/q-Math.PI/2;
    pts.push([270+192*Math.cos(angle),165+111*Math.sin(angle)]);
  }
  return pts;
}

function network(graph,model,p,word,options={}){
  const {nvertices:total,edges,directed}=graph;
  if(!total)return empty('Empty graph · no vertices');
  const n=Math.min(options.ports?.spans?800:120,total);
  const visible=[];
  for(let i=0;i<edges.length&&visible.length<(options.ports?.spans?2200:750);i++){
    const [a,b]=edges[i];if(a<n&&b<n)visible.push([a,b,i]);
  }
  const binary=options.palette&&options.small&&n===10;
  const palette=options.palette;
  const color=['Coloring','ListColoring3','Precoloring3','CliquePartition'].includes(model);
  const path=['Graph','HamiltonianPath','STPath','TSP','LongestWalk'].includes(model);
  const edgeBits=model==='SteinerTree'||p.kind==='directed-feedback-arc-set';
  const subset=!edgeBits&&!color&&!path&&model!=='GraphMapping';
  const tour=path&&word&&word.length&&total===n?word:null;
  const level=options.view==='levels'&&((options.ports?.kind==='rows'&&total===n&&portLevels(n,options.ports))||graphLevels(n,visible,directed));
  const pos=level?level.pos:options.starts&&options.view!=='graph'?ringPositions(n,model==='Graph'):positions(n,visible,tour,binary&&options.view!=='graph');
  const r=level?level.radius:n>120?Math.max(.5,270/n):n<=12?18:n<22?13:n<40?9:n<75?6:4;
  const label=binary?['F','T','B','x₁','x₂','¬x₂','z','a','b','c']:[];
  const ports=new Map();
  for(const [x,v] of Object.entries(options.ports?.literals||{})){
    ports.set(v,Math.abs(Number(x)));
    if(n<=22)label[v]=(x<0?'¬':'')+scaleVariable(Math.abs(x));
  }
  for(const [x,row] of Object.entries(options.ports?.rows||{}))
    for(const v of row)ports.set(v,Number(x));
  const walks=new Set();
  if(tour){
    const cycle=model==='Graph'||model==='TSP'||p.kind==='longest-cycle';
    for(let i=0;i<tour.length-(cycle?0:1);i++){
      const a=tour[i],b=tour[(i+1)%tour.length];walks.add(a+','+b);if(!directed)walks.add(b+','+a);
    }
  }
  const pairs=new Set(visible.map(([a,b])=>a+','+b));
  let lines=level?level.labels:'',dots='';
  for(const [a,b,i] of visible){
    let [x,y]=pos[a],[u,v]=pos[b];
    const len=Math.max(.01,Math.hypot(u-x,v-y)),dx=(u-x)/len,dy=(v-y)/len;
    const sharedRow=level&&Math.abs(v-y)<r*2&&(level.names.has(a)||level.names.has(b));
    const curve=sharedRow?(a<b?36:-42):directed&&pairs.has(b+','+a)?Math.min(18,len*.18):0;
    const highlight=walks.has(a+','+b)||(edgeBits&&word?.[i])||(model==='MaxCut'&&word&&word[a]!==word[b]);
    const ink=highlight?'#008671':visible.length>100?'#cfd5e5':'#9ba6c2';
    if(level&&Math.min(a,b)===0&&Math.max(a,b)===level.seam){
      lines+=`<path d="M221 288H34V18H${directed?215-r:221}" stroke="${ink}" stroke-width="${highlight?2.5:1.5}" fill="none" stroke-linejoin="round"/>`;
      if(directed)lines+=`<path d="M${221-r} 18l-9 -4v8Z" fill="${ink}"/>`;
      continue;
    }
    const margin=directed?r+6:0;
    const ex=u-dx*margin,ey=v-dy*margin;
    lines+=`<path d="M${x} ${y} Q${(u+x)/2-dy*curve} ${(v+y)/2+dx*curve} ${ex} ${ey}" fill="none" stroke="${ink}" stroke-width="${highlight?3.2:n<24?1.9:1.1}"/>`;
    if(directed)lines+=`<path d="M${ex+4*dx} ${ey+4*dy}l${-8*dx-4*dy} ${-8*dy+4*dx}l${8*dy} ${-8*dx}Z" fill="${ink}"/>`;
    if((model==='SteinerTree'||model==='TSP')&&n<=15)lines+=`<text x="${(u+x)/2}" y="${(v+y)/2-5}" fill="#242a4a" stroke="white" stroke-width="4" paint-order="stroke" font-size="12">${model==='TSP'?p.weights[a][b]:p.weights[i]}</text>`;
  }
  pos.forEach(([x,y],i)=>{
    const val=word?.[i];
    let fill=word&&color?colors[val%colors.length]:subset&&val?'#008671':'#fff';
    if(model==='MaxCut'&&word)fill=colors[Number(val)];
    if(tour?.includes(i)||options.image?.includes(i))fill='#008671';
    if(level&&level.names.has(i))fill='#ab600d';
    if(options.starts&&i===tour?.[Number(model==='Graph')])fill='#5047cd';
    const pin=p.fixed?.find(([v])=>v===i);
    const fixed=pin||(p.terminals||[]).includes(i)||[p.start,p.end].includes(i);
    if(!word&&pin)fill=colors[pin[1]%colors.length];
    const printed=label[i]??(palette&&i<3?['F','T','B'][i]:i);
    const hint=`Vertex ${i}${level&&level.names.has(i)?' · '+level.names.get(i):''}${label[i]?' · '+label[i]:''}${word&&color?' · color '+val:''}${p.lists?' · allowed '+p.lists[i].join(', '):''}${pin?' · fixed '+pin[1]:''}${options.ports?.kind==='rows'&&ports.has(i)?' · '+scaleVariable(ports.get(i)):''}`;
    const bits=options.view==='auto'&&options.starts?.get(i);
    if(bits){
      const offsetX=Math.abs(x-270)<45?0:42*Math.sign(x-270);
      const offsetY=offsetX?0:(y<165?-32:32);
      dots+=`<text x="${x+offsetX}" y="${y+offsetY+4}" text-anchor="middle" fill="${fill}" font-family="monospace" font-size="15" font-weight="600">${esc(bits)}</text>`;
    }
    const port=ports.get(i);
    dots+=`<g data-node="${i}" ${port?'data-lit="'+port+'"':''} tabindex="${n<25?0:-1}" transform="translate(${x},${y})"><title>${esc(hint)}</title>${fixed?`<circle r="${r+4}" fill="none" stroke="#181852" stroke-width="2"/>`:''}<circle r="${r}" fill="${fill}" stroke="${fill==='#fff'?'#5659a2':'#fff'}" stroke-width="${r<3?.45:2.4}"/>${r>=8?`<text y=".34em" text-anchor="middle" fill="${fill==='#fff'?'#25295b':'#fff'}" font-size="${r>=17?15:r>=13?12:9}" font-weight="650">${printed}</text>`:''}</g>`;
  });
  const limited=total>n||visible.length<edges.length||options.trimmed;
  return (limited?`<div class="warning">Preview · ${n} of ${total} vertices and ${visible.length} edges drawn</div>`:'')+
    `<svg class="plot" role="img" aria-label="${directed?'Directed':'Undirected'} graph with ${n} displayed vertices" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 540 330" font-family="system-ui,sans-serif">${lines}${dots}</svg>`+
    (options.pair?'':zoomTools());
}

function facts({model,fields:p},params){
  const g=p.graph?.fields||(model==='Graph'?p:null), list=[];
  if(g){
    list.push(plural(g.nvertices,'vertex'),plural(params.m_a??params.m_e??g.edges.length,g.directed?'arc':'edge'));
    if(p.colors!=null)list.push(plural(p.colors,'color'));
    if(p.threshold!=null)list.push('k = '+p.threshold);
    if(p.budget!=null)list.push('Budget '+p.budget);
    if(p.start!=null)list.push(p.start+' → '+p.end);
  }else if(p.clauses||p.cnf){
    const c=p.cnf?.fields||p;
    list.push(plural(c.nvars,'variable'),plural(c.clauses.length,'clause'));
  }else if(p.pattern)list.push('Pattern '+p.pattern.fields.nvertices,'Host '+p.host.fields.nvertices);
  else if(model==='TSP')list.push(plural(params.n_v,'city').replace('citys','cities'),'Budget '+p.budget);
  else if(p.items||model==='Knapsack')list.push(plural((p.items||p.weights).length,'item'));
  else if(p.domains)list.push(plural(p.domains.length,'variable'),plural(p.tables.length,'table'));
  else if(p.sets)list.push(plural(p.universe,'element'),plural(p.sets.length,'set'));
  else if(p.triples)list.push(plural(p.triples.length,'triple'));
  else if(p.gates)list.push(plural(p.ninputs,'input'),plural(p.gates.length,'gate'));
  else if(p.nvars!=null)list.push(plural(p.nvars,'variable'),p.matrix?plural(p.matrix.length,'row'):plural(p.quadratic.length,'pair'));
  return list.map(x=>`<span>${esc(x)}</span>`).join('');
}
function expression(items){
  return items.filter(([coef])=>BigInt(coef)!==0n).map(([v,x],i)=>{
    const neg=BigInt(v)<0n, a=String(v).replace(/^-/,'');
    return (neg?' − ':i?' + ':'')+(a==='1'&&x?'':a)+x;
  }).join('')||'0';
}
function renderModel(instance,word,options){
  const {model,fields:p}=instance;
  if(options.view==='matching')return '<div class="matrixView">'+matchingPicture(p,word)+'</div>';
  if(options.view==='incidence')return '<div class="matrixView">'+incidencePicture(p,word)+'</div>';
  if(model==='CircuitSAT'&&options.view==='gates')return gateDiagram(p,word);
  if(p.graph||model==='Graph')return network(p.graph?.fields||p,model,p,word,options);
  if(p.clauses)return formula(p,model,word);
  if(model==='TSP'&&p.weights.length>=3&&p.weights.length<=7){
    const edges=p.weights.flatMap((r,i)=>r.slice(0,i).map((_,j)=>[j,i]));
    return network({nvertices:p.weights.length,edges,directed:false},model,p,word,options);
  }
  if(model==='GraphMapping'){
    const a=network(p.pattern.fields,model,p,null,{pair:true});
    const b=network(p.host.fields,model,p,null,{pair:true,image:word});
    return `<div class="pairGraphs"><div>Pattern${a}</div>${icon('arrow')}<div>Host${b}</div></div>`;
  }
  let view='',total=0;
  const rows=list=>{total=list.length;return list.slice(0,40)};
  const bound=s=>`<strong>${esc(s)}</strong>`;
  const linear=a=>a.map((v,i)=>[v,scaleVariable(i+1)]);
  if(p.matrix){
    view=rows(p.matrix).map((a,i)=>`<p>${esc(expression(linear(a)))} ${esc(p.relations?.[i]||'≤')} ${p.rhs[i]}</p>`).join('')||'No constraints';
  }else if(model==='QUBO'){
    view=`<p>${esc(expression([[p.constant,''],...linear(p.linear),...p.quadratic.map(([a,b,c])=>[c,scaleVariable(a+1)+scaleVariable(b+1)])]))} ≤ ${p.budget}</p>`;
  }else if(p.cnf){
    view=bound(p.hard?'Unsatisfied soft weight ≤ '+p.budget:'Satisfied clauses ≥ '+p.threshold)+
      table(['#','Clause',p.hard?'Cost':''],rows(p.cnf.fields.clauses).map((c,i)=>[i+1,c.map(l=>(l<0?'¬':'')+scaleVariable(Math.abs(l))).join(' ∨ ')||'⊥',p.hard?(p.hard[i]?'Hard':p.weights[i]):'']));
  }else if(p.sets||p.triples){
    const list=p.sets||p.triples;
    view=bound(p.triples?'Part sizes '+(p.part_sizes||Array(3).fill(p.part_size)).join(' × '):'Universe · '+p.universe+' elements')+
      (p.threshold!=null?' · k = '+p.threshold:'')+
      table(['Index',p.triples?'Triple':'Members'],rows(list).map((s,i)=>[i,p.triples?'('+s.join(', ')+')':'{'+s.join(', ')+'}']),p.kind==='hitting-set'?[]:word||[]);
  }else if(model==='TSP'){
    view=bound('Symmetric distances · budget '+p.budget)+table(['',...p.weights.slice(0,16).map((_,i)=>i)],p.weights.slice(0,16).map((a,i)=>[i,...a.slice(0,16)]));
    if(options.trimmed||p.weights.length>16)view=crop(options.params.n_v,16)+view;
  }else if(p.items||model==='Knapsack'){
    view=model==='Knapsack'?bound('Weight ≤ '+p.capacity+' · profit ≥ '+p.goal)+table(['Item','Weight','Profit'],rows(p.weights).map((a,i)=>[i,a,p.profits[i]]),word||[]):
      bound(model==='SubsetSum'?'Target sum = '+p.target:'Two groups with equal sums')+table(['Item','Value'],rows(p.items).map((v,i)=>[i,v]),word||[]);
  }else if(p.gates){
    const gateName=i=>i<p.ninputs?scaleVariable(i+1):'g'+(i-p.ninputs);
    view=bound('Output · '+(typeof p.output==='boolean'?String(p.output):gateName(p.output)))+table(['Wire','Gate','Inputs'],rows(p.gates).map(([op,ids],i)=>['g'+i,op.toUpperCase(),ids.map(gateName).join(', ')]));
  }else if(p.domains){
    view=bound('Domains')+note(smallText(p.domains.map((d,i)=>scaleVariable(i+1)+' ∈ {'+d.join(', ')+'}').join('   '),450))+
      table(['Scope','Allowed tuples'],rows(p.tables).map(([scope,tuples])=>[scope.map(i=>scaleVariable(i+1)).join(', '),tuples.map(a=>'('+a.join(', ')+')').join('  ')||'∅']));
  }else throw Error('Unsupported model '+model);
  return crop(total,40)+`<div class="viewport"><div class="worksheet">${view}</div></div>`;
}

function caption(instance,w,opts){
  const {model,fields:p}=instance;
  if(!w&&opts.uncounted)return 'Count unknown · no witness computed';
  if(!w)return opts.none?'No source solution':'No forward witness supplied';
  if(opts.palette&&model==='Coloring'){
    const names=opts.small?['F · false','T · true','B · base']:['False','True','Base'];
    return '<div class="legend">'+names.map((label,i)=>`<span><i class="dot" style="background:${colors[w[i]]}"></i>${label}</span>`).join('')+'</div>';
  }
  if(p.clauses)return w.length?`<span class="chip yes">✓ Satisfied</span> <span>${p.clauses.length===1?'1 clause':p.clauses.length+' clauses'}</span>`:'Empty assignment';
  if(!w.length)return 'Empty witness';
  let label='Witness', str=w.slice(0,40).map(Number).join(' · ');
  if(model==='GraphMapping'){label='Mapping';str=w.slice(0,40).map((h,i)=>i+'→'+h).join('  ')}
  if(['Graph','STPath','TSP','HamiltonianPath','LongestWalk'].includes(model)){
    label='Path';
    const cycle=model==='Graph'||model==='TSP'||p.kind==='longest-cycle';
    if(cycle)label='Cycle';
    str=w.slice(0,35).join(' → ')+(cycle&&w.length<=35?' → '+w[0]:'');
  }else if(typeof w[0]==='boolean'){
    const bits=p.matrix||p.cnf||p.gates||p.linear;
    label=bits?'Assignment':model==='MaxCut'?'Side 1':model==='GraphDeletion'?'Removed indices':'Selected indices';
    str=bits?w.slice(0,60).map(Number).join(' '):'{'+w.flatMap((x,i)=>x?[i]:[]).slice(0,20).join(', ')+(w.filter(Boolean).length>20?'…':'')+'}';
  }else if(model.includes('Color')||model==='Precoloring3')label='Colors';
  return `<b>${label}</b> ${esc(smallText(str,94))}${w.length>40?'…':''}`;
}
