// Gadget views use the same path, vertex IDs and witnesses as the exported instances.
let lesson=null, piece=0, shortcuts=[];
const subNum=n=>scaleVariable(n).slice(1);
const litName=x=>(x<0?'¬':'')+scaleVariable(Math.abs(x));
const ink='#323b60', teal='#007961', violet='#5145c4', orange='#bd4c23', faint='#b1bbd0';
const labelAt=(x,y,label,color=ink,size=14)=>`<text x="${x}" y="${y}" fill="${color}" font-size="${size}" font-weight="580">${esc(label)}</text>`;
function plate(name,items,plot=false){
  return `<svg xmlns="http://www.w3.org/2000/svg" class="${plot?'plot':'detailFig'}" viewBox="0 0 540 ${plot?330:246}" role="img" aria-label="${esc(name)}" font-family="system-ui,sans-serif" text-anchor="middle" dominant-baseline="central">${items}</svg>`;
}
function dotAt([x,y],id,label,fill,lit,r=19){
  return `<g data-node="${id}" ${lit?`tabindex="0" data-lit="${Math.abs(lit)}"`:''} transform="translate(${x} ${y})"><title>Vertex ${id} · ${esc(label)}</title><circle r="${r}" fill="${fill||'white'}" stroke="${fill||'#76839e'}" stroke-width="2"/>${labelAt(0,0,label,fill?'white':ink,14)}</g>`;
}
function lineAt([x,y],[u,v],color=ink,dash=false,arrow=false,width=2){
  let tip='';
  if(arrow){
    const theta=Math.atan2(v-y,u-x), a=Math.cos(theta),b=Math.sin(theta);
    u-=a*21;v-=b*21;
    tip=`<path fill="${color}" d="M${u} ${v}l${-10*a-4*b} ${-10*b+4*a}l${8*b} ${-8*a}Z"/>`;
  }
  return `<path d="M${x} ${y}L${u} ${v}" stroke="${color}" stroke-width="${width}" fill="none" ${dash?'stroke-dasharray="6 5"':''}/>`+tip;
}
const linkKey=(a,b)=>a<b?a+','+b:b+','+a;
function choicesLayout(ports){
  const labels=[], pairs=[], blocks=[], weak=new Set(), pins=new Set();
  for(let i=1;i<=ports.inputs;i++){
    pairs.push([labels.length,labels.length+1]);
    labels.push(i,-i);
  }
  for(const row of ports.rows){
    const block=[];
    row.forEach((lit,j)=>{
      const id=labels.length;
      labels.push(lit);block.push(id);
      const port=t=>2*(Math.abs(t)-1)+Number(t<0);
      pins.add(linkKey(id,port(lit)));
      if(ports.first)for(const prev of row.slice(0,j))weak.add(linkKey(id,port(-prev)));
    });
    blocks.push(block);
  }
  return {labels,pairs,blocks,weak,pins};
}
function conflicts(p,n){
  if(p.kind==='set-packing'||p.sets){
    const ends=Array.from({length:p.universe},()=>[]);
    p.sets.forEach((row,i)=>row.forEach(j=>ends[j].push(i)));
    return ends;
  }
  if(p.kind!=='clique')return p.graph.fields.edges;
  const present=new Set(p.graph.fields.edges.map(([a,b])=>linkKey(a,b))),out=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!present.has(linkKey(i,j)))out.push([i,j]);
  return out;
}
function choiceGraph(ports,p,w,part=null,index=0){
  const {labels,pairs,blocks,weak,pins}=choicesLayout(ports);
  const cover=p.kind==='vertex-cover', pos=new Map(), notes=[];
  const specific=part==='variable', local=part==='clause'||part==='priority';
  const rows=specific?[]:local?[blocks[index]]:blocks;
  const vars=specific?[index]:local?[...new Set(rows[0].map(i=>Math.abs(labels[i])-1))]:pairs.map((_,i)=>i);
  const wide=!part, top=specific?115:wide?56:42;
  vars.forEach((v,j)=>{
    const x=540*(j+.5)/vars.length,dx=Math.min(68,134/vars.length);
    pos.set(pairs[v][0],[x-dx,top]);pos.set(pairs[v][1],[x+dx,top]);
    if(specific)notes.push(labelAt(x,top-66,`Variable ${scaleVariable(v+1)}`,violet,16));
  });
  rows.forEach((ids,j)=>{
    const x=540*(j+.5)/rows.length, y=wide?221:151, dx=Math.min(140,180/rows.length);
    ids.forEach((id,k)=>{
      const xy=ids.length===3?[[x-dx,y+33],[x,y-42],[x+dx,y+33]][k]:[x+(ids.length===1?0:k?dx:-dx),y];
      pos.set(id,xy);
    });
    notes.push(labelAt(x,wide?306:229,'C'+subNum(local?index+1:j+1),violet));
  });
  const links=conflicts(p,labels.length).flatMap(([a,b])=>{
    if(!pos.has(a)||!pos.has(b))return [];
    const key=linkKey(a,b), extra=weak.has(key), pin=pins.has(key);
    if(extra&&rows.length===1&&rows[0].length===3&&b===rows[0][2]&&Math.abs(labels[a])===Math.abs(labels[rows[0][0]])){
      const [x,y]=pos.get(a),[u,v]=pos.get(b);
      return [`<path d="M${x} ${y}Q${u-115} ${v+9} ${u} ${v}" stroke="${orange}" stroke-width="2.5" stroke-dasharray="6 5" fill="none"/>`];
    }
    return [lineAt(pos.get(a),pos.get(b),extra?orange:pin?violet:'#667493',extra,false,extra?2.5:2)];
  }).join('');
  const dots=[...pos].map(([i,xy])=>{
    const lit=labels[i]*(cover||i>=2*ports.inputs?1:-1);
    const fill=w?.[i]?teal:null;
    if(specific)notes.push(labelAt(xy[0],163,'v'+subNum(i)+(w?(fill?' · in':' · out'):'')));
    return dotAt(xy,i,litName(lit),fill,lit);
  }).join('');
  if(wide)notes.push(labelAt(270,15,ports.first?'First true · dashed edges exclude later choices':'Any true literal',ink,13));
  return plate('Variable pairs and clause choices',links+dots+notes.join(''),wide);
}

function fitsDigits(p){
  return p.inputs+p.clauses<=10&&p.inputs+p.clauses>0;
}
function digitTable(port,p,w,col=-1){
  const b=BigInt(port.base),n=port.inputs,m=port.clauses;
  const names=Array.from({length:n+m},(_,i)=>i<n?scaleVariable(i+1):'C'+subNum(i-n+1));
  const columns=names.map((_,i)=>i<n?m+i:i-n);
  const digits=v=>columns.map(c=>Number(BigInt(v)/b**BigInt(c)%b));
  const cells=ds=>ds.map((d,i)=>`<td class="${i===col?'focusDigit':''} ${i===n?'slackStart':''}">${d}</td>`).join('');
  const rows=p.items.map((v,i)=>{
    const label=i<2*n?`${scaleVariable(1+(i>>1))} = ${i%2}`:
      `C${subNum(1+Math.floor((i-2*n)/port.bits))} +${2**((i-2*n)%port.bits)}`;
    return `<tr class="${w?.[i]?'chosen':''}"><th>${w?.[i]?'✓ ':''}${esc(label)}</th>${cells(digits(v))}</tr>`;
  });
  return `<div class="digits"><table><caption>Base ${port.base} · columns grouped by role</caption><thead><tr><th>Item</th>${cells(names)}</tr></thead><tbody>${rows.join('')}</tbody><tfoot><tr><th>Target</th>${cells(digits(p.target))}</tr></tfoot></table></div>`;
}

function colorStudy(kind,ports,w,i){
  const points=[],links=[],labels=[];
  let heading,reason,detail;
  if(kind==='palette'){
    points.push([140,183],[400,183],[270,49]);
    labels.push('F','T','B');links.push([0,1],[1,2],[0,2]);
    heading='Three reference colors';
    reason='Every pair is adjacent. The triangle fixes the roles false, true and base. Each Boolean input touches B, leaving just F and T.';
    detail='There are six ways to assign the three physical color labels. Normalization keeps one.';
  }else if(kind==='negation'){
    const lit=Object.keys(ports.literals).filter(x=>x<0)[i], v=-Number(lit);
    const ids=[2,ports.literals[v],ports.literals[lit]];
    const pos=[[270,46],[161,183],[379,183]];
    const body=[[0,1],[1,2],[0,2]].map(([a,b])=>lineAt(pos[a],pos[b])).join('')+
      ids.map((id,j)=>dotAt(pos[j],id,['B',scaleVariable(v),'¬'+scaleVariable(v)][j],colors[w?.[id]],j?v:0)).join('');
    return [plate('Complementary literals',body),'A shared negation',
      'Both literals touch the base and each other. They must use opposite Boolean colors. Every occurrence of this negative literal shares one vertex.',
      `Positive vertex ${ids[1]} · negative vertex ${ids[2]}`];
  }else{
    const g=ports.gates[i], z=g.output;
    const ids=[0,1,2,...g.inputs,z,...g.helpers];
    points.push([55,43],[270,42],[480,43],[57,169],[483,169],[380,205],[160,94],[270,126],[382,111]);
    labels.push('F','T','B','L','R','z','a','b','c');
    links.push(...ports.edges,[2,5]);
    const expression=w?`L = ${Number(w[ids[3]]===w[1])}   ·   R = ${Number(w[ids[4]]===w[1])}   ·   z = ${Number(w[z]===w[1])}`:'Inputs and output use Boolean colors';
    const last=ports.gates[i+1]?.clause!==g.clause;
    heading='OR gate inside C'+subNum(g.clause+1);
    reason='The nine gate edges and the z–B edge give a unique output and helper coloring for each pair of input values. The shared palette and input restrictions are outside this local view.';
    detail=`${expression}. ${last?'The clause also connects z to F, forcing true.':'The next gate reads z as its left input.'}`;
    const body=links.map(([a,b])=>lineAt(points[a],points[b],a===2?violet:ink)).join('')+
      ids.map((id,j)=>dotAt(points[j],id,labels[j],colors[w?.[id]])).join('');
    return [plate(heading,body),heading,reason,detail];
  }
  const body=links.map(([a,b])=>lineAt(points[a],points[b])).join('')+
    points.map((xy,id)=>dotAt(xy,id,labels[id],colors[w?.[id]])).join('');
  return [plate(heading,body),heading,reason,detail];
}

function tourStudy(kind,layout,w,i){
  const {stride,spans,occurrences,clauses}=layout;
  const order=w?logicalTour(stride,w):[];
  const pos=new Map(order.map((v,j)=>[v,j]));
  const follows=(a,b)=>pos.has(a)&&pos.get(a)+1===pos.get(b);
  if(kind==='row'){
    const [v,start,end]=spans[i], right=w&&pos.get(start)<pos.get(end);
    const a=[102,120], b=[438,120], top=[270,32],bottom=[270,208];
    const prev=i?Math.max(...clauses,spans.at(-1)[2])+i:0;
    const next=Math.max(...clauses,spans.at(-1)[2])+i+1;
    const draw=(u,v,on)=>lineAt(u,v,on?teal:faint,false,true,on?3:2);
    const body=draw(top,a,right)+draw(top,b,w&&!right)+draw(a,bottom,w&&!right)+draw(b,bottom,right)+
      (w?draw(right?a:b,right?b:a,true):lineAt(a,b))+
      [[top,prev],[bottom,next],[a,start],[b,end]].map(([point,id])=>dotAt(point,id,id,violet)).join('')+
      labelAt(270,98,`${end-start+1} positions · ${occurrences[v].length} slots`)+
      labelAt(270,147,w?(right?'rightward · 1':'leftward · 0'):'two directions',teal);
    return [plate('Row traversal through a variable diamond',body),v<=layout.inputs?'Variable row '+scaleVariable(v):'Auxiliary row '+v,
      'Enter at one end and leave at the other. The horizontal arrow abbreviates the row, including its clause visits. The two directions encode a bit.',
      `Row ${start}–${end}. ${stride===3?'Each logical ID represents an in–middle–out path.':'The numbers are vertex IDs.'}`];
  }
  const slots=spans.flatMap(([v,a])=>occurrences[v].map(([j,positive],k)=>({v,j,positive,u:a+3*k+1})));
  const {v,j,positive,u}=slots[i], c=clauses[j];
  const l=positive?u:u+1, r=positive?u+1:u;
  const via=follows(l,c)&&follows(c,r), optional=layout.strategy==='optional';
  const pts=[[124,162],[416,162],[270,43]];
  const [a,b]=positive?pts:[pts[1],pts[0]];
  const mark=(from,to,yes)=>lineAt(from,to,yes?teal:faint,false,true,yes?3.5:2);
  let links=mark(a,pts[2],via)+mark(pts[2],b,via);
  for(const dir of [true,false]){
    if(!optional&&dir===positive)continue;
    const y=dir?155:169;
    links+=mark([dir?124:416,y],[dir?416:124,y],dir?follows(u,u+1):follows(u+1,u));
  }
  links+=lineAt([48,162],pts[0],faint)+lineAt(pts[1],[492,162],faint);
  const body=links+[u,u+1,c].map((id,j)=>dotAt(pts[j],id,id,j!==2||via?violet:null)).join('')+
    labelAt(270,218,`${positive?'Positive':'Negative'} port · ${positive?'left to right':'right to left'}`,ink);
  return [plate('Signed detour through a shared clause vertex',body),
    (optional?'Optional':'Forced')+' detour · '+(v<=layout.inputs?scaleVariable(v):'auxiliary '+v),
    optional?'The direct arc stays. A true literal may visit the clause or leave it to another true occurrence. This is where extra tours arise.':
      'This direction has no direct arc. Passing through the constraint vertex is compulsory. The reverse traversal stays on the row. These are compiled exactly-one constraints.',
    `${optional?'Clause':'Constraint'} ${j+1} uses logical vertex ${c}. ${w?(via?'This tour takes the detour.':'This tour bypasses this port.'):'No tour selected.'}`];
}

function tripleStudy(i,n){
  const points=[[109,143],[270,143],[431,143]],ids=[3*i,3*i+1,3*i+2];
  let body=lineAt([25,143],[515,143],ink)+labelAt(270,37,'Directed vertex '+i,violet,17);
  points.forEach((xy,j)=>{
    body+=dotAt(xy,ids[j],ids[j],j===1?teal:violet)+labelAt(xy[0],191,['In','Middle','Out'][j]);
  });
  return [plate('Undirected replacement path',body),'Force a traversal through three vertices',
    'Only the ends connect to other blocks. The degree-two middle forces both internal edges. An arc u → v becomes an undirected edge from out(u) to in(v).',
    `${n} directed vertices become ${3*n} undirected vertices. A tour and its reversal count once.`];
}

// Check every row, including rejecting inputs absent from the witness browser.
function gateStudy(circuit,cnf,w){
  const n=circuit.ninputs, extra=cnf.nvars-n, rows=[],hit=[];
  const bits=(m,size)=>Array.from({length:size},(_,i)=>Boolean(m & (1<<(size-1-i))));
  for(let m=0;m<2**n;m++){
    const x=bits(m,n);
    const z=typeof circuit.output==='boolean'?circuit.output:gateSignals(circuit,x).signal[circuit.output];
    const completions=[];
    for(let b=0;b<2**extra;b++){
      const ys=bits(b,extra),all=x.concat(ys);
      if(cnf.clauses.every(row=>row.some(l=>all[Math.abs(l)-1]===(l>0))))completions.push(ys);
    }
    if(completions.length!==Number(z))throw Error('Circuit and CNF disagree on '+x);
    rows.push([x.map(Number).join(''),Number(z),extra&&z?completions[0].map(Number).join(''):'—',completions.length]);
    hit.push(!!w&&x.every((bit,j)=>bit===w[j]));
  }
  const caption=extra?'The helper column gives the unique extension, in variable order, for each accepted input.':'No helper bits are needed. A satisfying input already gives a complete CNF assignment.';
  return [table(['Inputs','Output','Helpers','CNF models'],rows,hit),'Check the entire truth table',
    'Read the inputs in order from x₁. Each row evaluates the circuit and independently tries every assignment to the remaining CNF variables. '+caption,
    `${rows.length} input patterns · ${plural(extra,'helper bit')} · ${plural(cnf.clauses.length,'clause')}. Each output of 1 corresponds to exactly one CNF model.`];
}

// A preset points to a real trace, including the step that introduced the gadget.
function partsFor(route,t){
  const out=[];
  const add=(id,name,n,i)=>{if(n>0&&!out.some(x=>x.id===id))out.push({id,name,n,i})};
  route.steps.forEach((key,i)=>{
    const p=t.ports[i], node=db.nodes[t.path[i+1]];
    if(key==='H02'&&!node.full){
      const n=getNode(t.path[i+1]).params.n_v;
      if(n)add('triple','In · middle · out',n/3,i);
    }
    if(!p||node.full)return;
    if(p.kind==='circuit'&&p.inputs>0&&p.inputs<=4&&!db.nodes[t.path[i]].full){
      const a=getNode(t.path[i]).object,b=getNode(t.path[i+1]).object;
      const [c,f]=a.model==='CircuitSAT'?[a.fields,b.fields]:[b.fields,a.fields];
      if(c.gates.length<=44&&f.nvars>=c.ninputs&&f.nvars<=9&&f.clauses.length<=100)
        add('truth','Truth table',1,i);
    }
    if(p.kind==='choices'&&p.inputs<=4&&p.rows.length<=3&&p.rows.every(r=>r.length<=3)){
      add('variable','Variable pair',p.inputs,i);
      add('clause','Clause block',p.rows.length,i);
      if(p.first&&p.rows.some(r=>r.length>1))add('priority','First true literal',p.rows.length,i);
    }
    if(p.kind==='palette'){
      add('palette','Palette',1,i);
      add('negation','Negation',Object.keys(p.literals).filter(l=>l<0).length,i);
      add('or','OR gate',p.gates.length,i);
    }
    if(p.kind==='rows'&&p.spans.length<=80&&p.clauses.length<=500){
      add('row','Variable diamond',p.spans.length,i);
      add('port',p.strategy==='optional'?'Optional detour':'Forced detour',Object.values(p.occurrences).reduce((a,b)=>a+b.length,0),i);
    }
    if(p.kind==='square')add('square','Private square',p.copies,i);
    if(p.kind==='digits'&&fitsDigits(p)){
      add('item','Variable column',p.inputs,i);
      add('slack','Clause slack',p.clauses,i);
    }
    if(p.kind==='prefix'&&p.shared_variables===4&&p.helpers.length===1&&['R02P','R02D'].includes(key)){
      const src=getNode(t.path[i]).object.fields;
      if(src.clauses.length===1&&src.clauses[0].length===4)add('split',key==='R02P'?'Forced OR bit':'Free helper cases',1,i);
    }
    if(p.kind==='rings'&&p.sizes.length===1&&p.sizes[0]>1&&p.sizes[0]<=8)add('ring','Ring start',1,i);
  });
  return out;
}

function detailFor(item){
  const {id,i}=item, p=trace.ports[i], j=piece;
  const source=getNode(trace.path[i]), target=getNode(trace.path[i+1]);
  const q=target.object.fields, w=renderedWord(i+1), x=renderedWord(i);
  if(id==='truth')return source.object.model==='CircuitSAT'?gateStudy(source.object.fields,q,x):gateStudy(q,source.object.fields,w);
  if(id==='triple')return tripleStudy(j,item.n);
  if(p.kind==='rows')return tourStudy(id,p,w,j);
  if(p.kind==='palette')return colorStudy(id,p,w,j);
  if(p.kind==='choices'){
    const d=choiceGraph(p,q,w,id,j), cover=target.relation==='vertex-cover';
    const adapter=target.relation==='clique'?'Conflict view · the exported clique graph has the complementary edges.':
      target.relation==='set-packing'?'Conflict view · each edge is one shared element between two sets.':
      'Green vertices belong to the selected '+(cover?'cover.':'independent set.');
    if(id==='variable')return [d,'One choice per variable',
      cover?'The variable edge needs a covered end. The budget leaves room for exactly one. The covered literal is true.':'The variable pair conflicts. The threshold requires one value from this pair. The selected literal is true.',adapter];
    const row=p.rows[j], bits=x?row.map(t=>x[Math.abs(t)-1]===(t>0)):null;
    const count=bits?.filter(Boolean).length;
    const text=bits?`${row.map(litName).join(' ∨ ')} · ${count} true · ${p.first?Number(count>0):count} local choice${p.first||count===1?'':'s'}. `:'';
    const rule=cover?'The budget leaves one clause vertex uncovered. Its neighboring variable vertices must be covered.':
      'Select one vertex from the clause block. It cannot conflict with a selected variable value.';
    const why=p.first?' Dashed edges require earlier literals to be false, so only the first true literal works.':' The violet edges allow any true literal. Several can work for the same assignment.';
    return [d, id==='priority'?'Why the extra edges matter':'One block per clause',rule+why,text+adapter];
  }
  if(id==='square')return [squareView(q.graph.fields,w,p,j),'Protect one scoring edge',
    'The dashed edge can gain one point. A wrong clone value loses at least two edges of the four-cycle, so no wrong value can tie.',
    'Opposite corners match. Adjacent corners differ. Each correct clone has one maximizing completion.'];
  if(p.kind==='digits'){
    const variable=id==='item', col=j+(variable?0:p.inputs);
    const cap=2**p.bits, row=source.object.fields.clauses[j];
    const c=!variable&&x?row.filter(a=>x[Math.abs(a)-1]===(a>0)).length:null;
    return [digitTable(p,q,w,col),variable?'Choose one value for '+scaleVariable(j+1):'Fill clause C'+subNum(j+1),
      variable?'Only the two rows for this variable have a 1 in the highlighted column. The target digit 1 forces exactly one row. Each chosen row also contributes to the clauses it satisfies.':
        `The target digit is ${cap}. The slack bits can supply 0 through ${cap-1} exactly once each. Zero true literals would leave a deficit of ${cap}, which is impossible.`,
      c===null?`Base ${p.base} keeps all columns carry-free. Green rows form the selected subset.`:
      `${c} true ${c===1?'occurrence':'occurrences'} + ${cap-c} slack = ${cap}. Binary slack weights make the completion unique.`];
  }
  if(id==='split'){
    const exact=current.steps[i]==='R02P', [a,b]=source.object.fields.clauses[0];
    const lines=q.clauses.map((row,k)=>`<div class="splitRow ${exact&&k>0&&k<3?'extraPin':''}">${row.map(litName).join(' ∨ ')}<small>${k===0?'forward':k===q.clauses.length-1?'tail':'reverse'}</small></div>`).join('');
    return [`<div class="splitTable">${lines}</div>`,exact?'Define the OR once':'A choice hidden in the split',
      `${scaleVariable(5)} stands for ${litName(a)} ∨ ${litName(b)}. `+(exact?'The two reverse implications force the helper to equal this OR, even when the tail is true.':'When both halves are true, either value of the helper works. One source assignment then gives two target assignments.'),
      w?`Selected helper value · ${Number(w[4])}`:'The source clause is split at the second literal.'];
  }
  if(id==='ring'){
    const g=target.object.model==='Graph', first=Number(g);
    const rows=target.witnesses.map((ys,k)=>[source.witnesses[k].map(Number).join(''),ys[first],ys.join(' → ')]);
    return [table(['Bits','Start','Visit order'],rows,rows.map((_,k)=>k===witness)),'Choose a starting vertex',
      'Each satisfying assignment of this small component gets its own vertex. The start fixes the entire order around the directed ring.',
      g?'Vertex 0 connects to each start and closes the cycle.':'For a path the first visited vertex is the start.'];
  }
}

function preferred(route,id){
  const order=['clause','priority'].includes(id)?['ternary','paired','binary']:
    id==='or'?['ternary','binary']:['slack','item'].includes(id)?['paired','ternary']:['binary','wide','fixture'];
  for(const key of new Set([...order,...Object.keys(route.examples)])){
    const t=route.examples[key];
    if(!t||key==='imported')continue;
    const part=partsFor(route,t).find(x=>x.id===id);
    if(part)return {route,key,part};
  }
}
function addGadgetOptions(r){
  shortcuts=[];
  const seen=new Set(), group=document.createElement('optgroup');
  group.label='Gadget studies';
  for(const route of [r,...available.filter(x=>x!==r)]){
    for(const [key,t] of Object.entries(route.examples)){
      if(key==='imported')continue;
      for(const part of partsFor(route,t)){
        const id=part.id;
        const signature=id==='clause'||id==='split'||id==='port'?part.name+mode(route):part.name;
        if(seen.has(signature))continue;
        seen.add(signature);
        const preset=preferred(route,id);
        const suffix=mode(r)!==mode(route)?' · '+modeNames[mode(route)]:'';
        const option=new Option(part.name+suffix,'lesson-'+shortcuts.length);
        shortcuts.push(preset);
        group.appendChild(option);
      }
    }
  }
  if(shortcuts.length)$('example').appendChild(group);
}
function visitPreset({route,key,part}){
  const qs=new URLSearchParams({example:key,gadget:part.id,step:part.i});
  const t=route.examples[key], a=getNode(t.path[0]);
  if(part.id==='priority'||part.id==='clause'){
    const index=a.witnesses.findIndex(x=>x.every(Boolean));
    if(index>=0)qs.set('w',index);
  }
  if(part.id==='split'||part.id==='port'){
    const j=getNode(t.path.at(-1)).extensions?.findIndex(g=>g.length>1);
    if(j>=0)qs.set('w',j);
  }
  $('source').value=route.source;
  $('target').value=strip(route.target);
  selectPair(route,qs);
}
function openLesson(id){visitPreset(shortcuts[Number(id)])}
function showGadgets(){
  const items=partsFor(current,trace), el=$('gadget');
  const active=items.find(r=>r.id===lesson);
  if(!active){lesson=null;piece=0}else piece%=active.n;
  el.hidden=!items.length;
  if(el.hidden){el.replaceChildren();return}
  const tabs=items.map(({id,name})=>`<button data-lesson="${id}" aria-pressed="${lesson===id}">${esc(name)}</button>`).join('');
  let body='';
  if(active){
    const [fig,heading,why,key]=detailFor(active);
    const step=current.steps.length>1?`<div class="note">Step ${active.i+1} · ${esc(title(getNode(trace.path[active.i]).relation))} → ${esc(title(getNode(trace.path[active.i+1]).relation))}</div>`:'';
    const out=getNode(trace.path.at(-1)), extensions=out.extensions?.[witness]?.length;
    const edgeCount=current.id.startsWith('AT-choice-')&&out.params.m_e!=null&&out.count!=null?
      `<strong>${out.params.m_e} edges · ${out.count} total solutions</strong> `:'';
    const page=active.n>1?`<div class="gadgetPager">${mini('prev','Previous occurrence','data-piece="-1"')}<span>${piece+1} / ${active.n}</span>${mini('next','Next occurrence','data-piece="1"')}</div>`:'';
    body=`<div class="gadgetBody"><div class="gadgetFig${fig.startsWith('<table')?' worksheet':''}">${fig}</div><div class="gadgetText">
      ${step}<div class="gadgetTitle"><h3>${esc(heading)}</h3>${page}</div><p>${esc(why)}</p><p class="reading">${edgeCount}${esc(key)}</p>
      <div class="gadgetActions">${fig.startsWith('<svg')?'<button data-figure>Save SVG</button>':''}
      ${extensions>1?`<button data-next-extension>Extension ${extension+1} / ${extensions} ${icon('next')}</button>`:''}
      ${current.steps.length>1?`<button data-step="${active.i}">Inspect step ${active.i+1}</button>`:''}
      ${$('example').value!=='imported'&&current.id.startsWith('AT-choice-')&&available.some(r=>r.id.startsWith('AT-choice-')&&r.counting!==current.counting)?`<button data-compare>Compare ${current.counting==='bijective'?'decision':'exact'} edges</button>`:''}
      </div></div></div>`;
  }
  el.innerHTML=`<div class="gadgetTabs"><span>Gadgets</span>${tabs}${active?mini('close','Close diagram','data-lesson=""'):''}</div>${body}`;
  el.dataset.count=active?.n||0;
}

// Index the steps that can actually be illustrated, including reused steps
// in composed routes. Prefer a short route and a nontrivial local example.
function studyIndex(){
  const index=new Map(), rank=['priority','or','port','slack','split','truth'];
  for(const route of db.routes){
    const target=strip(route.target);
    const group=index.get(route.source)||new Map();
    const old=group.get(target);
    if(old&&old.depth<route.steps.length)continue;
    for(const t of Object.values(route.examples)){
      for(const part of partsFor(route,t)){
        const score=10*route.steps.length+(rank.includes(part.id)?rank.indexOf(part.id):8);
        if((group.get(target)?.score??Infinity)<=score)continue;
        group.set(target,{score,depth:route.steps.length,study:[route.id,part.id,title(target),part.name+' · '+modeNames[mode(route)]]});
        index.set(route.source,group);
      }
    }
  }
  return index;
}

function initGadgets(){
  const studies=[
    ['AT-choice-decision-3sat-vertex-cover','clause','Vertex Cover','A clause triangle with two possible covers'],
    ['AT-choice-exact-3sat-vertex-cover','priority','Vertex Cover','Three extra edges restore exact counts'],
    ['K25-color-3sat-3-coloring','or','3-Coloring','Combine two inputs using a shared palette'],
    ['H03D-3sat','port','Directed Hamiltonian Cycle','Take a detour through a clause'],
    ['AT-port-3sat-dhp','row','Directed Hamiltonian Path','Read a bit from a diamond traversal'],
    ['H02','triple','Undirected Hamiltonian Cycle','Replace a directed vertex with a path'],
    ['K25-sum-3sat','slack','Subset Sum','Fill the missing digits without carries'],
    ['R02D','split','3SAT','See when a helper has two values'],
    ['AT-min-K25-cut-3sat','square','Max Cut','Protect a scoring edge with a square'],
    ['AT-rings-3sat-dhc','ring','Directed Hamiltonian Cycle','Encode an assignment as a starting vertex'],
    ['AT-assert-3sat','truth','Circuit SAT → 3SAT','Assert an OR without a helper bit'],
    ['B07-3sat','truth','Circuit SAT → 3SAT','Give the output its own Boolean variable']
  ];
  const index=studyIndex();
  const sources=[...index].map(([key,group])=>[key,title(key)+' ('+group.size+')']).sort((a,b)=>a[1].localeCompare(b[1],'en'));
  const total=[...index.values()].reduce((s,group)=>s+group.size,0);
  optionList('gadgetSource',[['','Featured examples'],...sources],'');
  let visible;
  const display=()=>{
    const group=index.get($('gadgetSource').value);
    visible=group?[...group.values()].map(item=>item.study).sort((a,b)=>a[2].localeCompare(b[2],'en')):studies;
    $('gadgetCount').textContent=group?plural(group.size,'target'):total+' pairs with illustrated steps';
    $('gadgetLinks').innerHTML=visible.map(([,id,label,caption],i)=>
      `<button data-study="${i}"><strong>${esc(label)}</strong><span>${esc(caption)}</span>${icon('next')}</button>`).join('');
  };
  $('gadgetSource').onchange=display;
  $('galleryBtn').onclick=()=>{
    $('gadgetSource').value='';display();
    $('gallery').showModal();$('gallery').scrollTop=0;
  };
  display();
  $('gadgetLinks').onclick=e=>{
    const button=e.target.closest('[data-study]');
    if(!button)return;
    const [route,id]=visible[button.dataset.study];
    $('gallery').close();
    visitPreset(preferred(db.routes.find(r=>r.id===route),id));
    window.scrollTo(0,0);
  };
  $('gadget').onclick=e=>{
    const btn=e.target.closest('button');
    if(!btn)return;
    const d=btn.dataset;
    if(d.nextExtension!=null){
      $('extension').click();
      $('gadget').querySelector('[data-next-extension]')?.focus({preventScroll:true});
    }else if(d.figure!=null){
      const svg=$('gadget').querySelector('.gadgetFig svg[viewBox]').cloneNode(true);
      const box=svg.viewBox.baseVal;
      svg.setAttribute('width',box.width*2);svg.setAttribute('height',box.height*2);
      download(new XMLSerializer().serializeToString(svg),`${current.steps[partsFor(current,trace).find(x=>x.id===lesson).i]}-${lesson}-${piece+1}.svg`);
    }else if(d.compare!=null){
      const alt=available.find(r=>r.id.startsWith('AT-choice-')&&r.counting!==current.counting);
      const qs=comparisonInput();
      qs.set('gadget',lesson==='variable'?lesson:alt.counting==='bijective'?'priority':'clause');
      qs.set('part',piece);
      selectPair(alt,qs);
    }else if(d.piece!=null||d.lesson!=null){
      if(d.piece!=null){
        const n=Number($('gadget').dataset.count);
        piece=(piece+Number(d.piece)+n)%n;
      }else{lesson=d.lesson||null;piece=0}
      showGadgets();writeUrl();
      const selector=d.piece!=null?`[data-piece="${d.piece}"]`:'[data-lesson][aria-pressed=true]';
      $('gadget').querySelector(selector)?.focus({preventScroll:true});
    }
  };
}
