let db, current, available, trace, witness=0, stepIndex=0, permutation=0, extension=0;
const names={compact:'Worked example · small',imported:'Imported instance',binary:'Two literals',ternary:'Three-literal clause',unused:'One free variable',signed:'Signed clauses',wide:'Four-literal clause',eight:'All eight clauses',fixture:'Worked example',positive:'Yes boundary',negative:'No boundary'};
const six=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const mode=r=>r.target!==strip(r.target)?'normalized':r.counting;
const modeNames={bijective:'Exact parsimonious',constant_factor:'Scaled parsimonious',normalized:'Exact · normalized target',decision_only:'Decision only'};
const scale=t=>t.factors.includes(null)?null:t.factors.reduce((a,b)=>a*BigInt(b),1n);
const cache=new Map();
async function inflate(str){
  const packed=Uint8Array.from(atob(str.trim()),c=>c.charCodeAt(0));
  return new Response(new Blob([packed]).stream().pipeThrough(new DecompressionStream('gzip'))).text();
}
function parse(text){
  // Model fields are integral. Quote long integer tokens only in the display copy.
  if(!/\d{16,}/.test(text))return JSON.parse(text);
  return JSON.parse(text.replace(/"(?:\\.|[^"\\])*"|-?\d{16,}/g,t=>t[0]==='"'?t:'"'+t+'"'));
}
function getNode(i){
  if(!cache.has(i)){
    const n=db.nodes[i];
    cache.set(i,{...n,object:parse(n.instance),params:parse(n.parameters)});
  }
  return cache.get(i);
}
const fullText=n=>n.full?inflate(n.full):Promise.resolve(n.instance);
function optionList(id,options,preferred){
  const s=$(id);
  s.replaceChildren(...options.map(([value,name])=>new Option(name,value)));
  if(options.some(([k])=>k===preferred))s.value=preferred;
  s.title=s.selectedOptions[0]?.text||'';
}
function readUrl(){
  const qs=new URLSearchParams(location.hash.slice(1));
  const route=db.routes.find(r=>r.id===qs.get('route'));
  $('source').value=route?.source||'3sat';
  $('target').value=route?strip(route.target):'3-coloring';
  selectPair(route,qs);
  if(qs.has('gallery'))$('galleryBtn').click();
  else if(qs.has('map')){
    $('proofMapBtn').click();
    const filter=$('proofFilter');
    if([...filter.options].some(o=>o.value===qs.get('map'))){
      filter.value=qs.get('map');
      filter.onchange();
    }
  }
}
// Remember the exact selection per construction. A fallback on a smaller
// comparison route must never overwrite the choice on the original route.
const views=new Map(), lastRoute=new Map();
let panelViews={};
const pairKey=()=>$('source').value+'/'+$('target').value;
const satSource=r=>r.source==='sat'||r.source==='3sat';
function exampleName(key,r){
  if(key==='proof')return db.proofs.examples.traces[r.id].name;
  if(key==='paired')return 'Two linked clauses';
  if(r.source==='circuit-sat'){
    const labels={fixture:'Two-input OR',and:'Two-input AND',xor:'Exclusive OR',imply:'Implication · x₁ → x₂',
      nimply:'Nonimplication · x₁ ∧ ¬x₂',cimply:'Converse · x₂ → x₁',cnimply:'Converse nonimplication · x₂ ∧ ¬x₁',
      shared:'XOR feeding OR',mixed:'Four gates · mixed logic',wideOr:'Four-input OR'};
    if(labels[key])return labels[key];
  }
  if(satSource(r)){
    const labels={equivalent:'Worked example · x₁ ↔ x₂',fixture:'Single unit clause',positive:'No clauses or variables',negative:'Empty clause'};
    if(labels[key])return labels[key];
  }
  return names[key];
}
function defaultExample(r){
  const has=k=>Object.hasOwn(r.examples,k);
  if(has('proof'))return 'proof';
  if(r.id.startsWith('AT-choice-')&&has('ternary'))return 'ternary';
  if(r.id.startsWith('K25-sum-')&&has('paired'))return 'paired';
  if(r.source==='sat'&&r.target==='3sat'&&has('wide'))return 'wide';
  if(/^GD02[DF]-/.test(r.id)&&has('unused'))return 'unused';
  if(/coloring|hamiltonian-(cycle|path)/.test(r.target)&&has('binary'))return 'binary';
  return ['equivalent','binary','compact','fixture','unused','positive'].find(has);
}
function variantLabel(r){
  if(r.id.startsWith('AT-choice-'))return r.counting==='bijective'?'First true literal':'Any true literal';
  if(r.id.startsWith('AT-min-'))return db.proofs.terminal[r.terminal].label;
  if(r.id.startsWith('AT-assert-'))return 'Assert the output';
  if(r.id.startsWith('B07-'))return 'Define every gate · B07';
  if(r.id.startsWith('AT-rings-'))return 'Small components';
  if(r.id.startsWith('AT-port-'))return 'Compact terminals';
  if(r.id.startsWith('H03-'))return 'Pinned gates · H03';
  if(r.steps[0]?.startsWith('H03-')&&r.steps[1]?.startsWith('K25-dhc-'))return 'Pinned gates + root split';
  const names={
    'H06':'Direct · H06', 'H06D':'Decision · H06D',
    'CREF-dhc-uhc':'Via directed cycle', 'CREF-3sat-dhc-uhc':'Via 3SAT and directed cycle'
  };
  if(r.source==='sat'||r.source==='3sat'){
    const short=r.id.replace(/^CREF-sat-/,'CREF-').replace(/-(sat|3sat)$/,'');
    if(names[short])return names[short];
  }
  return r.id;
}
function selectPair(route,qs){
  const a=$('source').value,b=$('target').value;
  available=db.routes.filter(r=>r.source===a&&strip(r.target)===b);
  if(!route&&!qs)route=lastRoute.get(pairKey());
  const modes=[...new Set(available.map(mode))];
  const options=modes.map(m=>[m,modeNames[m]]);
  optionList('contract',options,route?mode(route):modes.includes('bijective')?'bijective':modes[0]);
  selectMode(route,qs);
}
function selectMode(route,qs,carry){
  const contract=$('contract').value;
  const list=available.filter(r=>mode(r)===contract);
  if(!route&&!qs)route=lastRoute.get(pairKey()+'/'+contract);
  optionList('variant',list.map(r=>[r.id,variantLabel(r)]),route?.id);
  $('variants').hidden=list.length<2;
  selectRoute(qs,carry);
}
function selectRoute(qs,carry){
  current=available.find(r=>r.id===$('variant').value);
  qs=qs??views.get(current.id)??carry??new URLSearchParams();
  const fallback=defaultExample(current),requested=qs.get('example');
  const present=Object.hasOwn(current.examples,requested);
  optionList('example',Object.keys(current.examples).map(k=>[k,exampleName(k,current)]),present?requested:fallback);
  addGadgetOptions(current);
  lesson=present?qs.get('gadget'):null;
  piece=present?Math.max(0,Number.parseInt(qs.get('part'),10)||0):0;
  witness=present?Number(qs.get('w'))||0:0;
  permutation=present?Number(qs.get('color'))||0:0;
  extension=present?Number(qs.get('extension'))||0:0;
  stepIndex=present?Number(qs.get('step'))||0:0;
  panelViews=present?{wire:Math.max(0,Number.parseInt(qs.get('wire'),10)||0),left:qs.get('left'),right:qs.get('view'),mid:qs.get('mid')}:{};
  draw();
}
function comparisonInput(){
  return new URLSearchParams({example:$('example').value,w:String(witness)});
}
function writeUrl(){
  const qs=new URLSearchParams({route:current.id,example:$('example').value});
  const custom=$('example').value==='imported';
  $('link').disabled=custom;
  $('link').title=custom?'Save Trace JSON to share an imported instance':'Copy a link to this example';
  if(witness)qs.set('w',witness);
  if(panelViews.wire)qs.set('wire',String(panelViews.wire));
  if(permutation)qs.set('color',permutation);
  if(extension)qs.set('extension',extension);
  if(stepIndex)qs.set('step',stepIndex);
  if(lesson)qs.set('gadget',lesson);
  if(lesson&&piece)qs.set('part',piece);
  for(const [id,key] of [['right','view'],['left','left'],['mid','mid']]){
    if(panelViews[id])qs.set(key,panelViews[id]);
  }
  views.set(current.id,qs);
  lastRoute.set(pairKey(),current);
  lastRoute.set(pairKey()+'/'+mode(current),current);
  try{history.replaceState(null,'','#'+(custom?new URLSearchParams({route:current.id}):qs))}catch{ /* Sandboxed previews still work. */ }
  document.title=title(current.source)+' → '+title(current.target)+' · Reduction Atlas';
}
function paletteAt(i){
  return trace.ports[i-1]?.kind==='palette';
}
function renderedWord(i){
  const n=getNode(trace.path[i]);
  const w=n.extensions?.[witness]?.[extension]??n.witnesses[witness];
  return permutation&&i===trace.path.length-1&&paletteAt(i)&&w?w.map(c=>six[permutation][c]):w;
}
function showPanel(el,i){
  const n=getNode(trace.path[i]), obj=n.object,w=renderedWord(i);
  const palette=paletteAt(i);
  const before=palette?getNode(trace.path[i-1]).object.fields:null;
  const opts={palette,small:palette&&JSON.stringify(before.clauses)==='[[1,-2]]',ports:trace.ports[i-1],
    uncounted:n.count===null,none:getNode(trace.path[0]).count==='0',trimmed:!!n.full,params:n.params};
  if(opts.ports?.kind==='rings'&&opts.ports.sizes.length===1){
    const cycle=obj.model==='Graph', source=getNode(trace.path[i-1]);
    opts.starts=new Map(n.witnesses.map((tour,j)=>[tour[Number(cycle)],source.witnesses[j].map(Number).join('')]));
  }
  const width=n.relation==='3sat'?'<span>Width ≤ 3</span>':'';
  const action=`<button class="outlined" data-export="${i}" aria-label="Export ${esc(title(n.relation))}">${icon('copy')}Export</button>`;
  const group=n.extensions?.[witness];
  const choose=group?.length>1?'<button id="extension" class="selected" title="Next target solution for this source witness">'+icon('swap')+' Extension '+(extension+1)+'/'+group.length+'</button>':'';
  const permute=palette&&i===trace.path.length-1&&mode(current)==='constant_factor'&&w;
  const choices=viewChoices(obj,w,opts);
  opts.view=choices.find(([id])=>id===panelViews[el.id])?.[0]??choices[0]?.[0];
  const rows=opts.view==='rows',square=opts.view==='square';
  const wire=square?(Number(panelViews.wire)||0)%opts.ports.copies:0;
  const wireButton=square?`<button class="selected" data-wire="${(wire+1)%opts.ports.copies}">Square ${wire+1} of ${opts.ports.copies} ${icon('next')}</button>`:'';
  const view=choices.length>1?`<div class="viewChoices" role="group" aria-label="${esc(title(n.relation))} display">${choices.map(([key,label])=>
    `<button data-display="${key}" aria-pressed="${opts.view===key}">${label}</button>`).join('')}</div>`:'';
  el.innerHTML=`<div class="topline"><div><h2>${esc(title(n.relation))}</h2><div class="facts">${facts(obj,n.params)}${width}</div></div>${action}</div>${view}
    <div class="canvas">${opts.view==='choices'?choiceGraph(opts.ports,obj.fields,w):opts.view==='digits'?digitTable(opts.ports,obj.fields,w):rows?tourRows(opts.ports,w):square?squareView(obj.fields.graph.fields,w,opts.ports,wire):renderModel(obj,w,opts)}</div>
    <div class="witness">${rows?'Tour rows · arrows point right for 1 and left for 0':caption(obj,w,opts)}${wireButton}${choose}${permute?`<button id="permute" title="Cycle through the six color permutations" class="selected" style="margin-left:auto">${icon('swap')} Palette ${permutation+1}/6</button>`:''}</div>`;
  el.querySelectorAll('.plot:not(.tour)').forEach(activateGraph);
}
function activateGraph(svg){
  const {width,height}=svg.viewBox.baseVal;
  let x=0,y=0,z=1,drag=null;
  const apply=()=>svg.setAttribute('viewBox',`${x} ${y} ${width/z} ${height/z}`);
  svg.parentElement.querySelectorAll('[data-zoom]').forEach(btn=>btn.onclick=()=>{
    const old=z, op=btn.dataset.zoom;
    z=op==='fit'?1:Math.max(.5,Math.min(12,z*(op==='in'?1.4:1/1.4)));
    x=op==='fit'?0:x+width/2*(1/old-1/z);y=op==='fit'?0:y+height/2*(1/old-1/z);apply();
  });
  svg.onpointerdown=e=>{drag=[e.clientX,e.clientY,x,y];svg.setPointerCapture(e.pointerId)};
  svg.onpointermove=e=>{
    if(!drag)return;
    const k=svg.getScreenCTM().a;
    x=drag[2]+(drag[0]-e.clientX)/k;y=drag[3]+(drag[1]-e.clientY)/k;apply();
  };
  svg.onpointerup=svg.onlostpointercapture=svg.onpointercancel=()=>{drag=null};
}
// Derive the explanation from the emitted layout. Keep the actual graph
// available even when the row overview is easier to read.
function tourExplanation(a){
  const layout=trace.ports[0];
  if(!satSource(current)||!current.target.includes('hamiltonian')||!layout)return '';
  const directPath=current.steps[0].endsWith('-dhp'), undirected=current.target.startsWith('undirected');
  const split=current.steps.at(-1)?.startsWith('K25-dhc-');
  let why='',cost='';
  if(layout.kind==='rings'){
    const sizes=layout.sizes, sum=sizes.reduce((a,b)=>a+b,0);
    const first=getNode(trace.path[1]), tour=first.witnesses[witness];
    why='We test at most eight assignments per component of up to three variables.';
    if(!a.object.fields.nvars)why='The empty formula has one empty assignment.'+(directPath?' A single vertex represents it.':' A single vertex and the root form a two-vertex cycle.');
    else if(sizes.length===1){
      why+=sum===1?' Its only solution gives a one-vertex path.':
        ` Each of its ${sum} solutions picks a different start on the directed ring.`;
      if(!directPath)why+=' Vertex 0 connects to each start and receives the return arc.';
      if(tour&&sum>1)why+=` The bits next to each start show the assignment. This one starts at ${tour[directPath?0:1]}.`;
    }else{
      why+=` Each of the ${sizes.length} blocks has one vertex per local solution. Arcs between consecutive blocks go only forward.${directPath?'':' Vertex 0 closes the cycle.'}`;
    }
    cost=`${plural(sum,'local choice')}${directPath?'':' + 1 root'} give${sum===1&&directPath?'s':''} ${plural(first.params.n_v,'vertex')} and ${plural(first.params.m_a,'arc')}.`;
  }else if(layout.kind==='constant'){
    why=getNode(trace.path[1]).params.m_a===0&&getNode(trace.path[1]).params.n_v!==1?'A contradictory input uses a graph with no tour.':'The empty assignment is the unique solution.';
  }else if(layout.kind==='rows'){
    const r=layout.spans.length,t=layout.clauses.length,n=layout.inputs;
    const terminal=layout.strategy==='terminal', optional=layout.strategy==='optional';
    if(!t){
      why='Free variables still need rows so that every assignment has its own tour.';
    }else if(optional){
      why='A true literal can take a detour through its clause. More than one true literal can give the same assignment several tours.';
    }else{
      const gates=(r-n-(terminal?a.object.fields.clauses.filter(c=>c.length>=2).length:t?2:0))/4;
      if(terminal){
        why=(current.id.startsWith('AT-rings-')?'A component exceeds three variables. ':'')+
          'The final one or two literals use a single exact-one constraint. Only earlier OR gates need four helper bits each.';
      }else{
        why=`The pinned construction uses ${plural(n,'input row')}, two fixed bits${gates?` and ${4*gates} helper bits for ${plural(gates,'OR gate')}`:''}. One constraint fixes the bits, each gate uses three, and each clause uses one.`;
      }
    }
    const l=optional?a.object.fields.clauses.reduce((acc,c)=>acc+c.length,0):3*t;
    const vertices=3*r+3*l+t+1, arcs=6*r+(optional?8:7)*l+Number(!directPath);
    const vParts=optional?`3×${r} + 3×${l} + ${t} + 1`:`3×${r} + 10×${t} + 1`;
    const aParts=optional?`6×${r} + 8×${l} + 1`:`6×${r} + 21×${t}${directPath?'':' + 1'}`;
    cost=`${plural(r,'row')}, ${plural(t,'constraint')}${optional?', '+plural(l,'literal occurrence'):''}. ${vParts} = ${vertices} vertices. ${aParts} = ${arcs} arcs.`;
    if(directPath)cost+=' Removing the return arc forces both endpoints.';
  }else return '';
  if(layout.kind!=='constant'){
    if(undirected)cost+=' Each directed vertex becomes a three-vertex chain with two internal edges.';
    if(split)cost+=' Splitting the root adds one vertex for the path endpoint.';
  }
  return `<div class="explain tourCost"><h3>How the graph is built</h3><p>${esc(why)}</p><p>${esc(cost)}</p></div>`;
}

function showLaw(a,b){
  const factor=scale(trace);
  const exact=current.counting==='bijective',norm=mode(current)==='normalized';
  const base=strip(current.target);
  const sibling=available.find(r=>r.target!==current.target&&strip(r.target)===base&&r.examples[$('example').value]);
  const same=sibling&&sameStructure(b,getNode(sibling.examples[$('example').value].path.at(-1)));
  let h=exact?'One witness per solution':factor===null?'Only the yes/no answer is guaranteed':`Divide the target count by ${factor}`;
  let p=exact?'Every source solution has one target solution, and the map is reversible.':
    factor===null?(b.count==null?'This construction has no certified count recovery.':'This example was counted independently. Other inputs can have different multiplicities.'):
      `Every source solution has ${factor} target witnesses in this example.`;
  const rawScale=norm&&sibling?scale(sibling.examples[$('example').value]):factor;
  if(a.count==='0'){
    h='No solutions on either side';
    p='This example checks the no case. Two zero counts alone cannot determine a multiplicity.';
    if(norm)p+=' The target uses a normalized witness convention.';
  }else if(!exact&&factor===1n){
    h='One target witness per solution here';
    p='The scaled construction has divisor 1 for this input. Other inputs can have a different factor.';
  }else if(same&&rawScale===6n&&['3-coloring','graph-coloring'].includes(base)){
    h=norm?'Same graph, canonical colors':'Six colorings per source solution';
    p=norm?'Naming colors in first-use order selects one representative of each palette orbit.':
      'The three palette vertices can take 3! = 6 labelings. Divide the target count by 6, or choose normalized counting on the same graph.';
  }else if(same&&rawScale===2n&&base.includes('nae')){
    h=norm?'One phase per solution':'Two phases per source solution';
    p=norm?'Fixing the first bit to false selects one representative per complementary pair.':'Complementing every bit gives the second witness. The normalized relation pins the first bit on the same clauses.';
  }else if(norm)p+=' The target uses a separate normalized convention.';
  if(factor!==null&&factor!==1n&&!same)p+=' Divide by the factor shown to recover the source count.';
  if(exact)p+=' The same construction preserves the decision and gives a divisor of 1.';
  else if(factor===null&&a.count==='0')p+=' Only the decision is guaranteed.';
  else if(factor!==null)p+=' Decision is preserved.';
  if(current.terminal==='square'&&trace.ports[trace.path.length-2]?.kind==='square'){
    const {copies,base,positive}=trace.ports[trace.path.length-2];
    h='One private square per extra unit';
    p='Each clone has one scoring edge. Getting its polarity wrong loses at least two of the four square edges, so a wrong clone can never tie. ';
    p+=base+' original vertices + 3 × '+copies+' = '+b.params.n_v+' vertices. '+positive+' direct edges + 5 × '+copies+' = '+b.params.m_e+' edges.';
  }
  if(current.id.startsWith('AT-assert-')){
    const helpers=b.params.n-a.object.fields.ninputs;
    h = helpers?'Only internal wires need definitions':'The output is already required to be true';
    p='The compiler pushes the requirement through AND and NOT. An asserted OR becomes one clause and an asserted XOR becomes two. ';
    p+=helpers?plural(helpers,'helper bit')+' determined uniquely by the inputs.':'All primary inputs are retained. No helper bits are needed.';
  }
  if(current.id.startsWith('B07-'))p+=' B07 gives the output its own wire and then asserts it. Compare “Assert the output” to remove that overhead.';
  if(current.id==='R02P'&&a.instance===b.instance)
    p+=' Both SAT splitting methods leave these short clauses unchanged.';
  if(b.extensions?.length){
    const sizes=b.extensions.map(g=>g.length),low=Math.min(...sizes),high=Math.max(...sizes);
    p=low===high?'Every source witness has '+low+' extension'+(low===1?'':'s')+' here. This equality is specific to the example.':
       'The number of extensions ranges from '+low+' to '+high+'. No single divisor works across these witnesses.';
    if(sizes.length!==Number(a.count))p='Among the '+sizes.length+' displayed source witnesses the extension counts range from '+low+' to '+high+'.';
    p+=' The selected witness has '+sizes[witness]+(sizes[witness]===1?' extension.':' extensions.');
    if(a.object.model==='CNF'&&b.object.model==='CNF'&&a.instance===b.instance)
      p+=' The exact construction also leaves these short clauses unchanged.';
  }
  if(a.count==null||b.count==null)p+=' A dash means the count was not computed.';
  $('law').innerHTML=`<div class="eq"><div class="stat"><b>${a.count??'—'}</b><span>Source solutions</span></div>
  <div class="factor">${factor===null?'':`× ${factor}`}${icon('arrow')}</div>
  <div class="stat"><b>${b.count??'—'}</b><span>Target solutions</span></div></div>
  <div class="explain"><h3>${esc(h)}</h3><p>${esc(p)}</p></div>${tourExplanation(a)}`;
}
function sameStructure(a,b){
  const f=a.object.fields,g=b.object.fields;
  if(f.graph&&g.graph)return JSON.stringify(f.graph)===JSON.stringify(g.graph)&&f.colors===g.colors;
  return !!f.clauses&&f.nvars===g.nvars&&JSON.stringify(f.clauses)===JSON.stringify(g.clauses);
}
function draw(){
  trace=current.examples[$('example').value];
  const last=trace.path.length-1,a=getNode(trace.path[0]),b=getNode(trace.path[last]);
  const len=a.witnesses.length;
  const scaled=[...$('contract').options].find(o=>o.value==='constant_factor');
  if(scaled){
    const factor=mode(current)==='constant_factor'?scale(trace):null;
    scaled.text=modeNames.constant_factor+(factor===null?'':' · ×'+factor);
  }
  if(!Number.isInteger(witness)||witness<0||witness>=len)witness=0;
  if(!Number.isInteger(extension)||extension<0||extension>=(b.extensions?.[witness]?.length??0))extension=0;
  if(!Number.isInteger(permutation)||permutation<0||permutation>5||!paletteAt(last)||mode(current)!=='constant_factor')permutation=0;
  if(!Number.isInteger(stepIndex)||stepIndex<0||stepIndex>=last)stepIndex=0;
  document.querySelectorAll('select').forEach(s=>s.title=s.selectedOptions[0]?.text||'');
  $('pager').innerHTML=len>1?`${mini('prev','Previous witness','data-pick="-1"')}<span>Witness ${witness+1} of ${len}${Number(a.count)>len?' shown':''}</span>${mini('next','Next witness','data-pick="1"')}`:
    len===1?'One source witness':a.count==null?'Source count unknown':'No source witnesses';
  showPanel($('left'),0);showPanel($('right'),last);
  showLaw(a,b);
  showProofs();
  showGadgets();
  $('kind').innerHTML=`<span class="badge">${current.identity?'Identity':last===1?'Direct':last+' steps'}</span>`;
  $('path').innerHTML=current.steps.length?current.steps.map((key,i)=>{
    const r=db.steps[key];
    return `<button data-step="${i}" class="${i===stepIndex?'selected':''}" aria-pressed="${i===stepIndex}">${i+1}. ${esc(title(r.source))} ${icon('arrow')} ${esc(title(r.target))}</button>`;
  }).join(''):'Identity · The instance and its witnesses stay unchanged.';
  const key=current.steps[stepIndex],r=db.steps[key];
  const details=(title,data)=>`<details><summary>${esc(title)}</summary><pre>${esc(typeof data==='string'?data:JSON.stringify(data,null,2))}</pre></details>`;
  const node=getNode(trace.path[stepIndex+1]??trace.path[0]);
  const q=db.problems[current.source].question+' → '+db.problems[strip(current.target)].question;
  const params=[...new Set([a,getNode(trace.path[stepIndex]),node,b])].map(o=>title(o.relation)+'\n'+o.parameters);
  $('stage').innerHTML=(r?`<div class="stageSummary">${esc(key)} · ${esc(r.function)} · ${esc(modeNames[r.counting])}</div>`:'')+
    (last>1&&stepIndex+1<last?'<article id="mid"></article>':'')+
    details('Problem definitions and parameters',[q,...params].join('\n\n'))+
    (trace.ports[stepIndex]?.kind==='palette'&&JSON.stringify(getNode(trace.path[stepIndex]).object.fields.clauses)==='[[1,-2]]'?
      '<p class="note">The base vertex restricts each input to true or false. Vertices a, b and c make z the OR of x₁ and ¬x₂. The edge from z to F forces that OR to be true.</p>':'')+
    (trace.ports[stepIndex]?details('Gadget wiring',trace.ports[stepIndex]):'')+
    (b.extensions?.length?details('Target solutions per source witness',b.extensions.map((g,i)=>a.witnesses[i].map(Number).join('')+' → '+g.length).join('\n')):'')+
    (r?details('Size formulas and counting rule',r.formula):'');
  if($('mid'))showPanel($('mid'),stepIndex+1);
  writeUrl();
}

let formats=[],fileStem='',timer;
function toast(message){
  const area=$('toast');
  (document.querySelector('dialog[open]')||document.body).append(area);
  area.textContent=message;
  clearTimeout(timer);timer=setTimeout(()=>{area.textContent=''},2600);
}
function download(text,name){
  const a=document.createElement('a');
  const type=name.endsWith('.svg')?'image/svg+xml;charset=utf-8':'text/plain;charset=utf-8';
  const url=URL.createObjectURL(new Blob([text],{type}));
  a.href=url;a.download=name;a.click();setTimeout(()=>URL.revokeObjectURL(url),2000);
}
async function clipboard(text){
  try{await navigator.clipboard.writeText(text);toast('Copied to clipboard')}
  catch{
    const area=document.createElement('textarea');
    (document.querySelector('dialog[open]')||document.body).append(area);
    area.value=text;area.select();
    const copied=document.execCommand('copy');area.remove();
    if(copied)toast('Copied to clipboard');
    else if($('export').open){$('code').select();toast('Use Ctrl+C or ⌘C to copy the selection')}
    else window.prompt('Copy this link',text);
  }
}
function graphText(g,kind){
  if(kind==='dot'){
    const op=g.directed?' -> ':' -- ';
    return (g.directed?'digraph':'graph')+' G {\n'+
      Array.from({length:g.nvertices},(_,i)=>'  '+i+';\n').join('')+
      g.edges.map(([a,b])=>'  '+a+op+b+';\n').join('')+'}\n';
  }
  return `p edge ${g.nvertices} ${g.edges.length}\n`+g.edges.map(([a,b])=>`e ${a+1} ${b+1}\n`).join('');
}
function textOptions(n,raw,word,article){
  const p=n.object.fields,k=n.object.model;
  const options=[];
  const add=(name,ext,text,tip)=>options.push({name,ext,text,tip});
  const body=n.full?null:p;
  if(k==='CNF'){
    const lines=p.clauses.map(c=>[...c,0].join(' '));
    add('DIMACS CNF','cnf',`p cnf ${p.nvars} ${lines.length}\n`+lines.map(c=>c+'\n').join(''),'Variable numbers start at 1. Each clause ends with 0.');
  }
  if(k==='MaxSAT'||k==='WeightedMaxSAT'){
    const {nvars,clauses}=p.cnf.fields;
    const weights=clauses.map((_,i)=>p.hard?.[i]?null:BigInt(p.weights?.[i]??1));
    const top=1n+weights.reduce((sum,w)=>sum+(w??0n),0n);
    const total=weights.reduce((sum,w)=>sum+(w??top),0n);
    const bound=p.budget??(BigInt(clauses.length)-BigInt(p.threshold));
    if(top<2n**63n&&total<2n**64n-1n){
      const rows=clauses.flatMap((c,i)=>weights[i]===0n?[]:[[weights[i]??top,...c,0].join(' ')]);
      const header=[`c accept when unsatisfied soft weight <= ${bound}`,`p wcnf ${nvars} ${rows.length} ${top}`];
      add('WCNF · 2021 format','wcnf',[...header,...rows,''].join('\n'),
        'The decision bound is a comment. Zero-cost soft rows are omitted. Count all assignments within budget, including nonoptimal ones.');
    }
  }
  if(k==='BinaryILP'||k==='PseudoBoolean'){
    const rows=p.matrix.map((row,i)=>{
      const sign=(p.relations?.[i]??'<=')==='<='?-1n:1n;
      const terms=row.flatMap((v,j)=>BigInt(v)===0n?[]:[(BigInt(v)*sign>0?'+':'')+(BigInt(v)*sign)+' x'+(j+1)]);
      return (terms.join(' ')||(p.nvars?'0 x1':'0'))+(p.relations?.[i]==='='?' = ':' >= ')+(BigInt(p.rhs[i])*sign)+' ;';
    });
    if(p.nvars&&p.matrix.length)add('OPB constraints','opb',`* #variable= ${p.nvars} #constraint= ${rows.length}\n`+rows.join('\n')+'\n','Upper bounds are negated. Keep the declared variable count for unused bits. The JSON also retains storage widths.');
  }
  if(k==='TSP'&&body?.weights.length){
    const header=['NAME: atlas','TYPE: TSP','COMMENT: decision budget '+p.budget,
      'DIMENSION: '+p.weights.length,'EDGE_WEIGHT_TYPE: EXPLICIT','EDGE_WEIGHT_FORMAT: FULL_MATRIX','EDGE_WEIGHT_SECTION'];
    add('TSPLIB · distances','tsp',[...header,...p.weights.map(r=>r.join(' ')),'EOF',''].join('\n'),'The budget is a comment. A tour solver must check that bound and use the same symmetry convention.');
  }
  const graphFormats=(g,name='')=>{
    const tip='Topology only. Keep the JSON for thresholds, colors, weights, terminals and witness conventions.';
    if(!g.directed)add(name+'DIMACS graph','col',()=>graphText(g,'col'),tip+' Vertex IDs start at 1.');
    add(name+'Graphviz DOT','dot',()=>graphText(g,'dot'),tip+' Vertex IDs start at 0.');
  };
  if(k==='Graph'||p.graph)graphFormats(k==='Graph'?p:(body??parse(raw).fields).graph.fields);
  if(p.pattern){graphFormats(p.pattern.fields,'Pattern · ');graphFormats(p.host.fields,'Host · ')}
  if(p.quadratic)add('Quadratic terms · CSV','csv',['i,j,coefficient',...p.quadratic.map(x=>x.join(',')),''].join('\n'),'Pair terms only. The JSON includes linear terms, constants and threshold.');
  if(p.triples)add('Triples · CSV','csv',['a,b,c',...p.triples.map(x=>x.join(',')),''].join('\n'),'Zero-based triples. Use JSON for part sizes and thresholds.');
  if(k==='Knapsack'||p.items){
    const items=p.items?p.items.map((v,i)=>[i,v]):p.weights.map((v,i)=>[i,v,p.profits[i]]);
    add('Items · CSV','csv',[p.items?'i,value':'i,weight,profit',...items.map(r=>r.join(',')),''].join('\n'),'Item list only. The JSON includes problem bounds.');
  }
  const pretty=raw.length>100000||/\d{16,}/.test(raw)?raw:JSON.stringify(JSON.parse(raw),null,2);
  add('Instance JSON · lossless','json',pretty,'Read with np.testing.fixtures.decode_instance. Use Trace JSON to preserve the relation ID and transformation.');
  if(word)add('Selected witness · JSON','json',JSON.stringify(word),'This is one example solution in repository coordinates.');
  article?.querySelectorAll('svg.plot').forEach((svg,i)=>add('Diagram · SVG'+(p.host?i?' · host':' · pattern':''),'svg',()=>{
    const s=svg.cloneNode(true);s.setAttribute('viewBox','0 0 540 330');s.setAttribute('width','810');s.setAttribute('height','495');
    return new XMLSerializer().serializeToString(s);
  },'Exports the visible graph preview. Full instance data is available as JSON.'));
  if(k!=='CNF'&&options.length>1){
    const i=options.findIndex(o=>o.name.startsWith('Instance JSON'));
    options.unshift(...options.splice(i,1));
  }
  return options;
}
function updateFormat(){
  const o=formats[Number($('format').value)];
  if(typeof o.text==='function')o.text=o.text();
  const cut=o.text.length>60000;
  $('formatNote').textContent=o.tip+(cut?' Preview shortened. Copy and download include all data.':'');
  $('code').value=o.text.slice(0,60000)+(cut?'\n…':'');$('code').scrollTop=0;
}
async function openExport(i,article){
  const n=getNode(trace.path[i]), word=renderedWord(i);
  if(n.full)toast('Preparing full export…');
  const raw=await fullText(n);
  formats=textOptions(n,raw,word,article);
  fileStem=n.relation;
  $('exportName').textContent='Export '+title(n.relation);
  optionList('format',formats.map((f,i)=>[String(i),f.name]),'0');
  updateFormat();$('export').showModal();
}
async function saveTrace(){
  const {id,source,target,steps,counting}=current;
  const name=$('example').value, factor=scale(trace);
  const records=trace.path.map((j,i)=>{
    const node=getNode(j);
    const record=JSON.stringify({relation:node.relation,count:node.count,step:steps[i-1]??null,
      factor:trace.factors[i-1]??null,witness:renderedWord(i)??null,
      wiring:trace.ports[i-1]??null,extensions:node.extensions?.[witness]});
    return fullText(node).then(raw=>record.slice(0,-1)+',"instance":'+raw+',"parameters":'+node.parameters+'}');
  });
  const head=JSON.stringify({schema:'np.atlas.trace/v1',id,source,target,counting,example:name,
    factor:factor===null?null:String(factor),steps});
  download(head.slice(0,-1)+',"stages":['+(await Promise.all(records)).join(',')+']}\n',id.replaceAll(':','-')+'.json');
}
function attach(){
  $('source').onchange=$('target').onchange=()=>selectPair();
  $('contract').onchange=()=>selectMode(null,null,comparisonInput());
  $('variant').onchange=()=>selectRoute(null,comparisonInput());
  initGadgets();
  $('example').onchange=()=>{
    const key=$('example').value;
    if(key.startsWith('lesson-'))return openLesson(key.slice(7));
    lesson=null;piece=stepIndex=witness=permutation=extension=0;panelViews={};draw();
  };
  $('swap').onclick=()=>{
    const v=$('source').value;$('source').value=$('target').value;$('target').value=v;selectPair();
  };
  $('link').onclick=()=>clipboard(location.href);
  $('guideBtn').onclick=$('about').onclick=()=>$('guide').showModal();
  $('home').onclick=e=>{e.preventDefault();views.clear();lastRoute.clear();history.replaceState(null,'',location.pathname);readUrl()};
  $('format').onchange=updateFormat;
  $('download').onclick=()=>{
    const f=formats[Number($('format').value)];
    download(f.text,fileStem+'.'+f.ext);
  };
  $('copy').onclick=()=>clipboard(formats[Number($('format').value)].text);
  $('saveTrace').onclick=saveTrace;
  window.addEventListener('hashchange',readUrl);
  $('explorer').addEventListener('click',e=>{
    const btn=e.target.closest('button');
    if(!btn)return;
    const d=btn.dataset;
    if(d.export!=null)openExport(Number(d.export),btn.closest('article'));
    if(d.step!=null){stepIndex=Number(d.step);draw()}
    if(d.wire!=null){
      panelViews.wire=Number(d.wire);
      draw();
      document.querySelector('[data-wire]')?.focus({preventScroll:true});
    }
    if(d.display){
      const panel=btn.closest('article');
      panelViews[panel.id]=d.display;
      draw();
      panel.querySelector('[aria-pressed="true"]')?.focus({preventScroll:true});
    }
    if(btn.id==='permute'){permutation=(permutation+1)%6;draw();$('permute').focus({preventScroll:true})}
    if(btn.id==='extension'){
      const group=getNode(trace.path.at(-1)).extensions[witness];
      extension=(extension+1)%group.length;draw();$('extension').focus({preventScroll:true});
    }
    if(d.pick){
      extension=0;
      const size=getNode(trace.path[0]).witnesses.length;
      witness=(witness+Number(d.pick)+size)%size;draw();
      document.querySelector('[data-pick="'+d.pick+'"]').focus({preventScroll:true});
    }
  });
  const highlight=(e,active)=>{
    const el=e.target.closest('[data-lit]');
    if(!el)return;
    el.closest('article,#gadget')?.querySelectorAll('[data-lit]').forEach(x=>x.classList.toggle('on',active&&x.dataset.lit===el.dataset.lit));
    if(trace.ports[0]&&trace.path.length===2){
      document.querySelectorAll('.pair [data-lit],#gadget [data-lit]').forEach(x=>x.classList.toggle('on',active&&x.dataset.lit===el.dataset.lit));
    }
  };
  for(const name of ['pointerover','pointerout','focusin','focusout'])$('explorer').addEventListener(name,e=>highlight(e,name==='pointerover'||name==='focusin'));
}
async function init(){
  document.querySelectorAll('[data-icon]').forEach(el=>{
    if(!el.hasAttribute('aria-label'))el.setAttribute('aria-label',el.textContent);
    el.insertAdjacentHTML('afterbegin',icon(el.dataset.icon));
  });
  db=JSON.parse(await inflate($('bundle').textContent));
  $('bundle').remove();
  if(db.schema!==1)throw Error('Unsupported atlas schema');
  // Supplemental proof examples share a small node pool. Rebase once
  // before indexing studies, so links and trace downloads use normal IDs.
  const demos=db.proofs.examples, offset=db.nodes.length;
  db.nodes.push(...demos.nodes);
  for(const route of db.routes){
    const t=demos.traces[route.id]?.trace;
    if(t)route.examples.proof={...t,path:t.path.map(i=>i+offset)};
  }
  const keys=Object.keys(db.problems);
  $('coverage').textContent=keys.length+' problems  ·  '+(keys.length**2).toLocaleString('en-US')+' pairs';
  const options=keys.map(k=>[k,title(k)]).sort((a,b)=>a[1].localeCompare(b[1],'en'));
  for(const key of ['source','target'])optionList(key,options);
  initImport();initProofMap(options);attach();readUrl();
  $('loading').hidden=true;$('explorer').hidden=false;
}
init().catch(err=>{$('loading').textContent='Could not open the atlas. Use a current browser with gzip support. '+err.message;console.error(err)});
