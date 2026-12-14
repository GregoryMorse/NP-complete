// A scoped comparison can include the registered construction as a baseline.
// Keep it separate from bounds on a single step and evidence for another route.
const repoFile = path => 'https://github.com/GregoryMorse/NP-complete/blob/main/np/'+path;
const proofLink = (path,label) => `<a href="${esc(repoFile(path))}" target="_blank" rel="noopener">${esc(label)} ${icon('out')}</a>`;
const niceName = id => id.replace(/[-_]/g,' ').replace(/\b(cnf|sat|nae|ilp|tsp|or4|or5)\b/g,s=>s.toUpperCase()).replace(/^./,s=>s.toUpperCase());
const contractLabels = {decision:'Decision',exact:'Exact',positive_uniform:'Uniform factor',strict_division:'Factor > 1',conditional_raw_division:'Conditional factor'};

const gapLabels={impossible:'Proven impossible · closed',would_compute_SAT_count_in_FP:'Would put #SAT in FP',would_imply_P_eq_NP:'Would imply P = NP'};
function componentHTML(id,steps=[]){
  const c=db.proofs.records[id];
  const refs=c.links.map(([name,file,line])=>proofLink(file+'#L'+line,name));
  const links=refs.length?refs[0]+(refs.length>1?
    `<details><summary>More Lean declarations</summary><div class="refs">${refs.slice(1).join('')}</div></details>`:''):
    '<span>Generated Lean declarations are listed in the audit.</span>';
  return `<div class="component">
    <h3>${esc(niceName(id))}</h3>
    <div class="note">${steps.length?'Used by '+esc(steps.join(', '))+' · ':''}${esc(c.contracts.map(k=>contractLabels[k]||niceName(k)).join(' · '))}</div>
    <p>${esc(c.scope)}</p>
    <div class="refs">${links}${c.report?proofLink(c.report,'Audit report'):''}</div>
  </div>`;
}
function showProofs(){
  const local=new Map(), other=current.scope.filter(k=>!current.compared.includes(k));
  for(const key of current.steps){
    for(const id of db.proofs.steps[key]||[]){
      if(current.scope.includes(id))continue;
      if(!local.has(id))local.set(id,[]);
      local.get(id).push(key);
    }
  }
  const bounds=[...local.keys()].filter(k=>db.proofs.records[k].localBound);
  const rest=[...local.keys()].filter(k=>!db.proofs.records[k].localBound);
  const optimum=current.attained?.example===$('example').value?current.attained:null;
  const tiny=current.tiny?.example===$('example').value?current.tiny:null;
  const final=db.proofs.terminal[current.terminal];
  const gate=current.id.startsWith('AT-assert-')&&$('example').value==='fixture';
  const related=available.find(r=>r.target===current.target&&r.terminal);
  const status=gate?'OR minimum':final?'Final-stage bound':tiny?'Instance minimum':current.identity?'Identity optimum':optimum?'OR4 scoped optimum':current.compared.length?'Scoped comparison':bounds.length?'Local bound':other.length?'Pair research':'No size proof listed';
  const badge=$('proofBadge');
  badge.textContent=status;
  badge.classList.toggle('supported',!!(final||tiny||current.identity||optimum||current.compared.length||bounds.length));
  const group=(label,ids,lead,open=false)=>ids.length?
    `<details class="proofGroup" ${open?'open':''}><summary>${label} (${ids.length})</summary>
      <p class="note">${lead}</p>${ids.map(id=>componentHTML(id,local.get(id))).join('')}</details>`:'';
  const message=optimum?
    'This example attains the three lower bounds for a single four-input OR with retained input ports and CNF width at most three. Negating an input just exchanges its two truth values. The result is local to this gadget.':
    current.compared.length?
    'This construction appears in a scoped comparison. It may be a baseline. The hypotheses and cost measures below determine what is optimal.':
    bounds.length?'Some steps have local bounds. The complete construction remains open.':
    'No scoped size result is attached to this construction. An open question does not imply a smaller construction exists.';
  $('proofSummary').innerHTML=`<h3>${status}</h3><p>${message}</p>`;
  if(current.identity){
    const sat=current.source==='3sat';
    const [name,file,line]=db.proofs.identity[sat?'three_sat_optimal':'identity_optimal'];
    const scope=sat?'each variable, clause and literal occurrence':'each counted position of each kind';
    $('proofSummary').innerHTML=`<h3>Identity optimum · scoped</h3>
      <p>The identity preserves every solution and adds nothing. It minimizes each size measure among maps that retain ${scope} in a distinct output position of the same kind. Simplifications that discard positions fall outside this scope.</p>
      <div class="refs">${proofLink(file+'#L'+line,name)}</div>`;
  }else if(final){
    const refs=[final.link,...(current.terminal==='square'?db.proofs.square:[]),...(gate?db.proofs.orGate:[])];
    const gateText=gate?'<p>For this OR, two retained inputs, one clause and two literal occurrences attain the minimum among CNFs retaining these inputs, even with arbitrary existential helpers. The B07 output wire costs one additional bit and three more clauses.</p>':'';
    $('proofSummary').innerHTML=`<h3>${gate?'Asserted OR · minimum':esc(final.label)}</h3>${gateText}
      <p>${esc(final.scope)}</p>
      <p class="note">This bound fixes the earlier steps. Lean verifies the mathematical bound under its stated hypotheses. The Python compiler and its correspondence to those hypotheses are tested separately.</p>
      <div class="refs">${refs.map(([name,file,line])=>proofLink(file+'#L'+line,name)).join('')}${proofLink('research/atlas/README.md','Comparison classes')}</div>`;
  }else if(tiny){
    const kind=current.target.endsWith('cycle')?'cycles, counting rotations once':'paths';
    $('proofSummary').innerHTML=`<h3>Minimum for this example · exhaustive check</h3>
      <p>Exactly three Hamiltonian ${kind} require at least ${tiny.vertices} vertices, and at that vertex count at least ${tiny.arcs} arcs. The check enumerated all ${tiny.checked.toLocaleString('en-US')} labeled simple directed graphs without loops on zero through ${tiny.vertices} vertices. This bound applies only to this witness count and size order.</p>
      <div class="refs">${proofLink('research/hamiltonian_ports/tiny.py','Python enumeration')}</div>`;
  }else if(optimum){
    const [n,m,l]=optimum.cost;
    const [name,file,line]=db.proofs.records['or4-projection-helpers'].links.find(([n])=>n.endsWith('.'+optimum.theorem));
    $('proofSummary').innerHTML+=`<div class="refs"><b>${n} variables · ${m} clauses · ${l} literal occurrences</b>${proofLink(file+'#L'+line,name)}</div>`;
  }
  if(current.compared.includes('exact-route-portfolio')){
    $('proofSummary').innerHTML+=`<p>For this pair the audit compares ${current.programs} exact programs by final and cumulative JSON bytes. Winners depend on the input. ${proofLink('research/atlas/PORTFOLIO.md','Route comparison')}</p>`;
  }
  if(current.rawGap){
    const gap=current.rawGap==='impossible'?
      (current.target==='3-coloring'?'A source instance has two solutions. No graph has exactly two labeled three-colorings.':'A source instance has three solutions. Raw NAE assignments come in complement pairs, except for the empty universe.') :
      current.rawGap==='would_compute_SAT_count_in_FP'?'An exact reduction to labeled graph coloring would give a polynomial-time algorithm for counting SAT models.':'An exact reduction to labeled graph coloring would imply P = NP.';
    const alt=available.find(r=>mode(r)==='normalized');
    const adaptive=['nae-3sat','positive-nae-3sat'].includes(current.source)&&current.target==='graph-coloring';
    const method=adaptive?' The adaptive argument uses at most n + 1 palette sizes for n SAT variables.':'';
    $('proofSummary').innerHTML+=`<p><b>${gapLabels[current.rawGap]}</b> · ${gap}${method}
      ${proofLink('PARSIMONY_LIMITS.md#all-193-raw-gaps-in-the-selected-fifty','Count argument')}
      ${proofLink('research/atlas/RawCounts.lean','Lean lemmas')}</p>
      <p>Keep the original target and divide by ${scale(trace)}, or use the normalized witness convention.</p>`;
    if(alt){
      const switcher=document.createElement('button');
      switcher.className='outlined';
      switcher.textContent='See exact normalized construction';
      switcher.onclick=()=>selectPair(alt,comparisonInput());
      $('proofSummary').appendChild(switcher);
    }
  }
  if(related&&!final){
    const switcher=document.createElement('button');
    switcher.className='outlined';
    switcher.textContent='See '+db.proofs.terminal[related.terminal].label.toLowerCase();
    switcher.onclick=()=>selectPair(related,comparisonInput());
    $('proofSummary').appendChild(switcher);
  }
  $('proofList').innerHTML=
    group('Comparisons naming this construction',current.compared,'Check the counting convention and the fixed parts of the construction.',true)+
    group('Local bounds on steps',bounds,'These results concern individual components. Check which contracts and input restrictions apply.',!current.compared.length)+
    group('Other results for this ordered pair',other,'A separate plan, restricted family or different counting convention may be involved. The selected route has no explicit match to these results.',!current.compared.length&&!bounds.length)+
    group('Further Lean evidence by step',rest,'These records can establish correctness, counting or a restricted bound. They do not establish end-to-end optimality.');
}

function initProofMap(options){
  const info=db.proofs;
  $('manifest').innerHTML=proofLink('optimality_atlas.json','Route audit JSON')+proofLink('research/atlas/comparisons.csv','Final stages CSV')+proofLink('OPTIMALITY.md','Research notes');
  const pairs=new Map();
  for(const route of db.routes){
    if(strip(route.target)!==route.target)continue;
    const id=route.source+'/'+route.target, old=pairs.get(id);
    if(!old||route.terminal||(!old.terminal&&route.compared.length>old.compared.length))pairs.set(id,route);
  }
  const diagonal=[...pairs.values()].filter(r=>r.identity);
  const terminal=[...pairs.values()].filter(r=>r.terminal).length;
  const portfolio=[...pairs.values()].filter(r=>r.programs).length;
  const raw=info.raw, totals=info.gapCounts;
  $('rawTotals').textContent=`Raw exact counts · ${raw.closed.toLocaleString('en-US')} closed (${raw.implemented.toLocaleString('en-US')} implemented, ${raw.proved_impossible} proven impossible). Of ${raw.deferred} deferred pairs, ${totals.would_compute_SAT_count_in_FP||0} would put #SAT in FP and ${totals.would_imply_P_eq_NP||0} have only a P = NP implication. Each gap offers scaled and normalized alternatives.`;
  $('proofTotals').textContent=`${info.scoped.toLocaleString('en-US')} pairs have scoped audits, including ${diagonal.length} identities and ${portfolio} finite route portfolios. ${terminal} pairs also have final-stage bounds. ${info.width} pairs have witness-width results. Global optima recorded for ${info.globalCount} pairs.`;
  const list=()=>{
    const source=$('proofSource').value, filter=$('proofFilter').value;
    const rows=[];
    for(const [target,label] of options){
      const route=pairs.get(source+'/'+target), keys=route.scope;
      if((filter==='portfolio'&&!route.programs)||(filter==='rawGap'&&!route.rawGap))continue;
      const scoped=route.identity||keys.length>0, width=keys.some(id=>id.startsWith('witness-width-'));
      if((filter==='terminal'&&!route.terminal)||(filter==='scoped'&&!keys.length)||(filter==='identity'&&!route.identity)||(filter==='width'&&!width))continue;
      if(Object.hasOwn(gapLabels,filter)&&filter!==route.rawGap)continue;
      const badge=filter==='rawGap'||Object.hasOwn(gapLabels,filter)?gapLabels[route.rawGap]:
        filter==='terminal'?'Final-stage bound':route.programs?'Finite portfolio':route.identity?'Identity optimum':width?'Width bound':keys.length?'Scoped result':'No route result';
      rows.push(`<button data-route="${esc(route.id)}"><span>${esc(label)}</span><span class="badge ${scoped||route.terminal?'supported':'neutral'}">${badge}</span>${icon('next')}</button>`);
    }
    $('proofRows').innerHTML=rows.join('')||'<p class="note">No targets match this filter for the selected source.</p>';
    $('proofRows').scrollTop=0;
    $('matched').textContent=rows.length+' of '+options.length+' targets';
  };
  optionList('proofSource',options);
  $('proofFilter').onchange=$('proofSource').onchange=list;
  $('proofMapBtn').onclick=$('allProofs').onclick=()=>{
    $('proofSource').value=current.source;
    $('proofFilter').value='all';
    list();$('proofMap').showModal();
  };
  $('proofRows').onclick=e=>{
    const route=e.target.closest('[data-route]')?.dataset.route;
    if(!route)return;
    $('proofMap').close();
    const r=db.routes.find(r=>r.id===route);
    $('source').value=r.source;$('target').value=r.target;
    selectPair(r);
    $('proofs').focus();
  };
  $('proofBadge').onclick=()=>$('proofs').focus();
}
