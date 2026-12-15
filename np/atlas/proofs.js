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
    if(current.compared.includes('computed-cnf-subsumption')){
      const goal=current.terminal==='clauses'?'size_minimum':'frontend_minima';
      refs.push(db.proofs.records['computed-cnf-subsumption'].links.find(([name])=>name.endsWith('.'+goal)));
    }
    if(current.compared.includes('computed-linear-bounds')){
      refs.push(db.proofs.records['computed-linear-bounds'].links.find(([name])=>name.endsWith('.minima')));
    }
    const square=current.compared.includes('computed-square-contacts');
    if(square){
      const links=db.proofs.records['computed-square-contacts'].links;
      for(const id of ['ContactGuards.minimum','SquareMinimum.optimum','SquareCut.counts']){
        refs.push(links.find(([name])=>name.endsWith('.'+id)));
      }
    }
    const covers=current.compared.includes('computed-permutation-covers');
    if(covers){
      const links=db.proofs.records['computed-permutation-covers'].links;
      for(const id of ['CoverSupport.alternating_iff','CoverTable.optimum','CoverWalks.counts']){
        refs.push(links.find(([name])=>name.endsWith('.'+id)));
      }
    }
    const sets=current.compared.includes('computed-set-obligations');
    if(sets){
      const links=db.proofs.records['computed-set-obligations'].links;
      const validity={'hitting-set':'hit','set-cover':'covered','set-packing':'packed','exact-cover':'unique_hit'};
      for(const id of ['SetBasis.mandatory','SetMaps.minimum','SetMaps.'+validity[current.target],'SetMaps.counts']){
        refs.push(links.find(([name])=>name.endsWith('.'+id)));
      }
    }
    const component=current.compared.find(k=>k.startsWith('computed-interface-'));
    if(component){
      const links=db.proofs.records[component].links;
      const scaleName={'subset-sum':'sum',partition:'partition',knapsack:'knapsack'}[current.target];
      const colorGoal={'graph-coloring':'raw_minimum','list-3-coloring':'gm02_minimum','precoloring-extension-3':'gm03_minimum'}[current.target];
      const goals={
        capacity:['AtlasMatch.reservation','AtlasMatch.capacity','AtlasMatch.capacity_counts'],
        conflicts:['AtlasMatch.edge','AtlasMatch.minimum','AtlasMatch.counts'],
        colors:['AtlasColors.tables','AtlasColors.'+colorGoal,'AtlasPairs.counts'],
        costs:['AtlasPrices.minimum','AtlasPrices.equality','AtlasPrices.counts'],
        amounts:['AtlasScale.multiples','AtlasAmounts.'+scaleName+'_minimum','AtlasAmounts.'+scaleName+'_valid'],
        triples:['AtlasTriples.semantics','AtlasTriples.minimum','AtlasTriples.valid']
      };
      for(const id of goals[current.terminal]){
        refs.push(links.find(([name])=>name.endsWith('.'+id)));
      }
    }
    const star=current.compared.includes('computed-star-conflicts');
    if(star){
      refs.push(db.proofs.records['computed-star-conflicts'].links.find(([name])=>name.endsWith('.amo_minimum')));
    }
    const gateText=gate?'<p>For this OR, two retained inputs, one clause and two literal occurrences attain the minimum among CNFs retaining these inputs, even with arbitrary existential helpers. The B07 output wire costs one additional bit and three more clauses.</p>':'';
    $('proofSummary').innerHTML=`<h3>${gate?'Asserted OR · minimum':esc(final.label)}</h3>${gateText}
      <p>${esc(final.scope)}</p>
      ${square?'<p>For each extra scoring edge, a private guard needs at least two helpers and four edges, even if its internal graph has any simple shape. One square meets both bounds. Lean also verifies the unit-clause and contradiction branches, and proves that every satisfying assignment gives exactly one cut with vertex 0 fixed.</p>':''}
      ${covers?'<p>Every retained edge occurs in at least one permutation cover. Small examples with retained edges show a matching for each one. Covers may split into several cycles, so preserving only Hamiltonian solutions could allow more deletions. Lean checks the matching search and the original witness counts.</p>':''}
      ${sets?'<p>Keep the original choice bits and budget. Each nontrivial requirement must follow from a single row in the other system, in both directions. Lean proves every surviving group is mandatory under this rule. This minimizes both requirements and incidences, even if a competitor introduces new groups.</p>':''}
      ${component?'<p>'+esc({
        capacity:'Each selected triple needs its own position in each of the three parts. The proof checks that both layouts attain the bound even on inputs with no solution.',
        conflicts:'Lean checks the two-choice test and the conversion from perfect matching. The complement graph exchanges conflicts and compatible pairs.',
        colors:'A shared color gives a concrete test for necessity. Assign it at both ends of a retained edge. Removing that edge changes the allowed pairs at these vertices.',
        costs:'The budget is zero. Only tours using zero-cost edges qualify. At n cities, the dense payload takes n(n−1)/2 + 1 bits, counting each unordered pair once.',
        amounts:'Lean proves the minimum even when positive rational scaling is allowed, as long as every resulting value is integral. A row of zeros uses divisor one.',
        triples:'Position order can change but multiplicity matters. In NAE, reversing all three signs exchanges the all-true and all-false failures.'
      }[current.terminal])+'</p>':''}
      ${star?'<p>The special star branch bypasses subsumption. If every edge has the same positive weight and only one fits, any equivalent CNF with no helpers needs at least one clause per pair of edges. If all edges fit together, no clauses are needed.</p>':''}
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
  const score=r=>[Number(!!r.terminal),Number(r.counting==='bijective'),
    Number(r.counting==='constant_factor'),r.compared.length];
  for(const route of db.routes){
    if(strip(route.target)!==route.target)continue;
    const id=route.source+'/'+route.target, old=pairs.get(id);
    // Prefer a proved comparison on the original witness convention.
    const candidate=score(route), prior=old&&score(old);
    const diff=old?candidate.findIndex((v,i)=>v!==prior[i]):-1;
    if(!old||diff>=0&&candidate[diff]>prior[diff])pairs.set(id,route);
  }
  const diagonal=[...pairs.values()].filter(r=>r.identity);
  const terminal=[...pairs.values()].filter(r=>r.terminal).length;
  const portfolio=[...pairs.values()].filter(r=>r.programs).length;
  const raw=info.raw, totals=info.gapCounts;
  $('rawTotals').textContent=`Raw exact counts · ${raw.closed.toLocaleString('en-US')} closed (${raw.implemented.toLocaleString('en-US')} implemented, ${raw.proved_impossible} proven impossible). Of ${raw.deferred} deferred pairs, ${totals.would_compute_SAT_count_in_FP||0} would put #SAT in FP and ${totals.would_imply_P_eq_NP||0} have only a P = NP implication. Each gap offers scaled and normalized alternatives.`;
  $('proofTotals').textContent=`${info.scoped.toLocaleString('en-US')} pairs have scoped audits, including ${diagonal.length} identities and ${portfolio} finite route portfolios. ${info.computed} of ${terminal} final-stage comparisons have checked construction bounds. ${info.width} pairs have witness-width results. Global optima recorded for ${info.globalCount} pairs.`;
  optionList('proofSource',options);
  const show=initPairGrid(options,pairs,r=>{
    $('proofMap').close();
    $('source').value=r.source;$('target').value=r.target;
    selectPair(r);
    $('proofs').focus();
  });
  $('proofMapBtn').onclick=$('allProofs').onclick=show;
  $('proofBadge').onclick=()=>$('proofs').focus();
}

// The same two axes drive all three views. A raw outcome belongs to a pair,
// a scoped bound to a named construction and a diagram to one specific step.
function initPairGrid(options,pairs,openProof){
  const grid=$('pairGrid'), n=options.length, studies=studyIndex();
  const labels={
    identity:'Identity',computed:'Clause or linear minimum',square:'Max Cut minimum',covers:'Cover support',sets:'Set requirements',interfaces:'Pairs, triples & fields',terminal:'Other final stage',
    scoped:'Other scoped audit',open:'Open',implemented:'Exact reduction',
    impossible:'Proven impossible',would_compute_SAT_count_in_FP:'Would put #SAT in FP',
    would_imply_P_eq_NP:'P = NP implication only',direct:'Single step',composed:'Step in a route',none:'No diagram'
  };
  const keys=options.map(([key])=>key);
  const items=[];
  grid.style.setProperty('--count',n);
  $('mapDims').textContent=n+' × '+n;
  // Roving focus keeps all cells accessible without adding 2,500 tab stops.
  grid.innerHTML=keys.map((source,y)=>'<div role="row">'+keys.map((target,x)=>{
    const route=pairs.get(source+'/'+target);
    const study=studies.get(source)?.get(target);
    const computed=route.compared.some(k=>k==='computed-cnf-subsumption'||k==='computed-linear-bounds');
    const square=route.compared.includes('computed-square-contacts');
    const covers=route.compared.includes('computed-permutation-covers');
    const sets=route.compared.includes('computed-set-obligations');
    const interfaces=route.compared.some(k=>k.startsWith('computed-interface-'));
    const scoped=route.identity?'identity':computed?'computed':square?'square':covers?'covers':sets?'sets':interfaces?'interfaces':
      route.terminal?'terminal':route.scope.length?'scoped':'open';
    const raw=route.rawGap||'implemented', art=!study?'none':study.depth===1?'direct':'composed';
    const name=options[y][1]+' → '+options[x][1];
    items.push({source,target,route,study,scoped,raw,art,name,x,y});
    return '<button role="gridcell" tabindex="-1" data-pos="'+(y*n+x)+'"></button>';
  }).join('')+'</div>').join('');
  const cells=[...grid.querySelectorAll('button')];
  let selected, view, filter, shown, preset;
  const byId=new Map(db.routes.map(r=>[r.id,r]));
  function axes(i){
    const {x,y}=items[i];
    $('axisRow').textContent='↓ '+options[y][1];
    $('axisCol').textContent=options[x][1]+' →';
  }
  grid.onpointerover=e=>{
    if(e.target.dataset.pos!=null)axes(+e.target.dataset.pos);
  };
  grid.onpointerleave=()=>axes(selected);
  function choose(i,focus=false){
    if(selected!=null){
      cells[selected].tabIndex=-1;
      cells[selected].removeAttribute('aria-selected');
    }
    selected=i;
    axes(i);
    const c=cells[i], entry=items[i];
    c.tabIndex=0;
    c.setAttribute('aria-selected','true');
    if(focus)c.focus({preventScroll:true});
    grid.style.setProperty('--row',entry.y);
    grid.style.setProperty('--col',entry.x);
    $('mapPair').textContent=entry.name;
    $('mapStatus').textContent=view==='scoped'&&entry.route.terminal
      ? db.proofs.terminal[entry.route.terminal].label:labels[entry[view]];
    $('proofSource').value=entry.source;
    const art=$('mapStudy');
    art.hidden=!entry.study;
    preset=null;
    if(entry.study){
      const [route,id,,caption]=entry.study.study;
      preset=preferred(byId.get(route),id);
      art.title='Study '+caption;
      art.setAttribute('aria-label',art.title);
      const k=scale(preset.route.examples[preset.key]), kind=mode(preset.route);
      const note=kind==='normalized'?'Normalized':kind==='decision_only'?'Decision':
        kind==='constant_factor'?(k?'Scaled ×'+k:'Scaled'):'Exact';
      art.innerHTML=thumbnail(preset)+'<span>'+note+' gadget '+icon('next')+'</span>';
    }
    list(entry);
  }
  function matches(e){
    switch(filter){
      case 'all': case 'raw':return true;
      case 'illustrated':return !!e.study;
      case 'portfolio':return !!e.route.programs;
      case 'terminal':return !!e.route.terminal;
      case 'width':return e.route.scope.some(key=>key.startsWith('witness-width-'));
      case 'scoped':return e.route.scope.length>0;
      case 'rawGap':return !!e.route.rawGap;
      default:return e.raw===filter||e.scoped===filter||e.route.terminal===filter;
    }
  }
  function list(entry){
    const rows=[];
    for(const i of shown[entry.y]){
      const e=items[i], r=e.route;
      const badge=filter==='portfolio'?'Finite portfolio':filter==='width'?'Width bound':
        filter==='terminal'?'Final-stage bound':e.scoped==='interfaces'&&view==='scoped'?db.proofs.terminal[r.terminal].label:view==='raw'&&r.rawGap?gapLabels[r.rawGap]:labels[e[view]];
      rows.push(`<button data-route="${esc(r.id)}" data-index="${i}" ${i===selected?'aria-current="true"':''}>
        <span>${esc(options[e.x][1])}</span><span class="badge" data-kind="${e[view]}">${esc(badge)}</span>${icon('next')}</button>`);
    }
    const box=$('proofRows');
    box.innerHTML=rows.join('')||'<p class="note">No targets match this filter for the selected source.</p>';
    const active=box.querySelector('[aria-current]');
    box.scrollTop=active?active.offsetTop-box.clientHeight/2+active.offsetHeight/2:0;
    $('matched').textContent=rows.length+' of '+n+' targets';
  }
  // A filter can hide the old selection. Prefer a matching column in
  // the same source row. Explicit grid clicks still inspect any pair.
  function chooseInRow(i){
    const row=shown[items[i].y];
    choose(row.includes(i)||!row.length?i:row[0]);
  }
  function refresh(i){
    filter=$('proofFilter').value;
    view=filter==='illustrated'?'art':filter==='raw'||filter==='rawGap'||Object.hasOwn(gapLabels,filter)?'raw':'scoped';
    const tab=view==='art'?'illustrated':view==='raw'?'raw':'all';
    $('mapHint').textContent='Pick a square or use the arrow keys. Press Enter to open '+
      (view==='art'?'its gadget when available.':'its evidence.');
    for(const b of $('mapViews').children)b.setAttribute('aria-pressed',String(b.dataset.view===tab));
    const totals=new Map();
    shown=keys.map(()=>[]);
    for(const [j,e] of items.entries()){
      const c=cells[j], key=e[view], match=matches(e);
      if(match)shown[e.y].push(j);
      c.dataset.kind=key;
      c.classList.toggle('dim',!match&&view!=='art');
      c.title=e.name+' · '+labels[key];
      c.setAttribute('aria-label',c.title);
      totals.set(key,(totals.get(key)||0)+1);
    }
    $('mapKey').innerHTML=Object.keys(labels).filter(k=>totals.has(k)).map(k=>
      `<span data-kind="${k}"><i></i>${esc(labels[k])} <b>${totals.get(k).toLocaleString('en-US')}</b></span>`).join('');
    // Some views have no entry at all for the current source, e.g.
    // cover support starts in the Hamiltonian family. Open a visible cell.
    const fallback=shown[items[i].y].length?i:shown.find(row=>row.length)?.[0]??i;
    chooseInRow(fallback);
  }
  function visit(p){
    $('proofMap').close();
    visitPreset(p);
    window.scrollTo(0,0);
  }
  function open(i){
    const e=items[i];
    if(view==='art'&&e.study){
      const [r,id]=e.study.study;
      visit(preferred(byId.get(r),id));
    }else openProof(e.route);
  }
  $('openPair').onclick=()=>openProof(items[selected].route);
  $('mapStudy').onclick=()=>visit(preset);
  $('mapViews').onclick=e=>{
    const v=e.target.closest('button')?.dataset.view;
    if(v){$('proofFilter').value=v;refresh(selected)}
  };
  grid.onclick=e=>{
    const c=e.target.closest('button');
    if(c)choose(Number(c.dataset.pos));
  };
  grid.onkeydown=e=>{
    if(e.altKey||e.ctrlKey||e.metaKey)return;
    const {x,y}=items[selected];
    const moves={ArrowUp:-n,ArrowDown:n,ArrowLeft:x?-1:0,ArrowRight:x<n-1?1:0,Home:-x,End:n-x-1};
    if(e.key==='Enter'){e.preventDefault();open(selected);return}
    if(!Object.hasOwn(moves,e.key))return;
    e.preventDefault();
    const next=selected+moves[e.key];
    if(items[next])choose(next,true);
  };
  $('proofFilter').onchange=()=>refresh(selected);
  $('proofSource').onchange=()=>chooseInRow($('proofSource').selectedIndex*n+items[selected].x);
  $('proofRows').onclick=e=>{
    const b=e.target.closest('[data-index]');
    if(b)open(Number(b.dataset.index));
  };
  return ()=>{
    $('proofFilter').value='all';
    $('proofMap').showModal();
    $('proofMap').scrollTop=0;
    refresh(keys.indexOf(current.source)*n+keys.indexOf(strip(current.target)));
  };
}
