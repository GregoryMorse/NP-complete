// Run from the developer console of a freshly opened, generated atlas.
// No requests, file downloads or clipboard writes. Restore the initial selection.
(async () => {
  const check=(ok,message)=>{if(!ok)throw Error(message)};
  const original=location.href, oldDownload=download, updateURL=writeUrl;
  const pick=(key,value)=>{const s=$(key);s.value=value;s.onchange()};
  try {
    pick('source','sat');pick('target','undirected-hamiltonian-cycle');
    check(current.id==='AT-rings-sat-dhc-H02'&&getNode(trace.path.at(-1)).params.n_v===12,'compact undirected default');
    pick('variant','H06-sat');
    check(current.id==='H06-sat'&&$('right').querySelector('.tour'),'H06 tour overview');
    check($('example').selectedOptions[0].value==='binary','H06 default');
    pick('example','equivalent');
    document.querySelector('[data-pick="1"]').click();
    $('right').querySelector('[data-display=levels]').click();
    check($('right').querySelectorAll('g[data-node]').length===getNode(trace.path.at(-1)).params.n_v,'layered H06 graph');
    $('right').querySelector('[data-display=graph]').click();
    const beforeSwitch=location.hash;
    check($('right').querySelectorAll('g[data-node]').length===getNode(trace.path.at(-1)).params.n_v,'full H06 graph');
    pick('variant','CREF-sat-dhc-uhc');
    check($('example').value==='equivalent'&&witness===1,'carry input across constructions');
    pick('example','fixture');
    pick('variant','H06-sat');
    check(location.hash===beforeSwitch&&panelViews.right==='graph'&&witness===1,'restore direct input, witness and view');
    pick('contract','decision_only');pick('example','eight');pick('contract','bijective');
    check(location.hash===beforeSwitch,'restore construction after unavailable input');
    $('proofMapBtn').click();
    check($('proofRows').children.length===50,'all raw target relations');
    const grid=$('pairGrid'), squares=[...grid.querySelectorAll('[role=gridcell]')];
    const countSquares=key=>squares.filter(c=>c.dataset.kind===key).length;
    const square=(source,target)=>{
      const ids=[...$('proofSource').options].map(o=>o.value);
      return squares[ids.indexOf(source)*ids.length+ids.indexOf(target)];
    };
    check(squares.length===2500&&countSquares('computed')===289&&countSquares('square')===49&&
      countSquares('covers')===25&&countSquares('sets')===10&&countSquares('interfaces')===17&&countSquares('terminal')===0&&countSquares('identity')===50,'scoped proof matrix');
    check(squares.at(-1).getBoundingClientRect().bottom<=$('mapKey').getBoundingClientRect().top&&
      $('mapKey').getBoundingClientRect().bottom<=grid.parentNode.getBoundingClientRect().bottom+1,'unclipped grid and key');
    check(grid.querySelector('[aria-selected]')===square('sat','undirected-hamiltonian-cycle'),'current pair on map');
    $('mapViews').querySelector('[data-view=raw]').click();
    check(countSquares('implemented')===2307&&countSquares('impossible')===145&&
      countSquares('would_compute_SAT_count_in_FP')===48,'raw counts on map');
    square('3sat','3-coloring').click();
    check($('mapStatus').textContent==='Proven impossible'&&$('proofSource').value==='3sat','original witness outcome');
    $('mapViews').querySelector('[data-view=illustrated]').click();
    check(countSquares('direct')===181&&countSquares('composed')===1892&&countSquares('none')===427,'illustrated coverage');
    check($('mapStudy').querySelector('.studyArt svg')&&!$('mapStudy').hidden,'map preview');
    $('mapStudy').click();
    check(!$('proofMap').open&&current.source==='3sat'&&strip(current.target)==='3-coloring'&&lesson,'map to witness diagram');
    $('proofMapBtn').click();
    squares[0].click();
    for(const key of ['ArrowLeft','ArrowUp','ArrowDown','ArrowRight']){
      grid.dispatchEvent(new KeyboardEvent('keydown',{key,bubbles:true,cancelable:true}));
    }
    check(document.activeElement===squares[51]&&squares[51].getAttribute('aria-selected')==='true'&&
      squares.filter(c=>c.tabIndex===0).length===1,'keyboard navigation and edge clamping');
    square('sat','3sat').click();
    pick('proofFilter','square');
    check(square('sat','max-cut').getAttribute('aria-selected')==='true'&&
      $('mapPair').textContent.endsWith('Max-Cut'),'preview follows the filter');
    check($('proofRows').children.length===1&&$('proofRows').querySelector('[data-route="AT-min-K25-cut-sat"]'),'Max Cut minimum filter');
    pick('proofFilter','computed');
    check($('proofRows').querySelector('[data-route="AT-min-R02P"]'),'computed minimum filter');
    pick('proofFilter','rawGap');
    check($('proofRows').children.length===4&&$('proofRows').textContent.includes('#SAT in FP'),'four raw SAT gaps');
    pick('proofFilter','portfolio');
    check($('proofRows').querySelector('[data-route="AT-min-R02P"]'),'exact portfolio filter');
    pick('proofFilter','terminal');
    check($('proofRows').querySelector('[data-route="AT-min-R02P"]'),'separate final-stage comparison');
    $('proofRows').querySelector('[data-route="AT-min-R02P"]').click();
    check($('proofSummary').querySelector('a').href.includes('Scopes.lean#L'),'terminal bound');
    check($('proofSummary').querySelector('a[href*="AtlasCNF.lean#L"]'),'computed bound source');
    pick('variant','R02P');
    check($('proofSummary').querySelector('a').href.includes('OR4Occurrence.lean#L'),'exact scope anchor');
    pick('contract','decision_only');
    check($('proofSummary').querySelector('a').href.includes('OR4CoreBounds.lean#L'),'decision scope anchor');
    pick('example','binary');
    check(!$('proofSummary').querySelector('a'),'bound applies only to wide clause');
    pick('source','3sat');pick('target','3sat');
    check($('proofBadge').textContent==='Identity optimum','3SAT scoped identity');
    check($('proofSummary').querySelector('a').href.includes('IdentityCost.lean#L'),'identity source link');
    $('proofMapBtn').click();pick('proofFilter','identity');
    check($('proofRows').children.length===1&&$('proofRows').querySelector('[data-route="R01-3sat"]'),'diagonal filter');
    pick('proofFilter','terminal');
    check(!$('proofRows').querySelector('[data-route="R01-3sat"]'),'identity excluded from terminal-only pairs');
    $('proofMap').close();
    const sizes=(n,m,count)=>{
      const out=getNode(trace.path.at(-1));
      check(out.params.n_v===n&&out.params.m_a===m&&out.count===String(count),'size '+current.id);
    };
    pick('target','directed-hamiltonian-cycle');
    sizes(4,9,3);
    check($('proofSummary').querySelector('a').href.endsWith('tiny.py'),'small graph minimum');
    const ringNodes=()=>[...$('right').querySelectorAll('g[data-node]')].map(n=>n.getAttribute('transform')).join();
    const ring=ringNodes();
    check($('right').textContent.includes('00')&&$('right').textContent.includes('11'),'assignment labels');
    document.querySelector('[data-pick="1"]').click();
    check(ringNodes()===ring&&$('law').textContent.includes('starts at 2'),'stable graph changes selected start');
    pick('example','ternary');sizes(8,21,7);
    check(!$('proofSummary').querySelector('a'),'bound restricted to binary example');
    pick('example','binary');pick('variant','AT-port-3sat-dhc');sizes(20,40,3);
    pick('variant','H03-3sat');sizes(75,154,3);
    check($('law').textContent.includes('3×8 + 10×5 + 1 = 75'),'gate explanation');
    pick('contract','decision_only');sizes(14,29,4);
    pick('target','directed-hamiltonian-path');sizes(3,3,3);
    check(Object.keys(current.examples).length===9,'path example count');
    pick('example','fixture');sizes(1,0,1);
    check($('right').querySelectorAll('g[data-node]').length===1,'singleton visible');
    pick('variant','AT-port-3sat-dhp');sizes(14,27,1);
    pick('variant','C10-3sat-directed-hamiltonian-path');sizes(31,61,1);
    check($('law').textContent.includes('Splitting the root')&&$('right').querySelector('.tour'),'root split overview');
    pick('example','binary');sizes(76,154,3);
    pick('example','eight');check(getNode(trace.path.at(-1)).count==='0','contradiction on original path');
    $('home').click();
    pick('source','3sat');pick('target','3-coloring');pick('contract','constant_factor');pick('example','binary');
    check($('contract').length===2 && $('right').querySelectorAll('g[data-node]').length===10,'color graph');
    check($('right').querySelectorAll('.plot path').length===18,'color gadget edges');
    const x2=document.querySelector('#left .lit[data-lit="2"]');
    x2.focus();
    check($('right').querySelectorAll('g.on').length===2,'linked literal ports');
    let saved;
    download=text=>{saved=JSON.parse(text)};
    const examples=new Set();
    for(let i=0;i<6;i++){
      await saveTrace();
      const last=saved.stages.at(-1), w=last.witness;
      check(last.count==='18'&&saved.factor==='6'&&last.instance.fields.graph.fields.edges.every(([a,b])=>w[a]!==w[b]),'color witness');
      examples.add(w.join(''));$('permute').click();
    }
    check(examples.size===6,'distinct permutations');
    document.querySelector('[data-pick="1"]').click();
    check(witness===1,'witness navigation');
    pick('contract','normalized');
    check(witness===1&&!$('permute')&&getNode(trace.path.at(-1)).count==='3','normalized coloring');
    await openExport(0,$('left'));
    check($('code').value==='p cnf 2 1\n1 -2 0\n','CNF export');
    $('export').close();
    await openExport(1,$('right'));
    for(let i=0;i<formats.length;i++){
      pick('format',String(i));
      const text=$('code').value;
      if(formats[i].ext==='svg')check(!new DOMParser().parseFromString(text,'image/svg+xml').querySelector('parsererror'),'SVG export');
      if(formats[i].ext==='col')check(text.startsWith('p edge 10 18\n'),'graph export');
    }
    $('export').close();
    pick('source','sat');pick('target','3sat');
    check(current.id==='R02P'&&scale(trace)===1n,'exact SAT');
    pick('contract','decision_only');await saveTrace();
    check(saved.factor===null&&saved.stages[0].count==='15'&&saved.stages[1].count==='24','decision multiplicity');
    const two=getNode(trace.path.at(-1)).extensions.findIndex(group=>group.length===2);
    for(let i=0;i<two;i++)document.querySelector('[data-pick="1"]').click();
    const before=renderedWord(1);
    $('extension').click();
    check(extension===1&&String(renderedWord(1))!==String(before),'second extension');
    readUrl();check(extension===1&&witness===two,'deep link');
    pick('example','eight');check(getNode(trace.path.at(-1)).count==='0','unsat');
    $('swap').click();check(current.source==='3sat'&&current.target==='sat','swap');
    const multi=db.routes.find(r=>r.steps.length>=3);
    location.hash='route='+encodeURIComponent(multi.id)+'&step=1&example=negative';
    readUrl();check(!!$('mid')&&stepIndex===1,'intermediate panel');
    document.querySelector('[data-step="0"]').click();
    await saveTrace();
    check(saved.stages.length===multi.steps.length+1&&saved.id===multi.id,'multi-step trace');
    pick('source','circuit-sat');pick('target','3sat');
    check(current.id==='AT-assert-3sat'&&$('left').querySelector('[data-gate=or]'),'asserted circuit default');
    check(getNode(trace.path[1]).params.n===2&&getNode(trace.path[1]).params.m===1,'asserted OR');
    pick('variant','B07-3sat');check(getNode(trace.path[1]).params.m===4,'definitional gate');
    pick('variant','AT-assert-3sat');pick('example','mixed');
    for(const op of ['xor','and','or','not'])check($('left').querySelector('[data-gate='+op+']'),'gate '+op);
    check(getNode(trace.path[1]).params.n===3&&getNode(trace.path[1]).params.m===3,'mixed formula');
    $('left').querySelector('[data-display=table]').click();
    check($('left').querySelector('table'),'wire table');
    readUrl();check($('left').querySelector('table'),'remember wire table');
    $('left').querySelector('[data-display=gates]').click();
    pick('example','imply');check(getNode(trace.path[1]).count==='3','implication');
    pick('example','nimply');check(getNode(trace.path[1]).count==='1','nonimplication');
    pick('example','cimply');check(getNode(trace.path[1]).count==='3','converse implication');
    pick('example','cnimply');check(getNode(trace.path[1]).count==='1','converse nonimplication');
    pick('source','3sat');pick('target','max-cut');pick('example','binary');
    for(const file of ['ContactGuards','SquareMinimum','SquareCut']){
      check($('proofSummary').querySelector('a[href*="'+file+'.lean#L"]'),'square proof '+file);
    }
    check(getNode(trace.path[1]).params.n_v===28&&$('right').querySelector('[data-wire]'),'small cut');
    for(let i=0;i<8;i++){
      check($('right').querySelectorAll('g[data-node]').length===5,'one square and one contact');
      const score=$('right').querySelector('[data-square-score]');
      const [right,wrong]=score.querySelectorAll('[data-best]');
      check(right.dataset.ways==='1'&&[[4,3],[5,2]].some(([x,y])=>x===+right.dataset.best&&y===+wrong.dataset.best),
        'local maximum, unique helper word and strict margin');
      $('right').querySelector('[data-wire]').click();
    }
    $('right').querySelector('[data-display=levels]').click();
    check($('right').querySelectorAll('g[data-node]').length===28,'full cut graph');
    pick('source','weighted-partial-maxsat');pick('target','weighted-partial-maxsat');pick('example','fixture');
    const wcnf=getNode(trace.path[0]);
    const rows=textOptions(wcnf,wcnf.instance).find(f=>f.ext==='wcnf').text.trim().split('\n');
    check(rows[1]==='p wcnf 2 3 7'&&rows[3]==='7 -1 2 0','WCNF hard row');
    pick('source','tsp');pick('target','tsp');pick('example','fixture');
    check($('left').querySelectorAll('g[data-node]').length===3,'TSP triangle');
    check(db.routes.filter(r=>r.terminal).length===390,'terminal plans');
    check($('rawTotals').textContent.includes('2,452')&&!$('rawTotals').textContent.includes('undefined'),'count closure');
    $('proofMapBtn').click();pick('proofSource','nae-3sat');pick('proofFilter','would_compute_SAT_count_in_FP');
    check($('proofRows').children.length===1,'stronger NAE counting implication');
    $('proofRows').querySelector('[data-route]').click();
    check($('proofSummary').textContent.includes('adaptive')&&$('proofSummary').textContent.includes('divide by'),'factor fallback');
    $('proofSummary').querySelector('button').click();
    check(mode(current)==='normalized'&&!current.rawGap,'normalized fallback');
    const study=i=>{$('galleryBtn').click();$('gadgetLinks').querySelector('[data-study="'+i+'"]').click()};
    const mark=$('home').querySelector('img');
    await mark.decode();
    check(mark.naturalWidth&&mark.src===document.querySelector('link[rel=icon]').href,'shared offline mark');
    check($('gadgetLinks').querySelectorAll('button .studyArt').length===42,'featured previews');
    history.replaceState(null,'','#map=covers');readUrl();
    check($('proofMap').open&&grid.querySelector('[aria-selected=true]').dataset.kind==='covers'&&
      $('proofRows').children.length>0,'cover map opens on a matching source');
    $('proofMap').close();
    history.replaceState(null,'','#map=raw');readUrl();
    check($('proofMap').open&&$('proofFilter').value==='raw'&&countSquares('implemented')===2307,'raw map link');
    $('proofMap').close();
    history.replaceState(null,'','#gallery');readUrl();
    check($('gallery').open,'gallery link');
    $('gallery').close();
    for(let i=0;i<$('gadgetLinks').children.length;i++){
      const sample=$('gadgetLinks').children[i].querySelector('.studySample').textContent;
      study(i);
      check(!$('gallery').open&&lesson&&$('gadget').querySelector('.gadgetFig'),'gallery entry '+i);
      check($('gadget').querySelector('.gadgetFig').textContent===sample,'preview matches diagram '+i);
    }
    const choosePart=(id,part)=>$(id).querySelector('g[data-visit="'+part+'"]').dispatchEvent(new MouseEvent('click',{bubbles:true}));
    study(37);
    check(lesson==='domains'&&$('gadget').textContent.includes('Remove edge'),'disjoint color row');
    choosePart('gadget',1);
    check($('gadget').textContent.includes('Keep edge'),'overlapping color row');
    study(38);
    check(lesson==='scaling'&&$('gadget').textContent.includes('17 → 8 payload bits'),'primitive integer payload');
    study(39);
    check(lesson==='records'&&$('gadget').textContent.includes('2 input rows become 1'),'NAE row orbit');
    choosePart('gadget',1);
    check(piece===1&&$('gadget').textContent.includes('2 input rows become 1 output row.'),'inspect the other NAE row');
    study(40);
    check($('gadget').textContent.includes('counts positions'),'one-in-three multiplicity');
    study(41);
    check(lesson==='overlap'&&$('gadget').textContent.includes('Disjoint'),'two disjoint triples');
    choosePart('gadget',1);
    check($('gadget').textContent.includes('shared position forces an edge'),'overlap forces an edge');
    check(db.proofs.computed===390,'complete computed terminal coverage');
    for(const [family,total] of Object.entries({capacity:2,conflicts:3,colors:3,costs:4,amounts:3,triples:2})){
      history.replaceState(null,'','#map='+family);readUrl();
      check($('proofMap').open&&squares.filter(c=>!c.classList.contains('dim')).length===total,'filter '+family);
      $('proofMap').close();
    }
    study(35);
    check(lesson==='requirements'&&$('gadget').textContent.includes('12 → 8 incidences'),'collapse exact duplicates');
    check($('proofSummary').querySelector('a[href*="SetBasis.lean#L"]')&&
      $('proofSummary').querySelector('a[href*="SetMaps.lean#L"]'),'set minimum proof links');
    check(piece===2&&$('gadget').textContent.includes('2 tests share this row'),'start on an actual merge');
    $('gadget').querySelector('[data-piece="-1"]').click();
    check($('gadget').textContent.includes('e₁ → e₁'),'retained exact group');
    $('gadget').querySelector('[data-piece="1"]').click();
    check($('gadget').textContent.includes('e₂ → e₁'),'duplicate exact group');
    choosePart('gadget',4);
    check(piece===4&&$('gadget').textContent.includes('e₄ → e₂')&&document.activeElement.dataset.visit==='4','trace a row directly');
    document.activeElement.dispatchEvent(new KeyboardEvent('keydown',{key:'End',bubbles:true}));
    check(piece===5&&$('gadget').querySelectorAll('g[data-visit][tabindex="0"]').length===1,'roving diagram focus');
    $('gadget').querySelector('[data-enlarge]').click();
    $('detailContent').querySelector('[data-magnify="1"]').click();
    choosePart('detailContent',1);
    check(piece===1&&$('detailTitle').textContent.includes('e₁')&&
      $('detailContent').querySelector('.bigArt svg').style.width==='150%','select row while zoomed');
    $('detail').close();
    study(36);
    check(lesson==='requirements'&&$('gadget').textContent.includes('N₀'),'closed neighborhood');
    history.replaceState(null,'','#map=sets');readUrl();
    check($('proofMap').open&&grid.querySelector('[aria-selected=true]').dataset.kind==='sets','set requirements filter');
    $('proofMap').close();
    study(34);
    check(lesson==='cover'&&$('gadget').textContent.includes('Keep 0 → 1'),'permutation cover view');
    check($('proofSummary').querySelector('a[href*="CoverTable.lean#L"]')&&
      $('proofSummary').querySelector('a[href*="CoverSupport.lean#L"]'),'matching and minimum proof links');
    $('gadget').querySelector('[data-piece="1"]').click();
    check($('gadget').textContent.includes('Keep 0 → 5'),'edge selector changes the matching');
    choosePart('gadget',0);
    check(piece===0&&$('gadget').textContent.includes('Keep 0 → 1'),'switch matching by selecting a cell');
    download=(s,name)=>{saved=[s,name]};
    $('gadget').querySelector('[data-figure]').click();
    check(!saved[0].includes('data-visit')&&!saved[0].includes('tabindex')&&saved[0].includes('role="img"'),'static diagram export');
    download=oldDownload;
    study(32);
    check(lesson==='clause-clique'&&$('gadget').querySelectorAll('g[data-node]').length===7,'seven-vertex clause clique');
    study(33);
    check(lesson==='triple'&&$('gadget').textContent.includes('Logical port graph'),'direct H06 triples');
    study(0);
    check($('gadget').querySelectorAll('g[data-node]').length===9&&$('gadget').textContent.includes('12 total solutions'),'clause triangle');
    check($('gadget').textContent.includes('2 local choices'),'two covers');
    $('gadget').querySelector('[data-enlarge]').click();
    const detail=s=>$('detailContent').querySelector(s);
    check($('detail').open&&detail('.bigArt svg'),'enlarged diagram');
    detail('[data-magnify="1"]').click();
    check(detail('.bigArt svg').style.width==='150%','magnified diagram');
    detail('[data-magnify="0"]').click();
    check(detail('.bigArt svg').style.width==='100%','fit diagram');
    detail('[data-pick="1"]').click();
    check(witness===0,'next witness wraps');
    detail('[data-pick="-1"]').click();
    check(witness===6,'previous witness wraps');
    detail('[data-next-extension]').click();
    $('detail').close();
    check(extension===1,'same input, second cover');
    $('gadget').querySelector('[data-compare]').click();
    check(lesson==='priority'&&witness===6&&$('gadget').textContent.includes('7 total solutions'),'same witness in exact graph');
    check($('gadget').querySelectorAll('[stroke-dasharray]').length===3,'three added edges');
    download=(s,name)=>{saved=[s,name]};
    $('gadget').querySelector('[data-figure]').click();
    check(saved[1].endsWith('.svg')&&new DOMParser().parseFromString(saved[0],'image/svg+xml').querySelectorAll('circle').length===9,'save gadget');
    pick('example','paired');$('gadget').querySelector('[data-lesson="clause"]').click();
    $('gadget').querySelector('[data-piece="1"]').click();
    readUrl();check(lesson==='clause'&&piece===1,'second clause deep link');
    study(2);
    const preset=[...$('example').options].find(o=>o.text==='Negation');
    pick('example',preset.value);
    check(lesson==='negation'&&$('gadget').querySelectorAll('circle').length===3,'gadget option');
    study(3);$('gadget').querySelector('[data-piece="1"]').click();
    check($('gadget').textContent.includes('Negative port'),'negative detour');
    study(6);check($('gadget').querySelector('tfoot .focusDigit').textContent==='4','slack target');
    study(10);check($('gadget').querySelectorAll('tbody tr').length===4&&$('gadget').textContent.includes('0 helper bits'),'assert gate truth table');
    study(11);check($('gadget').textContent.includes('1 helper bit'),'defined gate truth table');
    study(23);
    $('gadget').querySelector('[data-enlarge]').click();
    $('detail').dispatchEvent(new KeyboardEvent('keydown',{key:'ArrowRight'}));
    check(lesson==='positions'&&piece===1&&detail('.reading').textContent.includes('Position 1'),'next position');
    $('detail').close();
    $('galleryBtn').click();
    $('studySearch').value='matching flatten';$('studySearch').oninput();
    check($('gadgetLinks').children.length===1,'filter previews');
    $('gadgetLinks').firstElementChild.click();
    check(lesson==='matching'&&$('left').querySelector('[data-display=matching][aria-pressed=true]')&&
      $('right').querySelector('[data-display=incidence][aria-pressed=true]'),'matching to incidence');
    $('galleryBtn').click();pick('gadgetSource','3sat');
    [...$('gadgetLinks').children].find(b=>b.querySelector('strong').textContent==='Vertex Cover').click();
    check(current.source==='3sat'&&current.target==='vertex-cover'&&lesson==='priority','browse illustrated pairs');
    const models=new Set(),types=new Set();
    for(let i=0;i<db.nodes.length;i++){
      const n=getNode(i), w=n.witnesses[0], opts={params:n.params,trimmed:!!n.full};
      models.add(n.object.model);
      const html=facts(n.object,n.params)+renderModel(n.object,w,opts)+caption(n.object,w,opts);
      check(!/NaN|undefined|Infinity|large integer/.test(html),'bad rendering of '+i+' '+n.relation);
      const raw=await fullText(n);
      const list=textOptions(n,raw,w);
      const json=list.find(f=>f.name.startsWith('Instance JSON')).text;
      check(json===raw||JSON.stringify(JSON.parse(json))===raw,'lossless export '+i);
      for(const f of list)types.add(f.ext);
    }
    writeUrl=()=>{}; // Avoid the browser's history update rate limit.
    const studies=new Set(),illustrated=new Set();
    for(const route of db.routes){
      $('source').value=route.source;
      $('target').value=strip(route.target);
      selectPair(route);
      check(current.id===route.id,'route '+route.id);
      if(route.terminal)check($('proofSummary').querySelector('a').href.includes('Scopes.lean#L'),'terminal '+route.id);
      if(route.identity)check($('proofSummary').querySelector('a').href.includes('IdentityCost.lean#L'),'identity '+route.id);
      if(route.compared.length)check($('proofList').querySelector('a[href*=".lean#L"]'),'proof link '+route.id);
      check($('path').querySelectorAll('[data-step]').length===current.steps.length,'steps '+route.id);
      check(!/NaN|undefined|Infinity/.test($('law').textContent),'law '+route.id);
      check(new Set([...$('contract').options].map(o=>o.value)).size===$('contract').length,'duplicate choice');
      for(const t of Object.values(route.examples)){
        for(const item of partsFor(route,t)){
          illustrated.add(route.source+'/'+strip(route.target));
          const label=[route.steps[item.i],item.id,t.path[item.i],t.path[item.i+1]].join('/');
          if(studies.has(label))continue;
          studies.add(label);
          const src=getNode(t.path[item.i]),dst=getNode(t.path[item.i+1]),p=src.object.fields,q=dst.object.fields;
          if(item.id==='cover'){
            const graph=q.graph?.fields||q;
            check(item.n===graph.edges.length,'one certificate per edge '+label);
            for(let j=0;j<item.n;j++){
              const {a,b,next,n,path}=coverThrough(dst,j);
              const [u,v]=graph.edges[j];
              check(a===u&&b===v||!graph.directed&&a===v&&b===u,'selected edge orientation '+label);
              check(next[a]===b&&next.length===n+Number(path)&&new Set(next).size===next.length,'perfect matching '+label);
              next.forEach((head,tail)=>{
                if(head===n||tail===n){
                  check(path&&head!==tail,'only a path can use a dummy '+label);
                  if(dst.object.model==='STPath')check(tail===n?head===q.start:tail===q.end,'endpoint pins '+label);
                }else check(graph.edges.some(([i,k])=>i===tail&&k===head||!graph.directed&&i===head&&k===tail),
                  'arc is present in output '+label);
              });
            }
          }
          if(item.id==='clause-clique'){
            const blocks=clauseCliques(p,q);
            check(blocks.length===item.n&&q.threshold===p.nvars+blocks.length,'clause partition '+label);
            for(const {clause,group,rows} of blocks){
              check(group.length===2**clause.length-1,'complete local truth table '+label);
              for(const [mask,id] of rows.entries()){
                const sat=clause.some((lit,k)=>Boolean(mask&(1<<(clause.length-1-k)))===(lit>0));
                check((id!==null)===sat,'clique missing row '+label);
              }
              src.witnesses.forEach((xs,h)=>{
                const mask=clause.reduce((m,lit)=>m*2+Number(xs[Math.abs(lit)-1]),0);
                const ys=dst.witnesses[h];
                check(ys[rows[mask]]&&group.filter(v=>ys[v]).length===1,'unique clique choice '+label);
              });
            }
          }
          if(item.id==='requirements'){
            const data=setComparison(route.steps[item.i],src.object,dst.object);
            check(data.rows.length===item.n,'set row count '+label);
            for(const [j,row] of data.rows.entries()){
              const k=data.links[j],retained=data.kept[k];
              if(k===-1){
                check(data.pack&&row.length<2,'vacuous packing row '+label);
              }else{
                for(let mask=0;mask<2**data.n;mask++){
                  const works=xs=>{
                    const hits=xs.filter(x=>mask>>x&1).length;
                    return data.pack?hits<=1:data.one?hits===1:hits>0;
                  };
                  check(!works(retained)||works(row),'one-row justification '+label);
                }
              }
            }
          }
          if(item.id==='triple'){
            const edges=new Set(q.edges.map(([a,b])=>linkKey(a,b)));
            for(let u=0;u<item.n;u++){
              const a=3*u;
              check(edges.has(linkKey(a,a+1))&&edges.has(linkKey(a+1,a+2)),'two forced edges '+label);
            }
            check(q.edges.every(([u,v])=>v===u+1&&u%3!==2||u%3+v%3===2&&u%3!==1),'port orientations '+label);
            if(route.steps[item.i]==='H02')check(p.edges.every(([a,b])=>edges.has(linkKey(3*a+2,3*b))),'split arcs '+label);
            for(const ys of dst.witnesses){
              for(const u of new Set([0,item.n-1])){
                const [a,b]=tripleEnds(q,u,ys);
                check(a%3===2&&b%3===0&&edges.has(linkKey(a,3*u))&&edges.has(linkKey(b,3*u+2)),'actual tour ports '+label);
              }
            }
          }
          if(item.id==='positions'){
            const cycle=src.object.model==='Graph',n=cycle?p.nvertices:p.graph.fields.nvertices;
            src.witnesses.forEach((xs,h)=>{
              for(let k=0;k<n;k++)for(let v=0;v<n;v++){
                check(dst.witnesses[h][cycle?v*n+k:k*n+v]===(xs[k]===v),'position bit '+label);
              }
            });
          }
          if(item.id==='travel'&&src.object.model==='TSP'){
            src.witnesses.forEach((xs,h)=>{
              const n=p.weights.length;
              let k=0;
              for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){
                const delta=Math.abs(xs.indexOf(u)-xs.indexOf(v));
                check(dst.witnesses[h][k++]===(delta===1||delta===n-1),'tour bit '+label);
              }
            });
          }
          if(item.id==='cnf-or'){
            for(const {a,b,z,indices} of findOrBlocks(q))for(let mask=0;mask<8;mask++){
              const value=x=>!!(mask&(1<<[a,b,z].map(Math.abs).indexOf(Math.abs(x))))===(x>0);
              const sat=indices.every(i=>q.clauses[i].some(value));
              check(sat===(value(z)===(value(a)||value(b))),'OR truth table '+label);
            }
          }
          if(item.id==='deletion'){
            const node=src.object.model==='GraphDeletion'?src:dst,f=node.object.fields;
            for(const path of shortCycles(f))for(const xs of node.witnesses){
              const broken=path.some((v,i)=>f.kind==='directed-feedback-arc-set'?
                xs[f.graph.fields.edges.findIndex(([a,b])=>a===v&&b===path[(i+1)%path.length])]:xs[v]);
              check(broken,'cycle hit '+label);
            }
          }
          trace=t;witness=extension=permutation=0;
          for(piece of new Set([0,item.n-1])){
            const text=detailFor(item).join('');
            check(!/NaN|undefined|Infinity/.test(text),'diagram '+label);
          }
        }
      }
    }
    const indexed=new Set();
    for(const [src,group] of studyIndex()){
      for(const [dst,{study:[route,id]}] of group){
        const preset=preferred(db.routes.find(r=>r.id===route),id);
        check(preset?.part.id===id&&illustrated.has(src+'/'+dst),'valid gallery preset '+route);
        check(!/NaN|undefined|Infinity/.test(thumbnail(preset)),'preview '+route);
        indexed.add(src+'/'+dst);
      }
    }
    check(indexed.size===illustrated.size,'all illustrated pairs indexed');
    return {routes:db.routes.length,nodes:db.nodes.length,models:models.size,formats:[...types],studies:studies.size,illustrated:illustrated.size};
  } finally {
    download=oldDownload;writeUrl=updateURL;
    for(const id of ['export','detail','gallery','proofMap'])if($(id).open)$(id).close();
    history.replaceState(null,'',original);readUrl();
  }
})()
