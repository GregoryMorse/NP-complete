// Run from the developer console of a freshly opened, generated atlas.
// No requests, file downloads or clipboard writes. Restore the initial selection.
(async () => {
  const check=(ok,message)=>{if(!ok)throw Error(message)};
  const original=location.href, oldDownload=download, updateURL=writeUrl;
  const pick=(key,value)=>{const s=$(key);s.value=value;s.onchange()};
  try {
    pick('source','sat');pick('target','undirected-hamiltonian-cycle');
    check(current.id==='H06-sat'&&$('right').querySelector('.tour'),'H06 tour overview');
    check($('example').selectedOptions[0].value==='binary','H06 default');
    pick('example','equivalent');
    document.querySelector('[data-pick="1"]').click();
    $('viewMode').click();
    const beforeSwitch=location.hash;
    check($('right').querySelectorAll('g[data-node]').length===getNode(trace.path.at(-1)).params.n_v,'full H06 graph');
    pick('variant','CREF-sat-dhc-uhc');
    check($('example').value==='equivalent'&&witness===1,'carry input across constructions');
    pick('example','fixture');
    pick('variant','H06-sat');
    check(location.hash===beforeSwitch&&graphView&&witness===1,'restore direct input, witness and view');
    pick('contract','decision_only');pick('example','eight');pick('contract','bijective');
    check(location.hash===beforeSwitch,'restore construction after unavailable input');
    $('proofMapBtn').click();
    check($('proofRows').children.length===50,'all raw target relations');
    pick('proofFilter','open');
    check($('proofRows').querySelector('[data-route="R02P"]'),'local result has no route scope');
    $('proofRows').querySelector('[data-route="R02P"]').click();
    check($('proofSummary').querySelector('a').href.includes('OR4Occurrence.lean#L'),'exact scope anchor');
    pick('contract','decision_only');
    check($('proofSummary').querySelector('a').href.includes('OR4CoreBounds.lean#L'),'decision scope anchor');
    pick('example','binary');
    check(!$('proofSummary').querySelector('a'),'bound applies only to wide clause');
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
    pick('source','weighted-partial-maxsat');pick('target','weighted-partial-maxsat');pick('example','fixture');
    const wcnf=getNode(trace.path[0]);
    const rows=textOptions(wcnf,wcnf.instance).find(f=>f.ext==='wcnf').text.trim().split('\n');
    check(rows[1]==='p wcnf 2 3 7'&&rows[3]==='7 -1 2 0','WCNF hard row');
    pick('source','tsp');pick('target','tsp');pick('example','fixture');
    check($('left').querySelectorAll('g[data-node]').length===3,'TSP triangle');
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
    for(const route of db.routes){
      $('source').value=route.source;
      $('target').value=strip(route.target);
      selectPair(route);
      check(current.id===route.id,'route '+route.id);
      if(route.compared.length)check($('proofList').querySelector('a[href*=".lean#L"]'),'proof link '+route.id);
      check($('path').querySelectorAll('[data-step]').length===current.steps.length,'steps '+route.id);
      check(!/NaN|undefined|Infinity/.test($('law').textContent),'law '+route.id);
      check(new Set([...$('contract').options].map(o=>o.value)).size===$('contract').length,'duplicate choice');
    }
    return {routes:db.routes.length,nodes:db.nodes.length,models:models.size,formats:[...types]};
  } finally {
    download=oldDownload;writeUrl=updateURL;
    if($('export').open)$('export').close();
    history.replaceState(null,'',original);readUrl();
  }
})()
