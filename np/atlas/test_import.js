// Optional online check. This loads Pyodide and exercises the real worker.
(async()=>{
  const pick=(key,value)=>{const s=$(key);s.value=value;s.onchange()};
  const check=(ok,message)=>{if(!ok)throw Error(message)};
  const run=async(text,k='',invalid=false)=>{
    if(!$('importDialog').open)$('importBtn').click();
    $('inputText').value=text;$('graphK').value=k;$('convertBtn').click();
    while(busy)await new Promise(ok=>setTimeout(ok,10));
    const msg=$('importStatus').textContent;
    if(invalid){check($('importDialog').open&&msg.length,'missing error message');return}
    check(!$('importDialog').open&&$('example').value==='imported',msg||'import failed for '+current.id+' (dialog '+$('importDialog').open+', input '+$('example').value+')');
    check($('link').disabled,'custom link should be disabled');
    return getNode(trace.path.at(-1));
  };
  try{
    $('home').click();pick('source','sat');pick('target','3sat');
    const exact=await run('p cnf 4 1\n1 2 -3 4 0');
    check(exact.count==='15'&&exact.object.fields.clauses.length===4,'linear split');
    await run('p cnf 2 1\n1 -2', '',true);
    check(getNode(trace.path.at(-1))===exact,'invalid input replaced the last conversion');
    const big=await run('p cnf 128 1\n1 -128 0');
    check(big.count===null&&!$('pager').textContent.includes('No source'),'unknown count');
    pick('contract','decision_only');
    const decision=await run('p cnf 4 1\n1 2 -3 4 0');
    check(decision.count==='24'&&decision.extensions.some(g=>g.length===2),'decision extensions');
    pick('target','3-coloring');pick('contract','constant_factor');
    const colored=await run('p cnf 2 1\n1 -2 0');
    check(colored.count==='18'&&scale(trace)===6n,'scaled coloring');
    const g=colored.instance;
    pick('source','3-coloring');pick('target','sat');
    const cnf=await run(g);
    check(cnf.object.model==='CNF','coloring back to SAT');
    pick('source','vertex-cover');pick('target','independent-set');
    const graph=await run('p edge 3 2\ne 1 2\ne 2 3','1');
    check(graph.params.n_v===3&&graph.count==='1','graph input');
    pick('source','sat');pick('target','undirected-hamiltonian-cycle');
    pick('variant','CREF-sat-dhc-uhc');
    await run('p cnf 2 1\n1 -2 0');
    check(trace.path.length===3&&getNode(trace.path.at(-1)).params.n_v===225,'composed graph');
    check(!!$('right').querySelector('.tour'),'imported split traversal');
    pick('target','directed-hamiltonian-cycle');
    const small=await run('p cnf 2 1\n1 -2 0');
    check(small.params.n_v===4&&small.params.m_a===9&&small.count==='3','three local solutions');
    check(!$('proofSummary').querySelector('a'),'built-in check does not apply to imports');
    pick('target','directed-hamiltonian-path');
    const general=await run('p cnf 4 1\n1 -2 3 4 0');
    check(general.params.n_v===110&&general.params.m_a===225&&general.count==='15','general path fallback');
    const single=await run('p cnf 1 1\n1 0');
    check(single.params.n_v===1&&single.params.m_a===0&&single.count==='1','singleton path');
    pick('source','circuit-sat');pick('target','3sat');
    const smallCircuit=await run('{"model":"CircuitSAT","fields":{"ninputs":2,"gates":[["or",[0,1]]],"output":2}}');
    check(smallCircuit.params.m===1&&smallCircuit.count==='3','imported asserted OR');
    pick('source','3sat');pick('target','max-cut');
    const cut=await run('p cnf 2 1\n1 -2 0');
    check(cut.params.n_v===28&&cut.params.m_e===43&&cut.count==='3','imported private squares');
    pick('target','vertex-cover');pick('variant','AT-choice-exact-3sat-vertex-cover');
    const cover=await run('p cnf 3 1\n1 -2 3 0');
    check(cover.count==='7'&&cover.params.m_e===12,'exact clause gadget');
    pick('contract','decision_only');pick('variant','AT-choice-decision-3sat-vertex-cover');
    const loose=await run('p cnf 3 1\n1 -2 3 0');
    check(loose.count==='12'&&loose.extensions.some(g=>g.length===3),'decision clause gadget');
    let tested=0;
    for(const route of db.routes){
      if(route.steps.length!==1)continue;
      $('source').value=route.source;
      $('target').value=strip(route.target);
      selectPair(route);
      const t=route.examples.fixture||route.examples.positive;
      const source=getNode(t.path[0]),expected=getNode(t.path[1]);
      const result=await run(source.instance);
      check(result.instance===expected.instance,'Python target mismatch '+route.id);
      check(JSON.stringify(t.factors)===JSON.stringify(trace.factors),'factor mismatch '+route.id);
      tested++;
    }
    return 'Live Pyodide conversions matched '+tested+' direct constructions';
  }finally{
    if($('importDialog').open)$('importDialog').close();
    stopEngine();$('home').click();
  }
})()
