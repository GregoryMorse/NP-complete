// Load the Python runtime only on explicit conversion. The archive is shipped
// inside the atlas. User input crosses the worker boundary as data, never code.
function pythonWorker(){
  let python;
  self.onmessage=async({data})=>{
    try{
      if(!python){
        const indexURL='https://cdn.jsdelivr.net/pyodide/v314.0.8/full/';
        const {loadPyodide}=await import(indexURL+'pyodide.mjs');
        python=await loadPyodide({indexURL});
        const bytes=Uint8Array.from(atob(data.archive),c=>c.charCodeAt(0));
        await python.unpackArchive(bytes,'zip');
        python.runPython('import json\nfrom np.atlas.convert import convert');
        self.postMessage({ready:true});
      }
      python.globals.set('request_json',JSON.stringify(data.request));
      let result;
      try{result=python.runPython('convert(json.loads(request_json))')}
      finally{python.globals.delete('request_json')}
      self.postMessage({result});
    }catch(error){
      self.postMessage({error:String(error.message||error).trim().split('\n').at(-1)});
    }
  };
}

let engine=null, busy=false, ready=false, timeoutID, imported=null;
const graphSources=['3-coloring','undirected-hamiltonian-cycle','undirected-hamiltonian-path'];
const graphWithK=['graph-coloring','vertex-cover','independent-set','clique'];
function statusImport(text,loading=false){
  $('importStatus').textContent=text;
  for(const id of ['convertBtn','upload','useExample','inputText','graphK'])$(id).disabled=loading;
  busy=loading;
}
function stopEngine(){
  clearTimeout(timeoutID);
  engine?.terminate();
  engine=null;ready=false;
}
function openImport(){
  const s=current.source, withK=graphWithK.includes(s);
  $('kLabel').hidden=!withK;
  $('upload').value='';
  $('importRoute').textContent=title(s)+' → '+title(current.target)+' · '+current.id;
  const format=satSource(current)?'DIMACS CNF, ':
    withK?'DIMACS edge with k, ':graphSources.includes(s)?'DIMACS edge, ':'';
  $('importHint').textContent=format+'Instance JSON or the final instance of a Trace JSON file. Up to 256 KiB.';
  statusImport('');
  $('importDialog').showModal();
}
function loadConversion(route,output){
  if(current!==route)throw Error('The active route changed. Import again.');
  if(imported){
    delete imported.route.examples.imported;
    for(let i=imported.start;i<db.nodes.length;i++)cache.delete(i);
    db.nodes.length=imported.start;
  }
  imported={route,start:db.nodes.length};
  const path=output.stages.map(n=>db.nodes.push(n)-1);
  route.examples.imported={path,factors:output.factors,ports:output.ports};
  selectRoute(new URLSearchParams({example:'imported'}));
}
function startConversion(){
  const route=current, text=$('inputText').value;
  if(!text.trim())return statusImport('Paste an instance or select a file.');
  if(new Blob([text]).size>262144)return statusImport('Input exceeds 256 KiB.');
  const request={source:route.source,target:route.target,steps:route.steps,text,k:$('graphK').value};
  statusImport(ready?'Converting…':'Loading Python for local conversion…',true);
  function failed(reason){
    clearTimeout(timeoutID);
    if(!ready)stopEngine();
    statusImport(reason);
  }
  function timer(){
    clearTimeout(timeoutID);
    timeoutID=setTimeout(()=>{
      const why=ready?'Conversion exceeded 30 seconds. Try a smaller instance.':'Could not load Python. Check your internet connection.';
      stopEngine();failed(why);
    },ready?30000:90000);
  }
  try{
    if(!engine){
      // A data URL keeps the module worker usable from a local file as well
      // as from a hosted page. All imports use absolute versioned URLs.
      const url='data:text/javascript;charset=utf-8,'+encodeURIComponent('('+pythonWorker.toString()+')()');
      engine=new Worker(url,{type:'module'});
    }
    engine.onerror=e=>{stopEngine();failed(e.message||'The Python worker failed. Check your connection.')};
    engine.onmessage=({data})=>{
      if(data.ready){ready=true;timer();statusImport('Converting…',true);return}
      if(data.error){failed(data.error);return}
      clearTimeout(timeoutID);
      try{
        loadConversion(route,JSON.parse(data.result));
        statusImport('');$('importDialog').close();
        toast('Converted · use Export on the target to save it');
      }catch(error){failed(error.message)}
    };
    timer();engine.postMessage({request,archive:ready?null:db.converter});
  }catch(error){failed(error.message)}
}
function initImport(){
  $('importBtn').onclick=openImport;
  $('convertBtn').onclick=startConversion;
  $('dismissImport').onclick=()=>$('importDialog').close();
  $('importDialog').onclose=()=>{
    if($('importDialog').open)return; // A previous close event can arrive after reopening.
    if(busy)stopEngine();
    statusImport('');
  };
  $('upload').onchange=async()=>{
    const file=$('upload').files[0];
    if(!file)return;
    $('inputText').value='';
    if(file.size>262144)return statusImport('Input exceeds 256 KiB.');
    try{
      $('inputText').value=await file.text();
      statusImport(file.name);
    }catch{statusImport('Could not read the file.')}
  };
  $('useExample').onclick=()=>{
    const n=getNode(trace.path[0]);
    $('inputText').value=textOptions(n,n.instance)[0].text;
    statusImport('');
  };
}
