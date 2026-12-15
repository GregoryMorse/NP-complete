// Index the steps that can actually be illustrated, including reused steps
// in composed routes. Prefer a short route and a nontrivial local example.
let indexedStudies;
function studyIndex(){
  if(indexedStudies)return indexedStudies;
  const index=new Map(), rank=['priority','or','port','slack','split','truth','triple-or','requirements','records','domains','scaling','overlap','matching','allowed',
    'diamond','clause-clique','tuple','expand','dual','positions','root','travel','seam','pin','product','deletion','incidence','inequality','cnf-or'];
  for(const route of db.routes){
    const target=strip(route.target);
    const group=index.get(route.source)||new Map();
    const old=group.get(target);
    if(old&&old.depth<route.steps.length)continue;
    for(const t of Object.values(route.examples)){
      for(const part of partsFor(route,t)){
        const score=32*route.steps.length+(rank.includes(part.id)?rank.indexOf(part.id):part.id==='implication'?30:20);
        if((group.get(target)?.score??Infinity)<=score)continue;
        group.set(target,{score,depth:route.steps.length,study:[route.id,part.id,title(target),part.name+' · '+modeNames[mode(route)]]});
        index.set(route.source,group);
      }
    }
  }
  indexedStudies=index;
  return index;
}

// Render the very same trace and witness the card will open, without
// changing the current construction, history or imported instance.
function thumbnail(preset){
  const {route,key,part}=preset,t=route.examples[key];
  const state=presetState(preset),w=Number(state.get('w'))||0;
  const [fig]=detailFor(part,t,route,Number(state.get('part'))||0,i=>{
    const node=getNode(t.path[i]);
    return node.extensions?.[w]?.[0]??node.witnesses[w];
  },w);
  return `<span class="studyArt" aria-hidden="true" inert><span class="studySample worksheet">${fig}</span></span>`;
}

let detailScale=1;
function magnifyStudy(){
  const art=$('detailContent').querySelector('.bigArt svg');
  if(!art)return;
  art.style.width=detailScale*100+'%';
  art.style.maxHeight=detailScale===1?'':'none';
  for(const button of $('detailContent').querySelectorAll('[data-magnify]')){
    button.disabled=button.dataset.magnify==='1'?detailScale===3:detailScale===1;
  }
}
function enlargeStudy(){
  if(!$('detail').open)detailScale=1;
  const item=partsFor(current,trace).find(a=>a.id===lesson);
  if(!item){$('detail').close();return}
  const [fig,heading,why,key]=detailFor(item);
  const pager=(count,index,attr,label)=>count<2?'':`<div class="gadgetPager">
    ${mini('prev','Previous '+label,`data-${attr}="-1"`)}
    <span>${label} ${index+1} / ${count}</span>
    ${mini('next','Next '+label,`data-${attr}="1"`)}</div>`;
  const path=trace.path, size=getNode(path[0]).witnesses.length;
  const ext=getNode(path.at(-1)).extensions?.[witness]?.length??0;
  const pair=title(getNode(path[item.i]).relation)+' → '+title(getNode(path[item.i+1]).relation);
  $('detailContent').innerHTML=`<div class="detailPair">${esc(pair)}</div>
    <h2 id="detailTitle">${esc(heading)}</h2>
    <div class="bigArt worksheet">${fig}</div>
    <div class="studyControls">${pager(item.n,piece,'piece','Part')}${pager(size,witness,'pick','Witness')}
      ${ext>1?`<button data-next-extension>Extension ${extension+1} / ${ext} ${icon('next')}</button>`:''}
      ${fig.startsWith('<svg')?`<div class="gadgetPager">
        ${mini('minus','Zoom out','data-magnify="-1"')}
        ${mini('plus','Zoom in','data-magnify="1"')}
        ${mini('fit','Fit diagram','data-magnify="0"')}
      </div><button data-figure>${icon('download')} Save SVG</button>`:''}</div>
    <p>${esc(why)}</p><p class="reading">${esc(key)}</p>`;
  linkStudyParts($('detailContent'));
  magnifyStudy();
  if(!$('detail').open)$('detail').showModal();
}
function attachDetail(){
  $('detailContent').onclick=e=>{
    const button=e.target.closest('button');
    if(!button)return;
    if(button.dataset.magnify!=null){
      const step=Number(button.dataset.magnify);
      detailScale=step?Math.min(3,Math.max(1,detailScale+step/2)):1;
      magnifyStudy();
      return;
    }
    const attr=button.getAttributeNames().find(k=>k.startsWith('data-'));
    const selector=`[${attr}="${button.getAttribute(attr)}"]`;
    $(attr==='data-pick'?'pager':'gadget').querySelector(selector)?.click();
    if(attr==='data-figure')return;
    enlargeStudy();
    $('detailContent').querySelector(selector)?.focus({preventScroll:true});
  };
  $('detail').onkeydown=e=>{
    if(!['ArrowLeft','ArrowRight'].includes(e.key))return;
    const controls=$('detailContent'), dir=e.key==='ArrowRight'?'1':'-1';
    const button=controls.querySelector(`[data-piece="${dir}"]`)||controls.querySelector(`[data-pick="${dir}"]`);
    if(button){e.preventDefault();button.click()}
  };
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
    ['B07-3sat','truth','Circuit SAT → 3SAT','Give the output its own Boolean variable'],
    ['B02-3sat','triple-or','1-in-3SAT','Build an OR from three exactly-one tests'],
    ['B03-3sat-nae-3sat','triple-or','NAE-3SAT','Read an OR relative to a reference bit'],
    ['B01-1-in-3sat-3sat','expand','3SAT','Forbid any two true positions'],
    ['S01','tuple','Independent Set','Trace conflicts for a satisfying tuple'],
    ['K25-dom-3sat','diamond','Dominating Set','Force a choice with two private neighbors'],
    ['V01-independent-set-vertex-cover','dual','Vertex Cover','Complement the chosen vertices'],
    ['K25-ilp-subset-sum','inequality','Binary ILP','Enforce equality with two inequalities'],
    ['GM04-list-3-coloring','allowed','Binary CSP','Connect compatible colors'],
    ['X01','incidence','Exact Cover','Cover each element exactly once'],
    ['SM05','matching','Exact Cover by 3-Sets','Flatten a three-part matching'],
    ['R02P','cnf-or','3SAT','Find the OR inside three clauses'],
    ['H01-uhc-3sat','positions','3SAT','Place each vertex in its tour position'],
    ['K25-dhc-dhp','root','Directed Hamiltonian Path','Open a cycle at the root'],
    ['T01-3sat','travel','3SAT','Price one edge of a tour'],
    ['L02-3sat','implication','3SAT','Follow both implications of a binary clause'],
    ['K25-dhc-uhp','seam','Undirected Hamiltonian Path','Cut the root triple and force the ends'],
    ['GM01-3sat','pin','Precoloring','Fix the reference colors by name'],
    ['GM02','pin','List Coloring','Turn a fixed color into a singleton list'],
    ['C05','product','Binary ILP','Replace a binary product with three inequalities'],
    ['GD02-feedback-vertex-set','deletion','Feedback Vertex Set','Break a cycle with a vertex deletion'],
    ['S01','clause-clique','Independent Set','See why seven satisfying rows form a clique'],
    ['H06-3sat','triple','Undirected Hamiltonian Cycle','Follow a tour through a logical port'],
    ['AT-min-H02','cover','Cycle cover','Find a permutation through each retained edge'],
    ['AT-min-SM03','requirements','Exact Cover','Merge equal tests without merging any choices'],
    ['AT-min-K25-dom-cover','requirements','Set Cover','Trace a closed neighborhood to a coverage test'],
    ['AT-min-GM02','domains','List Coloring','Eliminate an edge between disjoint colors'],
    ['AT-min-K25-partition-sum','scaling','Subset Sum','Reduce a bound and all its coefficients together'],
    ['AT-min-B05-positive-nae-3sat','records','NAE-3SAT','Sort the slots and reverse their signs'],
    ['AT-min-B05-positive-1-in-3sat','records','1-in-3SAT','Keep a repeated literal but merge equal tests'],
    ['C10-perfect-3-dimensional-matching-independent-set','overlap','Independent Set','Find the shared position that forces a conflict']
  ];
  const index=studyIndex();
  const sources=[...index].map(([key,group])=>[key,title(key)+' ('+group.size+')']).sort((a,b)=>a[1].localeCompare(b[1],'en'));
  const total=[...index.values()].reduce((s,group)=>s+group.size,0);
  optionList('gadgetSource',[['','Featured examples'],...sources],'');
  let visible;
  // Cache only small preview strings. No hidden copy of a zoomable panel.
  const cards=new Map(), byRoute=new Map(db.routes.map(r=>[r.id,r]));
  const display=()=>{
    const group=index.get($('gadgetSource').value);
    const query=$('studySearch').value.toLowerCase().trim().split(/\s+/);
    const options=group?[...group.values()].map(item=>item.study).sort((a,b)=>a[2].localeCompare(b[2],'en')):studies;
    visible=options.filter(([key,id,name,caption])=>{
      const r=byRoute.get(key);
      const text=[title(r.source),title(r.target),name,id,caption].join(' ').toLowerCase();
      return query.every(word=>text.includes(word));
    });
    $('gadgetCount').textContent=group||query[0]?`${visible.length} / ${options.length} shown`:total.toLocaleString('en-US')+' illustrated pairs';
    $('gadgetLinks').innerHTML=visible.map(([key,id,label,caption],i)=>{
      const r=byRoute.get(key);
      if(!cards.has(key+'#'+id)){
        const preset=preferred(r,id);
        cards.set(key+'#'+id,thumbnail(preset));
      }
      const pair=group?label:title(r.source)+' → '+title(strip(r.target));
      return `<button data-study="${i}">${cards.get(key+'#'+id)}<strong>${esc(pair)}</strong>
        <span class="studyCaption">${esc(caption)}</span>${icon('next')}</button>`;
    }).join('')||'<p class="note">No matches in this selection. Try another source or a shorter search.</p>';
    $('gadgetLinks').scrollTop=0;
  };
  $('studySearch').oninput=display;
  attachDetail();
  $('gadgetSource').onchange=()=>{$('studySearch').value='';display()};
  $('galleryBtn').onclick=()=>{
    $('gadgetSource').value='';$('studySearch').value='';display();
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
    if(d.enlarge!=null)return enlargeStudy();
    if(d.nextExtension!=null){
      $('extension').click();
      $('gadget').querySelector('[data-next-extension]')?.focus({preventScroll:true});
    }else if(d.figure!=null){
      const svg=$('gadget').querySelector('.gadgetFig svg[viewBox]').cloneNode(true);
      if(svg.querySelector('[data-visit]')){
        svg.setAttribute('role','img');
        for(const row of svg.querySelectorAll('[data-visit]')){
          for(const attribute of ['data-visit','role','aria-label','aria-pressed','tabindex'])row.removeAttribute(attribute);
        }
      }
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
