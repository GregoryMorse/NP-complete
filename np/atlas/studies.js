// Illustrations computed from the actual exported stages. An unsupported
// shape falls back to the standard instance views.
const rounded=(x,y,w,h,fill,stroke='none',radius=9)=>`<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${radius}" fill="${fill}" stroke="${stroke}" stroke-width="1.5"/>`;
const tint='#edebff', mint='#dcf5ed', pale='#f0f3f9';
const atBit=(w,a)=>w?Number(w[Math.abs(a)-1]===(a>0)):null;
const bitInk=b=>b==null?ink:b?teal:orange;
const sigName=(w,a)=>litName(a)+(w?' = '+atBit(w,a):'');
const rowText=row=>row.map(litName).join(' ∨ ');
function labelledBox(x,y,width,height,label,bg=tint,fg=violet,size=15){
  return rounded(x-width/2,y-height/2,width,height,bg)+labelAt(x,y,label,fg,size);
}

// The three-term clauses and both reverse implications are a certificate
// for a two-input OR, independent of how the CNF was generated.
const cnfBlocks=new WeakMap();
function findOrBlocks(p){
  if(cnfBlocks.has(p))return cnfBlocks.get(p);
  const pairs=new Map(),blocks=[];
  const pair=(a,b)=>a<b?a+','+b:b+','+a;
  p.clauses.forEach((c,i)=>{if(c.length===2)pairs.set(pair(...c),i)});
  for(const [i,c] of p.clauses.entries()){
    if(c.length!==3||new Set(c.map(Math.abs)).size!==3)continue;
    for(let j=2;j>=0;j--){
      const z=-c[j],a=c[(j+1)%3],b=c[(j+2)%3];
      const u=pairs.get(pair(-a,z)),v=pairs.get(pair(-b,z));
      if(u!=null&&v!=null){blocks.push({a,b,z,indices:[i,u,v]});break}
    }
  }
  cnfBlocks.set(p,blocks);
  return blocks;
}

function orDiagram(a,b,z,w,lines){
  const stroke=(v)=>bitInk(atBit(w,v));
  const port=(v,x,y)=>labelledBox(x,y,108,36,sigName(w,v),atBit(w,v)===1?mint:pale,stroke(v));
  let body=port(a,73,36)+port(b,73,104)+port(z,463,70);
  body+=`<g fill="none" stroke-width="3">
    <path d="M127 36 H170 V54 H221" stroke="${stroke(a)}"/>
    <path d="M127 104 H170 V86 H221" stroke="${stroke(b)}"/>
    <path d="M329 70 H409" stroke="${stroke(z)}"/>
    <path d="M206 25 Q262 25 278 30 Q310 38 329 70 Q310 102 278 110 Q262 115 206 115 Q240 70 206 25 Z" stroke="${violet}" fill="${tint}"/>
    </g>`+labelAt(268,70,'OR',violet,19);
  lines.forEach(([tag,text],i)=>{
    const y=145+36*i;
    body+=rounded(38,y-15,464,30,i===0?tint:pale)+labelAt(108,y,tag,i===0?violet:ink,13)+labelAt(326,y,text,ink,16);
  });
  return plate('Two-input OR and its three constraints',body);
}
function cnfBlock(q,block,w){
  const {a,b,z,indices}=block;
  const lines=indices.map(i=>['C'+subNum(i+1),rowText(q.clauses[i])]);
  return [orDiagram(a,b,z,w,lines),'A gate inside the generated CNF',
    `The first clause says that ${litName(z)} requires at least one input. Each of the next two clauses forces the output when its input is true. These three clauses alone fix the output.`,
    `${litName(z)} = ${litName(a)} ∨ ${litName(b)}. This local identity follows from the displayed clauses. Other clauses may restrict the inputs.`];
}

// Read contiguous blocks of the two triple compilers, including signed
// literal ports. Verify their shape before assigning a role to each row.
function tripleBlocks(p,q,nae){
  if(p.clauses.some(c=>!c.length))return [];
  const shift=v=>nae?v+Math.sign(v):v;
  const result=[];
  let i=nae?0:1, next=p.nvars+(nae?2:3);
  for(const c of p.clauses){
    let a=shift(c[0]);
    for(const v of c.slice(1)){
      const b=shift(v),z=next;
      const expected=nae?[[a,b,-z],[-a,z,1],[-b,z,1]]:[[a,-z,z+1],[b,-z,z+2],[z+1,z+2,z+3]];
      if(JSON.stringify(expected)!==JSON.stringify(q.clauses.slice(i,i+3)))return [];
      result.push({a,b,z,i});
      i+=3;next+=nae?1:4;a=z;
    }
    i++;
  }
  return result;
}
function tripleOr(q,block,nae,w){
  const {a,b,z,i}=block;
  const lines=q.clauses.slice(i,i+3).map((c,k)=>[(nae?'NAE':'One')+subNum(i+k+1),c.map(litName).join(' , ')]);
  const normalized=q.kind.startsWith('normalized-');
  return [orDiagram(a,b,z,w,lines),nae?'OR relative to a reference bit':'OR with exactly one true position',
    nae?'With x₁ fixed to zero, the first triple rules out a wrong output on equal inputs. The other two force the output high when either input is high.':
      `The first two triples force ${litName(z)} high if an input is high. If both inputs are zero, a high output would put two true bits into the last triple.`,
    nae?(normalized?'Pinning x₁ to zero keeps one solution per assignment.':'The displayed representative has x₁ = 0. Complement all bits, including x₁, for the other solution.'):
      `All three helper bits are forced once the inputs are known.${w?' Here they are '+w.slice(z,z+3).map(Number).join('')+'.':''}`];
}
function expandTriple(p,q,j,x){
  const c=p.clauses[j],nae=p.kind.includes('nae'),n=nae?2:4;
  const rows=q.clauses.slice(j*n,j*n+n);
  let body=c.map((a,i)=>labelledBox(110+160*i,31,124,39,sigName(x,a),atBit(x,a)===1?mint:pale,bitInk(atBit(x,a)))).join('');
  const start=nae?111:84;
  rows.forEach((row,i)=>{
    const y=start+i*(nae?70:42);
    body+=labelAt(82,y,'C'+subNum(j*n+i+1),violet)+labelledBox(303,y,340,35,rowText(row),i?tint:mint,i?violet:teal,17);
  });
  return [plate('Clauses for a single triple',body),nae?'Exclude both uniform patterns':'Require one and forbid pairs',
    nae?'At least one literal must be true. The second clause also requires at least one false literal. The same three variables satisfy both constraints.':
      'The first clause requires a true position. Each binary clause excludes one pair of true positions. Together they enforce exactly one.',
    `Triple ${j+1} contributes ${n} clauses without helpers.`+(p.kind.startsWith('normalized-')?' The separate unit ¬x₁ fixes the reference.':'')];
}

function ilpRows(p){
  const out=[];
  for(const [j,row] of p.matrix.entries()){
    const terms=row.flatMap((c,k)=>Number(c)===0?[]:[[k,c]]);
    if(terms.length&&terms.length<=6&&terms.every(([,v])=>String(v).length<=5)&&String(p.rhs[j]).length<=6)
      out.push({j,terms,rhs:p.rhs[j]});
  }
  return out;
}
function inequalityStudy(row,w,from,to){
  const {j,terms,rhs}=row;
  const sum=w?terms.reduce((s,[id,c])=>s+(w[id]?Number(c):0),0):null;
  const positions=terms.map((_,k)=>270+(k-(terms.length-1)/2)*Math.min(116,512/terms.length));
  let body=positions.map(x=>lineAt([x,99],[270,171],faint)).join('');
  terms.forEach(([id,c],k)=>{
    const x=positions[k],bit=w?Number(w[id]):null;
    body+=labelAt(x,21,scaleVariable(id+1),ink,15)+labelledBox(x,56,60,35,bit??'?',bit?teal:pale,bit?'white':ink,17);
    body+=labelledBox(x,102,76,30,'× '+c,tint,violet,14);
  });
  const formula=expression(terms.map(([id,c])=>[c,scaleVariable(id+1)]))+' ≤ '+rhs;
  body+=labelledBox(270,175,207,48,(w?sum:'Σ')+' ≤ '+rhs,ink,'white',21)+labelAt(270,225,'Row '+(j+1)+(w?'   ·   slack '+(Number(rhs)-sum):''),teal,15);
  const target=to==='binary-ilp';
  const meaning={
    'subset-sum':'The two opposite inequalities impose equality. Selecting an item adds its value in one row and subtracts it in the other.',
    knapsack:'One row caps the weight. The other negates profits and the goal to enforce a minimum profit using the same ≤ comparison.',
    'set-cover':'A negative row requires a selected set covering the element. A positive row limits the total number of chosen sets.',
    'hitting-set':'A negative row requires a chosen element in the set. A positive row limits the total number of chosen elements.',
    'max-cut':'The auxiliary bits record edge crossings. The rows enforce those values, fix a side for the reference vertex and impose the cut threshold.'
  };
  return [plate('Binary variables feeding a weighted inequality',body),'Weighted row '+(j+1),
    target?(meaning[from]||'A selected bit contributes its signed coefficient to the sum. A zero bit contributes nothing. Every row must meet its bound.'):
    'This source inequality must hold for an assignment to extend through the reduction. Zero coefficients have been omitted. Other rows can further restrict the same bits.',
    formula+(w?'   ·   left side '+sum:'')];
}

function allowedStudy(p,j,w,from,to){
  const [scope,allowed]=p.tables[j], domains=scope.map(v=>p.domains[v]);
  let body='';
  if(scope.length===2){
    const links=[],dots=[];
    domains.forEach((ds,k)=>{
      const x=k?425:115;
      dots.push(labelAt(x,19,'Variable '+scope[k],violet,15));
      ds.forEach((v,i)=>{
        const y=55+Math.min(49,168/Math.max(1,ds.length-1))*i;
        const chosen=w?.[scope[k]]===v;
        dots.push(labelledBox(x,y,82,34,v,chosen?teal:pale,chosen?'white':ink,16));
      });
    });
    for(const pair of allowed){
      const xy=pair.map((v,k)=>[k?384:156,55+Math.min(49,168/Math.max(1,domains[k].length-1))*domains[k].indexOf(v)]);
      const active=pair.every((v,k)=>w?.[scope[k]]===v);
      links[active?'push':'unshift'](lineAt(...xy,active?teal:faint,false,false,active?4:2));
    }
    body=links.join('')+dots.join('');
  }else{
    const dx=Math.min(120,460/scope.length);
    scope.forEach((v,k)=>{
      const x=270+(k-(scope.length-1)/2)*dx;
      body+=labelAt(x,18,'Var '+v,violet,14);
      allowed.forEach((tuple,i)=>{
        const selected=tuple.every((n,u)=>w?.[scope[u]]===n);
        body+=labelledBox(x,51+i*35,dx-8,30,tuple[k],selected?teal:pale,selected?'white':ink);
      });
    });
  }
  const total=domains.reduce((s,d)=>s*d.length,1);
  const why=from==='list-3-coloring'||from==='precoloring-extension-3'?
    'Each column lists the legal colors of a vertex. An edge allows exactly the pairs with unequal colors.':
    to==='finite-csp'&&['sat','3sat'].includes(from)?
    'A table lists the Boolean tuples admitted by one local condition. Longer clauses can share intermediate OR values across consecutive tables.':
    ['sat','3sat'].includes(to)?
    'Each domain value has a Boolean indicator. The encoding selects one per variable and enforces membership in the allowed table.':
    'Only the listed tuples are permitted on these variables. Other constraints can eliminate additional choices.';
  return [plate('Allowed tuples of a constraint table',body),'Allowed '+(scope.length===2?'pairs':'tuples')+' · table '+(j+1),why,
    `${allowed.length} of ${total} local combinations are allowed.`+(w?' Green marks the tuple used by this witness.':'')];
}

const isMatching=o=>['PerfectThreeMatching','ThreeMatching'].includes(o.model);
const matchSizes=p=>p.part_sizes||[p.part_size,p.part_size,p.part_size];
const smallMatching=p=>p.triples.length>0&&p.triples.length<=16&&Math.max(...matchSizes(p))<=5;
function matchingPicture(p,w,j=-1){
  const sizes=matchSizes(p), groups=['X','Y','Z'];
  const coords=(k,i)=>[85+k*185,125+(i-(sizes[k]-1)/2)*Math.min(72,158/Math.max(1,sizes[k]-1))];
  const layers=['','',''];
  p.triples.forEach((row,i)=>{
    if(j>=0&&i!==j&&!w?.[i])return;
    const pts=row.map((v,k)=>coords(k,v));
    const level=i===j?2:w?.[i]?1:0;
    const color=i===j&&!w?.[i]?violet:w?.[i]?teal:'#c7cedf';
    layers[level]+=lineAt(pts[0],pts[1],color,false,false,[1.6,4,5][level])+lineAt(pts[1],pts[2],color,false,false,[1.6,4,5][level]);
  });
  let body=layers.join('');
  sizes.forEach((n,k)=>{
    body+=labelAt(85+185*k,14,groups[k],ink,15);
    for(let i=0;i<n;i++){
      const active=p.triples[j]?.[k]===i;
      const used=p.triples.some((t,h)=>w?.[h]&&t[k]===i);
      const [x,y]=coords(k,i);
      if(active)body+=`<circle cx="${x}" cy="${y}" r="22" fill="white" stroke="${violet}" stroke-width="2"/>`;
      body+=dotAt([x,y],groups[k]+i,i,used?teal:null,null,16);
    }
  });
  if(j<0)body+=labelAt(270,236,'See Triples for the exact combinations at shared vertices.',ink,13);
  return plate('Triples connecting three disjoint parts',body);
}
function matchingStudy(p,j,w,other){
  const row=p.triples[j],sizes=matchSizes(p);
  const label=row.map((v,k)=>'XYZ'[k]+subNum(v)).join(' · ');
  const flat=row.map((v,k)=>v+sizes.slice(0,k).reduce((a,b)=>a+b,0));
  const conversion=other.model==='ExactThreeCover'?'Offset the three parts into one universe. This triple becomes the set {'+flat.join(', ')+'}.':
    other.model==='BinaryILP'?'An incidence row restricts how many chosen triples may use a coordinate. The highlighted triple contributes to three coordinates.':
    p.part_size!=null?'A perfect matching has to use each coordinate exactly once.':'Selected triples cannot share any coordinate in the same part.';
  return [matchingPicture(p,w,j),'Triple '+j+' across three parts',conversion,
    label+' · The rings mark this triple.'+(w?' Green shows selected triples.':'')];
}

const setModels=new Set(['SetPacking','ExactThreeCover','ExactCover','BoundedSetSystem']);
const smallSets=p=>p.sets.length>0&&p.universe>0&&p.sets.length<=11&&p.universe<=9;
// Reconstruct each original test at the input of an indexed set map.
// Draw arrows only when the actual output supplies the indicated proof.
function setComparison(key,a,b){
  const p=a.fields,q=b.fields,hit=q.kind==='hitting-set',pack=b.model==='SetPacking',one=b.model==='ExactCover';
  const n=hit?q.universe:q.sets.length;
  if(n>8||(hit?q.sets.length:q.universe)>9)return;
  const columns=(u,rows)=>Array.from({length:u},(_,j)=>rows.flatMap((s,i)=>s.includes(j)?[i]:[]));
  const kept=hit?q.sets:columns(q.universe,q.sets);
  let rows,label='e',unit='set';
  if(key==='AT-min-SM03'||key==='AT-min-SM08'||key.startsWith('AT-min-SM07-')){
    if(isMatching(a)){
      const [x,y,z]=matchSizes(p);
      if(x+y+z>9||p.triples.length!==n)return;
      rows=columns(x+y+z,p.triples.map(([i,j,k])=>[i,x+j,x+y+k]));
      unit='triple';
    }else{
      if(p.universe>9||p.sets.length!==n)return;
      rows=columns(p.universe,p.sets);
    }
  }else if(key==='AT-min-K25-dom-cover'){
    // K25 already takes the minimal closed neighborhoods. Show the
    // reduction from the original graph, including that earlier work.
    if(p.graph.fields.nvertices!==n)return;
    rows=Array.from({length:n},(_,i)=>[i]);
    for(const [u,v] of p.graph.fields.edges){rows[u].push(v);rows[v].push(u)}
    rows.forEach(row=>row.sort((x,y)=>x-y));
    label='N';unit='vertex';
  }else if(key.startsWith('AT-min-SC03-')){
    rows=p.graph.fields.edges;label='E';unit='vertex';
  }else if(key==='AT-min-SC01-set-cover'){
    if(p.universe>9)return;
    rows=columns(p.universe,p.sets);unit='element';
  }else return;
  if(!rows.length||rows.length>9)return;
  const subset=(s,t)=>s.every(i=>t.includes(i));
  const implies=(s,t)=>pack?subset(t,s):subset(s,t)&&(!one||s.length===t.length);
  const links=rows.map(t=>pack&&t.length<2?-1:kept.findIndex(s=>implies(s,t)));
  if(rows.some((t,i)=>links[i]<0&&(!pack||t.length>=2))||
     kept.some(s=>!rows.some(t=>s.length===t.length&&subset(s,t))))return;
  return {rows,kept,links,label,unit,hit,pack,one,n};
}
function setStudy(table,j,w){
  const {rows,kept,links,label,unit,hit,pack,one,n}=table;
  const k=links[j],focus=rows[j],support=kept[k];
  const rule=one?'= 1':pack?'≤ 1':'≥ 1';
  const name=(left,i)=>(left?label:hit?'S':'e')+subNum(i);
  const y=(list,i)=>164+(i-(list.length-1)/2)*Math.min(46,206/Math.max(1,list.length-1));
  const cost=list=>list.reduce((v,s)=>v+s.length,0);
  let body=labelAt(116,19,'Original · '+rows.length,ink,16)+labelAt(424,19,'Retained · '+kept.length,violet,16);
  body+=labelAt(270,19,rule,ink,16);
  const box=(list,i,left)=>{
    const row=list[i],cy=y(list,i),cx=left?116:424,on=i===(left?j:k);
    const related=left&&k>=0&&links[i]===k;
    const color=on?(k<0?orange:violet):related?violet:ink;
    let s=rounded(cx-106,cy-12,212,24,on?k<0?'#fff0e3':tint:related?'#f4f2ff':pale,on?color:related?'#bcb7ec':'none',6);
    s+=labelAt(cx-85,cy,name(left,i),color,14);
    if(!row.length)s+=labelAt(cx+15,cy,'∅',ink,15);
    for(let v=0;v<n;v++){
      const x=cx+18+(v-(n-1)/2)*Math.min(30,148/Math.max(1,n-1));
      if(!row.includes(v)){if(row.length)s+=labelAt(x,cy,'·',faint,15);continue}
      const yes=w?.[v];
      s+=labelledBox(x,cy,19,19,v,yes?teal:'white',yes?'white':color,13);
    }
    const target=left?i:links.indexOf(i);
    const description=(left?'Original ':'Retained ')+name(left,i)+', choices '+(row.join(', ')||'none');
    return target<0?s:studyRegion(target,description,s);
  };
  if(k>=0)body+=rounded(314,y(kept,k)-15,220,30,tint);
  for(const active of [false,true])links.forEach((v,i)=>{
    if(v<0||(i===j)!==active)return;
    const a=y(rows,i),b=y(kept,v),color=active?violet:v===k?'#9790ce':'#bcc5d9';
    body+='<path d="M225 '+a+' C268 '+a+' 272 '+b+' 309 '+b+'" stroke="'+color+'" stroke-width="'+(active?3:1.6)+'" fill="none"/>';
    body+='<path d="M305 '+(b-5)+' l9 5 -9 5Z" fill="'+color+'"/>';
  });
  rows.forEach((_,i)=>body+=box(rows,i,true));
  kept.forEach((_,i)=>body+=box(kept,i,false));
  if(!kept.length)body+=labelledBox(424,164,203,44,'No conflicts',pale,teal);
  if(k<0)body+=labelAt(270,y(rows,j),'omit',orange,14);
  body+=labelAt(270,305,cost(rows)+' → '+cost(kept)+' incidences   ·   '+n+' choice bits',ink,15);
  const relation=k<0?'At most one choice uses this element. It cannot create a conflict.':
    one?'Equal groups test exactly the same choices. Testing them once preserves exact coverage.':
    pack?'At most one choice in the retained group may be selected. This also prevents conflicts in every smaller group linked to it.':
    'Selecting a member of the retained group hits every larger group linked to it. The budget stays fixed.';
  const reason=k<0?'Vacuous test':support.length===focus.length?'Same choices':pack?'Larger conflict group':'Smaller requirement';
  const together=links.filter(v=>v===k).length;
  const heading=name(true,j)+(k<0?' drops out':' → '+name(false,k))+' · '+(k>=0&&together>1?together+' tests share this row':reason);
  return [plate('Original and retained set requirements',body,true),heading,relation,
    'Select a row to trace it. Each number is '+(unit==='element'?'an ':'a ')+unit+' index.'+(w?' Green marks selected choices.':'')+' Each row tests how many are selected ('+rule+').'];
}

function incidencePicture(p,w,j=-1){
  const n=p.sets.length, m=p.universe, hit=p.kind==='hitting-set';
  const dx=Math.min(48,426/n),dy=Math.min(37,194/m);
  const x=i=>283+(i-(n-1)/2)*dx, y=u=>141+(u-(m-1)/2)*dy;
  const r=Math.min(9,dy*.36);
  let body='';
  for(let u=0;u<m;u++){
    const active=hit?w?.[u]:u===j;
    if(active)body+=rounded(x(0)-63,y(u)-dy/2+1,n*dx+72,dy-2,hit?mint:tint);
    body+=labelAt(x(0)-40,y(u),'e'+subNum(u),active?(hit?teal:violet):ink);
  }
  p.sets.forEach((s,i)=>{
    const selected=!hit&&w?.[i];
    body+=labelledBox(x(i),21,dx-5,26,'S'+subNum(i),selected?teal:hit&&i===j?violet:pale,selected||hit&&i===j?'white':ink,13);
    for(let u=0;u<m;u++){
      const member=s.includes(u), on=member&&(hit?w?.[u]:selected);
      body+=`<circle cx="${x(i)}" cy="${y(u)}" r="${member?r:2}" fill="${member?(on?teal:violet):'#cdd2df'}"/>`;
    }
  });
  return plate('Incidence of indexed sets and elements',body);
}
function incidenceStudy(obj,j,w,other){
  const p=obj.fields,hit=p.kind==='hitting-set', packing=obj.model==='SetPacking', exact=['ExactThreeCover','ExactCover'].includes(obj.model);
  const count=hit?p.sets[j].filter(i=>w?.[i]).length:p.sets.filter((s,i)=>s.includes(j)&&w?.[i]).length;
  const rule=hit?'Each set must contain a chosen element.':packing?'An element can belong to at most one chosen set.':exact?'Each element must belong to exactly one chosen set.':'Each element must belong to at least one chosen set.';
  const link=packing&&other.model==='VertexSubset'?' Sets in this row form a conflict clique.':
    other.model==='DominatingSet'?' A column corresponds to a vertex. The remaining coverage requirements come from closed neighborhoods.':
    other.model==='CNF'&&exact?' Each set is a separate choice, even when two sets contain the same elements.':'';
  return [incidencePicture(p,w,j),hit?'Hit set S'+subNum(j):'Cover element e'+subNum(j),rule+link,
    'Large dots mark membership.'+(w?` Green marks the selection. ${hit?'Hits in this set':'Coverage of this row'} = ${count}.`:'')];
}

function dualPicture(p,q,x,w){
  const n=p.graph.fields.nvertices;
  let body=labelAt(270,119,'→',violet,26);
  for(const [k,obj,bits] of [[0,p,x],[1,q,w]]){
    const center=k?410:130;
    const pos=Array.from({length:n},(_,i)=>{
      const a=i*2*Math.PI/n-(n===2?0:Math.PI/2);
      return [center+Math.cos(a)*86,119+Math.sin(a)*75];
    });
    body+=labelAt(center,13,title(obj.kind),ink,15);
    obj.graph.fields.edges.forEach(([a,b])=>body+=lineAt(pos[a],pos[b],faint));
    pos.forEach((xy,i)=>body+=dotAt(xy,i,i,bits?.[i]?teal:null,null,16));
    body+=labelAt(center,227,(obj.kind==='vertex-cover'?'At most ':'At least ')+obj.threshold,violet);
  }
  const swap=(p.kind==='vertex-cover')!==(q.kind==='vertex-cover');
  const complement=(p.kind==='clique')!==(q.kind==='clique');
  return [plate('Two subset problems with corresponding vertex IDs',body),swap?'Complement the chosen vertices':'Keep the chosen vertices',
    (complement?'Replace edges with nonedges between distinct vertices. A clique is independent in the complementary graph.':'Every edge has a covered endpoint exactly when the uncovered vertices form an independent set.'),
    (swap?`Reverse membership and use ${n} − ${p.threshold} = ${q.threshold} as the new bound.`:'Keep the size bound and all membership bits.')+(w?' Green means selected.':'')];
}
function diamondStudy(p,q,w,j){
  const base=4*j, coords=[[139,115],[401,115],[270,32],[270,199]];
  let body='';
  for(const [a,b] of q.graph.fields.edges){
    if(a>=base&&b<base+4)body+=lineAt(coords[a-base],coords[b-base],ink);
  }
  for(const [k,xy] of coords.entries()){
    body+=dotAt(xy,base+k,['F','T','a','b'][k],w?.[base+k]?teal:null);
    body+=labelAt(xy[0]+(k===0?-49:48),xy[1],'v'+subNum(base+k),violet);
  }
  return [plate('The four vertices for a single variable',body),'Dominate both private vertices',
    'The private vertices a and b are nonadjacent. Either F or T dominates both. Selecting neither would require spending two choices in this block.',
    `The budget of ${p.nvars} allows one choice per variable. Clause vertices outside this view touch the literals that satisfy them.`];
}
// Read the actual satisfying-tuple cliques, including their variable
// conflicts. A width-three clause has one missing tuple and at most seven
// graph vertices. Validate the correspondence before exposing a diagram.
function clauseCliques(p,q){
  const {edges,nvertices}=q.graph.fields, first=2*p.nvars;
  if(nvertices<=first)return [];
  const near=Array.from({length:nvertices},()=>[]);
  for(const [u,v] of edges){near[u].push(v);near[v].push(u)}
  const blocks=[];
  for(let base=first;base<nvertices;){
    const group=[base,...near[base].filter(x=>x>=first)].sort((a,b)=>a-b);
    const vars=near[base].filter(x=>x<first).map(x=>x>>1).sort((a,b)=>a-b);
    if(!vars.length||vars.length>3||group.length!==(1<<vars.length)-1)return [];
    const rows=Array(1<<vars.length).fill(null);
    for(const [k,id] of group.entries()){
      if(id!==base+k||near[id].length!==group.length-1+vars.length||
         group.some(v=>v!==id&&!near[id].includes(v)))return [];
      let mask=0;
      for(const v of vars){
        const zero=near[id].includes(2*v), one=near[id].includes(2*v+1);
        if(zero===one)return [];
        mask=2*mask+Number(zero);
      }
      if(rows[mask]!=null)return [];
      rows[mask]=id;
    }
    const missing=rows.indexOf(null);
    const clause=vars.map((v,k)=>(missing>>(vars.length-1-k)&1)?-v-1:v+1);
    if(!p.clauses.some(c=>clause.every(a=>c.includes(a))&&c.every(a=>clause.includes(a))))return [];
    blocks.push({clause,group,rows});
    base+=group.length;
  }
  return blocks;
}

function cliqueStudy({clause,group,rows},w){
  const n=group.length;
  const xy=group.map((_,k)=>{
    const angle=2*Math.PI*k/n-Math.PI/2, r=n===1?0:81;
    return [389+r*Math.cos(angle),132+r*Math.sin(angle)];
  });
  const selected=group.find(v=>w?.[v]);
  const bits=i=>i.toString(2).padStart(clause.length,'0');
  let body=labelAt(123,14,rowText(clause),violet,16)+labelAt(389,14,'Clause clique',violet,16);
  for(const [k,id] of rows.entries()){
    const height=26,y=44+k*height+(8-rows.length)*height/2;
    const on=id===selected, skip=id==null;
    body+=rounded(12,y-11,222,22,on?mint:skip?'#feece6':pale,'none',5);
    body+=labelAt(70,y,bits(k).split('').join('  '),on?teal:ink,14);
    body+=labelAt(166,y,skip?'Excluded':'Vertex '+id,skip?orange:on?teal:ink,13);
  }
  for(const [i,v] of group.entries())for(let j=0;j<i;j++){
    const active=v===selected||group[j]===selected;
    body+=lineAt(xy[i],xy[j],active?violet:faint,false,false,active?2:1.3);
  }
  for(const [i,id] of group.entries())body+=dotAt(xy[i],id,id,w?.[id]?teal:null);
  return [plate('Satisfying rows and their complete conflict graph',body),'One choice for the clause',
    'Read the bits in variable order. Each satisfying row gets one vertex. All pairs are adjacent, so an independent set can select at most one. Edges to the variable pairs force the matching row.',
    'Only '+bits(rows.indexOf(null))+' falsifies this clause.'+(selected!=null?' This assignment selects vertex '+selected+'.':'')];
}

function tupleStudy(p,q,j,w){
  const n=p.nvars, id=2*n+j;
  const neighbors=q.graph.fields.edges.filter(([a,b])=>a<2*n&&b===id).map(([v])=>v);
  const xy=[270,175];
  let body='';
  neighbors.forEach((v,k)=>{
    const x=270+(k-(neighbors.length-1)/2)*175;
    const ends=[[x-38,64],[x+38,64]];
    body+=lineAt(ends[0],ends[1],ink)+lineAt(ends[v%2],xy,violet);
    body+=labelAt(x,21,scaleVariable(1+(v>>1)),violet);
    for(let b=0;b<2;b++){
      const u=v-v%2+b;
      body+=dotAt(ends[b],u,b,w?.[u]?teal:null);
    }
  });
  const tuple=neighbors.map(v=>1-v%2).join('');
  body+=dotAt(xy,id,tuple,w?.[id]?teal:violet,null,25)+labelAt(270,225,'Tuple vertex '+id,ink);
  return [plate('Conflicts of a local satisfying tuple',body),'One vertex per satisfying tuple',
    'A tuple conflicts with the opposite variable value at each input. All tuples of this clause also form a clique, so at most one can be chosen.',
    `Vertex ${id} requires ${tuple} in the variable order shown.`+(w?` It is ${w[id]?'selected':'excluded'} in this independent set.`:'')];
}

// Both compilers use an n by n permutation matrix. A Hamiltonian cycle
// numbers its inputs by vertex first. A path numbers them by position.
function orderStudy(n,cycle,j,w){
  const pos=cycle?'vertex first':'position first', dx=Math.min(68,388/n), dy=Math.min(60,185/n);
  const x0=284-(n-1)*dx/2, y0=132-(n-1)*dy/2;
  let body=labelAt(270,11,'Position in the '+(cycle?'cycle':'path'),violet,14);
  for(let col=0;col<n;col++)body+=labelAt(x0+col*dx,33,col,ink,13);
  for(let v=0;v<n;v++){
    const y=y0+dy*v;
    body+=labelAt(x0-dx/2-26,y,'v'+subNum(v),ink);
    for(let k=0;k<n;k++){
      const index=cycle?v*n+k:k*n+v, selected=w?.[index];
      body+=labelledBox(x0+k*dx,y,dx-5,dy-5,scaleVariable(index+1),selected?teal:k===j?tint:pale,selected?'white':k===j?violet:ink,15);
    }
  }
  const assignment=w?Array.from({length:n},(_,v)=>v).find(v=>w[cycle?v*n+j:j*n+v]):null;
  return [plate('Vertex and position indicators',body),'One vertex at each position',
    'Each row and each column must contain one true bit. The other clauses exclude forbidden steps between successive positions.'+(cycle?' The last vertex also has to lead back to the first.':''),
    `The compiler numbers bits ${pos}. `+(w?`Position ${j} holds vertex ${assignment}. Green marks true variables.`:'Each cell gives the corresponding CNF variable.')];
}
function splitRoot(p,j,w){
  const last=p.nvertices, [u]=p.edges.filter(e=>e[1]===0)[j], on=w?.at(-2)===u;
  const start=[80,161], finish=[460,161], prev=[270,161], color=on?teal:ink;
  const back=p.edges.some(([a,b])=>a===0&&b===u);
  const body=lineAt([348,61],[192,61],color,false,true,3)+
    (back?lineAt([192,43],[348,43],violet,false,true,3):'')+
    dotAt([192,52],0,'0',violet)+dotAt([348,52],u,u,on?teal:null)+
    (back?lineAt(start,prev,violet,false,true,3):'')+lineAt(prev,finish,color,false,true,3)+
    dotAt(start,0,'0',violet)+dotAt(finish,last,last,violet)+dotAt(prev,u,u,on?teal:null)+
    labelAt(80,208,'Start',violet)+labelAt(460,208,'End',violet)+
    labelAt(270,106,'Split vertex 0',ink,15);
  return [plate('Redirect an incoming arc from the root to a fresh end vertex',body),'Open the cycle at its root',
    `Retain every outgoing arc of vertex 0. Redirect each incoming arc to a new endpoint ${last}. Vertex 0 can only start a path and ${last} can only end it.`,
    `${u} → 0 becomes ${u} → ${last}.`+(w?(on?' This is the last arc of the selected path.':' The selected path uses a different final arc.'):'')];
}
function weightedEdge(p,edge,k,w,bits,encoding){
  const n=p.weights.length,[u,v]=edge;
  const positions=Array.from({length:n},(_,j)=>[147+105*Math.sin(j*2*Math.PI/n),124-98*Math.cos(j*2*Math.PI/n)]);
  const used=new Set((w||[]).map((a,i)=>linkKey(a,w[(i+1)%n])));
  let lines='',dots='';
  for(let i=0;i<n;i++){
    for(let j=i+1;j<n;j++){
      const selected=used.has(linkKey(i,j)),focus=i===u&&j===v;
      lines+=lineAt(positions[i],positions[j],focus?violet:selected?teal:'#ced5e5',focus&&!selected,false,focus||selected?4:1.2);
    }
    dots+=dotAt(positions[i],i,i,i===u||i===v?violet:null,null,15);
  }
  const cost=p.weights[u][v], on=used.has(linkKey(u,v));
  const price=w?w.reduce((s,a,i)=>s+BigInt(p.weights[a][w[(i+1)%n]]),0n):null;
  const body=lines+dots+labelAt(391,46,'Edge '+u+' — '+v,ink,17)+
    labelledBox(391,95,188,42,'Cost  '+cost,tint,violet,17)+
    labelAt(391,154,encoding?scaleVariable(k+1)+(bits?' = '+Number(bits[k]):''):(w?on?'In tour':'Outside tour':'Candidate'),ink,18)+
    labelAt(391,201,w?`${price} ≤ ${p.budget}`:'Budget '+p.budget,teal,16);
  return [plate('Highlighted travel edge and its cost',body),encoding?'One Boolean per possible edge':'Penalize missing edges',
    encoding?'The selected edges have degree two at each vertex and must form one connected tour within budget. The edge set forgets the starting point and direction.':
    'Every edge in the original graph has the same low cost. All other pairs cost one more. The tour budget allows no extra cost.',
    (encoding?`The indicator ${scaleVariable(k+1)} controls the cost of this edge.`:`The budget is ${p.budget} for ${n} visits.`)+(w?` Selected tour cost ${price}.`:'')];
}

// A binary clause is equivalent to both of its implications. Display both
// directions and the actual truth values, including the vacuous direction.
function implicationStudy(q,j,w){
  const [a,b]=q.clauses[j];
  let body=labelAt(270,26,'C'+subNum(j+1)+'   ·   '+rowText([a,b]),ink,20);
  [[-a,b],[-b,a]].forEach(([u,v],k)=>{
    const y=94+k*86, active=atBit(w,u);
    body+=lineAt([152,y],[409,y],active?teal:faint,false,true,3);
    body+=labelledBox(90,y,132,44,sigName(w,u),active?mint:pale,bitInk(active),17);
    body+=labelledBox(455,y,132,44,sigName(w,v),atBit(w,v)?mint:pale,bitInk(atBit(w,v)),17);
    body+=labelAt(270,y-19,w?(active?'forces':'inactive'):'implies',active?teal:ink,14);
  });
  return [plate('Both implication arcs of a binary clause',body),'Follow a binary clause',
    'If either literal is false, the other must be true. The two arcs express the same clause. Each arc can propagate a forced value as soon as its premise holds.',
    `Only ${litName(-a)} and ${litName(-b)} together violate this clause.`+(w?' Green arrows have true premises.':'')];
}
// Given a physical edge, find a permutation cover that certifies why the
// edge survives. A forced row is never displaced by an augmenting path.
function coverThrough(after,index){
  const q=after.object.fields,g=q.graph?.fields||q,n=g.nvertices;
  const path=after.relation.endsWith('path'), size=n+Number(path);
  const adj=Array.from({length:size},()=>[]);
  for(const [a,b] of g.edges){
    adj[a].push(b);
    if(!g.directed)adj[b].push(a);
  }
  if(path){
    const pinned=after.object.model==='STPath';
    for(let i=0;i<n;i++){
      if(!pinned||q.start===i)adj[n].push(i);
      if(!pinned||q.end===i)adj[i].push(n);
    }
  }
  function force(a,b){
    const owner=Array(size).fill(-1);
    owner[b]=a;
    function augment(i,seen){
      for(const j of adj[i]){
        if(j===b||seen.has(j))continue;
        seen.add(j);
        if(owner[j]===-1||augment(owner[j],seen)){
          owner[j]=i;
          return true;
        }
      }
      return false;
    }
    for(let i=0;i<size;i++)if(i!==a&&!augment(i,new Set()))return null;
    const next=Array(size);
    owner.forEach((i,j)=>{next[i]=j});
    return {adj,next,a,b,n,path};
  }
  const [a,b]=g.edges[index];
  return force(a,b)||(!g.directed&&force(b,a));
}

function coverStudy(after,index){
  const {adj,next,a,b,n,path}=coverThrough(after,index);
  const q=after.object.fields,g=q.graph?.fields||q;
  const edgeId=(i,j)=>g.directed?i+','+j:linkKey(i,j);
  const positions=new Map(g.edges.map(([i,j],k)=>[edgeId(i,j),k]));
  const name=i=>i===n?'★':String(i), size=adj.length;
  const step=Math.min(46,234/size),font=Math.min(15,step*.68);
  const x=i=>151+(i-(size-1)/2)*step, y=i=>166+(i-(size-1)/2)*step;
  let body=labelAt(146,17,'Outgoing × incoming',ink,15);
  for(let i=0;i<size;i++){
    body+=labelAt(x(i),y(0)-step/2-13,name(i),i===b?violet:ink,font);
    body+=labelAt(x(0)-step/2-14,y(i),name(i),i===a?violet:ink,font);
    for(let j=0;j<size;j++){
      const legal=adj[i].includes(j), chosen=next[i]===j;
      let cell=rounded(x(j)-step/2+1,y(i)-step/2+1,step-2,step-2,chosen?i===a?violet:teal:pale,'none',Math.min(5,step/5));
      if(legal)cell+=`<circle cx="${x(j)}" cy="${y(i)}" r="${Math.max(1.7,step*.12)}" fill="${chosen?'white':'#8c99b6'}"/>`;
      const pos=positions.get(edgeId(i,j));
      body+=pos==null?cell:studyRegion(pos,'Edge '+name(i)+(g.directed?' → ':' — ')+name(j),cell);
    }
  }
  const cycles=[],visited=new Set();
  for(const root of [a,...next.keys()]){
    if(visited.has(root))continue;
    const group=[];
    for(let i=root;!visited.has(i);i=next[i]){group.push(i);visited.add(i)}
    cycles.push(group);
  }
  body+=labelledBox(407,44,206,37,'Keep '+name(a)+' → '+name(b),tint,violet,17);
  body+=labelAt(407,88,cycles.length===1?'One cycle':cycles.length+' disjoint cycles',ink,15);
  // Draw the permutation itself. For a two-cycle, offset the return
  // arrow so both directions remain visible on the same pair of labels.
  const columns=cycles.length===1?1:2,rows=Math.ceil(cycles.length/columns);
  const height=184/rows;
  cycles.forEach((group,h)=>{
    const lone=h===cycles.length-1&&h%columns===0;
    const cx=lone?407:h%2?466:348,cy=104+(Math.floor(h/columns)+.5)*height;
    const two=group.length===2;
    const radius=two?Math.min(lone?66:34,42):Math.min(height/2-13,lone?78:45);
    const r=Math.min(two?15:16,height/2-5,two?15:radius*Math.sin(Math.PI/group.length)*.68);
    const pts=group.map((_,k)=>{
      const theta=2*Math.PI*k/group.length-(two?Math.PI:Math.PI/2);
      return [cx+radius*Math.cos(theta),cy+radius*Math.sin(theta)];
    });
    for(const [k,i] of group.entries()){
      const [x,y]=pts[k],[u,v]=pts[(k+1)%group.length];
      const theta=Math.atan2(v-y,u-x),len=Math.hypot(u-x,v-y);
      const side=two?-r*.38:0,tip=len-r-1,head=Math.min(8,(len-2*r)*.5);
      const color=i===a?violet:teal;
      body+=`<g transform="translate(${x} ${y}) rotate(${theta*180/Math.PI}) translate(0 ${side})">
        <path d="M0 0 H${tip-head}" stroke="${color}" stroke-width="${i===a?3.5:2}"/>
        <path d="M${tip} 0 l${-head} ${head*.52} v${-head*1.04}Z" fill="${color}"/></g>`;
    }
    for(const [k,i] of group.entries()){
      const [x,y]=pts[k];
      body+=`<circle cx="${x}" cy="${y}" r="${r}" fill="${i===a?violet:teal}"/>`+
        labelAt(x,y,name(i),'white',Math.min(14,r*1.1));
    }
  });
  body+=labelAt(270,309,path?'★ closes the path for the matching test':'Dots show allowed arcs · colored cells form one cover',ink,13);
  const what=cycles.length>1?'This cover splits into several cycles. The comparison keeps these edges even when this particular cover is disconnected.':
    'The highlighted permutation is a single cycle. The comparison also preserves covers that split into several cycles.';
  return [plate('Permutation cover through '+a+' to '+b,body,true),'Why this edge survives',
    'The purple cell fixes one edge. Green cells complete the matching. Each vertex has one outgoing and one incoming arc. '+(path?'The star is temporary. ':'')+
    'Select a dotted cell for a retained edge or use the arrows to step through the edges.',what];
}

function tourParts(key,before,after,add){
  if(key.startsWith('AT-min-')&&/(hamiltonian-|longest-)(path|cycle)$/.test(after.relation)){
    const output=after.object.fields,graph=output.graph?.fields||output;
    if(graph.nvertices<=16)add('cover','Cycle cover',graph.edges.length,j=>coverStudy(after,j));
  }
  const a=before.object,b=after.object,p=a.fields,q=b.fields;
  const cycle=/^H01-/.test(key);
  if(b.model==='CNF'&&(cycle||key.startsWith('K25-verifier-')&&['HamiltonianPath','STPath'].includes(a.model))){
    const n=(cycle?p:p.graph.fields).nvertices;
    if(n>=2&&n<=7&&q.nvars>=n*n)
      add('positions','Visit matrix',n,(j,x,w)=>orderStudy(n,cycle,j,w));
  }
  if(['K25-dhc-st','K25-dhc-dhp'].includes(key)&&p.nvertices>=2){
    add('root','Split the root',p.edges.filter(e=>e[1]===0).length,(j,x,w)=>splitRoot(p,j,w));
  }
  if(/^T01-/.test(key)||['H05','H05Z'].includes(key)){
    const encoding=a.model==='TSP',f=encoding?p:q,n=f.weights.length;
    if(n>=3&&n<=8&&String(f.budget).length<=9&&f.weights.every(r=>r.every(c=>String(c).length<=8))){
      const edges=[];
      for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)edges.push([u,v]);
      add('travel','Tour edges',edges.length,(j,x,w)=>weightedEdge(f,edges[j],j,encoding?x:w,w,encoding));
    }
  }
}

function seamStudy(n,w){
  const body=lineAt([80,56],[460,56],ink)+lineAt([80,56],[270,56],orange,true,false,4)+
    dotAt([80,56],0,'0',violet)+dotAt([270,56],1,'1',violet)+dotAt([460,56],2,'2',violet)+
    labelAt(175,24,'Remove',orange)+labelAt(365,24,'Keep',ink)+
    lineAt([58,163],[175,163],ink)+lineAt([175,163],[339,163],faint,true)+lineAt([339,163],[476,163],teal,false,false,4)+
    dotAt([58,163],1,'1',violet)+dotAt([175,163],2,'2',violet)+dotAt([339,163],0,'0',violet)+dotAt([476,163],3*n,3*n,teal)+
    labelAt(58,212,'Start',violet)+labelAt(255,136,'Other triples',ink)+labelAt(476,212,'New leaf',teal);
  return [plate('Cut the root triple and attach a new leaf',body),'Turn a directed cycle into an undirected path',
    'Split each vertex into three. Remove the edge between 0 and 1 and attach a new leaf to 0. Vertex 1 and the new leaf now have degree one. The dotted span stands for all intervening triples.',
    `The ${n} vertices become ${3*n+1}.`+(w&&w.length<=13?' Path '+w.join(' → ')+'.':'')];
}
function pinStudy(f,j,w,lists){
  const [v,c]=f.fixed[j], ns=f.graph.fields.edges.filter(e=>e.includes(v)).map(([a,b])=>a===v?b:a);
  let body=labelledBox(96,36,140,35,'Vertex '+v,tint,violet);
  if(lists){
    const row=lists.lists[v];
    body+=dotAt([96,132],v,v,colors[c])+lineAt([119,132],[230,132],violet,false,true);
    for(let i=0;i<3;i++){
      const y=54+73*i;
      body+=labelledBox(361,y,219,47,'Color '+i+(row.includes(i)?'   ✓':'   ×'),row.includes(i)?colors[i]:pale,row.includes(i)?'white':ink,17);
    }
    return [plate('Convert a fixed color to a singleton domain',body),'A pin becomes a singleton list',
      `Only color ${c} is allowed at vertex ${v}. Each free vertex starts with all three colors. The graph edges still forbid equal adjacent colors.`,
      `The same vector of colors satisfies both representations. Vertex ${v} has list {${row.join(', ')}}.`];
  }
  const visible=ns.slice(0,5);
  visible.forEach((u,i)=>{
    const point=[401,124+(i-(visible.length-1)/2)*47];
    body+=lineAt([96,129],point,faint)+dotAt(point,u,u,colors[w?.[u]]);
  });
  body+=dotAt([96,129],v,v,colors[c])+labelAt(96,185,'Fixed color '+c,ink);
  return [plate('Fixed color and adjacent vertices',body),'Fix a palette color directly',
    'The construction fixes the reference colors by name. This removes the permutation freedom. Edges between vertices pinned to distinct colors can be omitted.',
    `Vertex ${v} rules out color ${c} at each of its ${ns.length} neighbors.`+(visible.length<ns.length?' First five shown.':'')];
}

function productStudy(p,q,j,w){
  const [a,b,c]=p.quadratic[j], z=p.nvars+j;
  const x=scaleVariable(a+1),y=scaleVariable(b+1),h=scaleVariable(z+1);
  let body='';
  for(let i=0;i<4;i++){
    const u=i>>1,v=i%2,r=u*v,active=w&&Number(w[a])===u&&Number(w[b])===v;
    const px=64+135*i;
    body+=rounded(px-56,15,112,84,active?mint:pale,active?teal:'none');
    body+=labelAt(px,39,`${u} × ${v}`,ink,16)+labelAt(px,73,`= ${r}`,active?teal:violet,20);
  }
  const rows=q.matrix.slice(3*j,3*j+3);
  rows.forEach((row,i)=>{
    const eq=expression(row.map((v,k)=>[v,scaleVariable(k+1)]))+' ≤ '+q.rhs[3*j+i];
    body+=labelledBox(270,131+40*i,365,33,eq,tint,violet,16);
  });
  return [plate('Linear constraints for a binary product',body),'Replace a product with one bit',
    `The first two inequalities force ${h} to zero when either input is zero. The third forces it to one when both are one. This defines ${h} = ${x} × ${y}.`,
    `The quadratic term becomes ${c} × ${h}.`+(w?` The selected assignment has ${h} = ${Number(w[z])}.`:'')];
}

// Small actual cycles, not a reconstruction of the compiler's cycle list.
// A fixed search budget prevents imported dense graphs monopolizing the UI.
function shortCycles(p){
  const {nvertices:n,edges,directed}=p.graph.fields;
  if(n>128||edges.length>512)return [];
  const adj=Array.from({length:n},()=>[]),cycles=[];
  edges.forEach(([a,b])=>{adj[a].push(b);if(!directed)adj[b].push(a)});
  let budget=6000;
  function extend(start,path){
    const v=path.at(-1);
    for(const u of adj[v]){
      if(--budget<0||cycles.length>=40)return;
      if(u===start&&path.length>=(directed?2:3)){
        if(!directed&&path[1]>v)continue;
        if(p.kind==='odd-cycle-transversal'&&path.length%2===0)continue;
        cycles.push(path);
      }else if(u>start&&!path.includes(u)&&path.length<6)extend(start,[...path,u]);
    }
  }
  for(let v=0;v<n&&budget>0&&cycles.length<40;v++)extend(v,[v]);
  return cycles;
}
function deletionStudy(p,path,w){
  const arc=p.kind==='directed-feedback-arc-set',directed=p.graph.fields.directed;
  const n=path.length, pos=path.map((_,i)=>n===2?[118+i*304,122]:[270+126*Math.sin(i*2*Math.PI/n),123-95*Math.cos(i*2*Math.PI/n)]);
  let body='',nodes='';
  const removed=[];
  path.forEach((v,i)=>{
    const next=(i+1)%n,u=path[next];
    const edge=arc?p.graph.fields.edges.findIndex(([a,b])=>v===a&&u===b):null;
    const deleted=w?.[arc?edge:v];
    if(deleted)removed.push(arc?`${v} → ${u}`:v);
    const shift=n===2?(i?9:-9):0;
    body+=lineAt([pos[i][0],pos[i][1]+shift],[pos[next][0],pos[next][1]+shift],
      arc&&deleted?orange:ink,arc&&deleted,directed,2.7);
    nodes+=dotAt(pos[i],v,v,!arc&&deleted?orange:violet);
    if(!arc&&deleted){
      const [x,y]=pos[i];
      nodes+=`<circle cx="${x}" cy="${y}" r="24" fill="none" stroke="${orange}" stroke-width="2" stroke-dasharray="4 3"/>`;
    }
  });
  const odd=p.kind==='odd-cycle-transversal';
  return [plate('A cycle in the deletion instance',body+nodes),odd?'Break an odd cycle':'Break a '+n+'-cycle',
    (odd?'A bipartite graph cannot contain this odd cycle.':'An acyclic graph cannot contain this cycle.')+
    ` Every feasible deletion must remove at least one of its ${arc?'arcs':'vertices'}. The view samples cycles of length at most six.`,
    w?'Removed on this cycle · '+removed.join(', '):'The cycle is shown before deletion.'];
}

// Keep the full set of alternatives visible on small diagrams. Larger
// instances retain the part pager without shrinking the diagram labels.
function studyTabs(x,y,width,count,current,label,kind){
  const gap=Math.min(108,width/count);
  return Array.from({length:count},(_,i)=>{
    const selected=i===current;
    return studyRegion(i,'Inspect '+kind+' '+label(i),labelledBox(
      x+(i-(count-1)/2)*gap,y,gap-6,32,label(i),selected?violet:pale,selected?'white':ink,15));
  }).join('');
}

// Match occurrence slots, including repeated positions of one variable.
// Positive NAE uses the lexicographically smaller, all-negative row.
function tripleRecord(p,q,j,w){
  const one=q.kind==='1-in-3sat', row=p.clauses[j];
  const target=row.map(x=>one?x:-x).sort((a,b)=>a-b);
  const out=q.clauses.findIndex(t=>t.every((x,i)=>x===target[i]));
  const taken=new Set(),x=i=>104+166*i;
  let body=p.clauses.length>1&&p.clauses.length<=6?
    studyTabs(270,18,520,p.clauses.length,j,i=>'Row '+(i+1),'input'):
    labelAt(270,17,'Input row '+(j+1)+' of '+p.clauses.length,ink,16);
  row.forEach((v,i)=>{
    const dest=target.findIndex((a,k)=>a===(one?v:-v)&&!taken.has(k));
    taken.add(dest);
    const color=[violet,teal,orange][i];
    body+=`<path d="M${x(i)} 78 C${x(i)} 120 ${x(dest)} 123 ${x(dest)} 166" stroke="${color}" stroke-width="3.5" fill="none"/>`;
    if(!one)body+=labelledBox(x(i),95,48,20,'NOT',pale,color,12);
    body+=labelledBox(x(i),59,136,38,sigName(w,v),tint,bitInk(atBit(w,v)),18);
    body+=labelledBox(x(dest),186,136,42,sigName(w,target[dest]),mint,bitInk(atBit(w,target[dest])),18);
  });
  body+=labelAt(270,229,'Output row '+(out+1)+' of '+q.clauses.length,violet,16);
  const total=a=>a.reduce((s,v)=>s+atBit(w,v),0);
  return [plate('Literal positions in the original and canonical triples',body),
    one?'Keep every occurrence':'Reverse all three signs',
    one?'An exactly-one test counts positions. A repeated variable occupies two slots and cannot be true. Reordering the same three slots gives the same test.':
      'A not-all-equal test needs both truth values. Flipping all three values preserves that condition. Sorting the result lets equivalent rows share a single test.',
    (w?'True positions · '+total(row)+' → '+total(target)+'. ':'')+'The wires follow individual positions. '+
      (p.clauses.length===1?'1 input row becomes ':p.clauses.length+' input rows become ')+
      (q.clauses.length===1?'1 output row.':q.clauses.length+' output rows.')];
}

function scaleData(key,p,q){
  const partition=key==='AT-min-K25-partition-sum';
  if(!partition&&key!=='AT-min-K25-sum-knapsack')return;
  const items=partition?p.items.slice(1):p.items;
  if(!items.length||items.length>6||!p.items.every(x=>Number.isSafeInteger(x)&&x<100000))return;
  const b=partition?p.items.reduce((a,x)=>a+x,0)/2:p.target;
  if(!Number.isSafeInteger(b)||b>999999)return;
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const d=items.reduce(gcd,b)||1;
  const out=partition?q.items:q.weights, goal=partition?q.target:q.capacity;
  if(items.length!==out.length||goal*d!==b||items.some((x,i)=>x!==d*out[i]))return;
  if(!partition&&(q.goal!==goal||!q.profits.every((v,i)=>out[i]===v)))return;
  return {items,b,d,out,goal,partition};
}
function scaleStudy(data,w){
  const {items,b,d,out,goal,partition}=data;
  const n=items.length,step=Math.min(105,414/n),x=i=>219+(i-(n-1)/2)*step;
  const widths=(xs,y)=>n*Math.max(1,...xs.map(v=>v.toString(2).length))+y.toString(2).length;
  let body=labelAt(217,16,'Indexed choices',ink,15)+labelAt(476,16,'Bound',ink,15);
  for(let i=0;i<=n;i++){
    const u=i===n?476:x(i),a=i===n?b:items[i],c=i===n?goal:out[i],on=w?.[i];
    const bg=i===n?tint:on?mint:pale, fg=i===n?violet:on?teal:ink;
    body+=labelledBox(u,54,step-7,41,a,bg,fg,16)+labelledBox(u,176,step-7,41,c,bg,fg,16);
    body+=lineAt([u,77],[u,174],fg,false,true,2)+labelledBox(u,111,step-6,25,'÷ '+d,'white',fg,d>999?12:15);
  }
  body+=labelAt(270,223,'One test · '+widths(items,b)+' → '+widths(out,goal)+' payload bits',violet,16);
  const sum=items.reduce((s,v,i)=>s+(w?.[i]?v:0),0);
  return [plate('Scaling the coefficients and the bound together',body),'Divide by the common factor '+d,
    (partition?'The first item fixes the side of the partition. The remaining items must reach half the total. ':
      'Knapsack uses the same numbers in two tests, one for capacity and one for profit. ')+
    'Include the bound when computing the greatest common divisor. The selection bits stay fixed.',
    (w?'Green choices sum to '+sum+' before division and '+sum/d+' after it. ':'')+
    'Each coefficient uses the width of the largest coefficient. The bound has its own width.'];
}

function domainStudy(p,q,j,w){
  const [a,b]=p.graph.fields.edges[j], fixed=new Map(q.fixed||[]);
  const domain=i=>q.lists?q.lists[i]:fixed.has(i)?[fixed.get(i)]:[0,1,2];
  const left=domain(a),right=domain(b),common=left.filter(x=>right.includes(x));
  const kept=q.graph.fields.edges.some(([u,v])=>a===u&&b===v);
  const shades=['#4b54c6','#c25c19','#007961'];
  const edges=p.graph.fields.edges;
  let body=labelAt(146,17,'Colors at vertex '+b,ink,15);
  body+=edges.length>1&&edges.length<=3?
    studyTabs(387,20,279,edges.length,j,i=>edges[i].join(' — '),'edge'):
    labelAt(387,17,'Edge '+a+' — '+b,ink,15);
  for(let i=0;i<3;i++){
    body+=labelledBox(58,91+50*i,29,29,i,left.includes(i)?shades[i]:pale,left.includes(i)?'white':faint);
    body+=labelledBox(98+50*i,49,29,29,i,right.includes(i)?shades[i]:pale,right.includes(i)?'white':faint);
    for(let k=0;k<3;k++){
      const possible=left.includes(i)&&right.includes(k),chosen=w&&w[a]===i&&w[b]===k;
      body+=labelledBox(98+50*k,91+50*i,44,44,possible?i===k?'×':'✓':'·',
        chosen?teal:!possible?pale:i===k?'#ffebdc':mint,chosen?'white':!possible?faint:i===k?orange:teal,22);
    }
  }
  body+=labelAt(139,228,'Rows · vertex '+a,ink,14);
  body+=lineAt([314,103],[465,103],kept?violet:faint,!kept,false,3);
  for(const [x,v] of [[314,a],[465,b]])body+=dotAt([x,103],v,v,w?shades[w[v]]:violet,null,22);
  body+=labelledBox(390,172,212,37,kept?'Keep edge':'Remove edge',kept?tint:pale,kept?violet:ink,16);
  body+=labelAt(390,214,'Shared colors · '+(common.join(', ')||'none'),ink,14);
  return [plate('Color compatibility and the edge it requires',body),'Test the shared colors',
    kept?'Removing this edge would admit the same color at both ends. Each orange cross shows such a forbidden pair.':
    'The domains have no shared color. Even without the edge, the endpoints must have different colors.',
    'Ticks are allowed pairs. Dots are outside the domains.'+(w?' The dark green cell is the current witness.':'')];
}

function conflictStudy(p,q,pairs,j,w){
  const [a,b]=pairs[j],left=p.sets[a],right=p.sets[b];
  const shared=left.filter(x=>right.includes(x)),n=p.sets.length;
  const pos=i=>[393+80*Math.sin(2*Math.PI*i/n),106-80*Math.cos(2*Math.PI*i/n)];
  let body=labelAt(127,19,'Indexed choices',ink,15);
  for(const [i,y] of [[a,65],[b,127]]){
    body+=labelAt(29,y,'S'+subNum(i),w?.[i]?teal:ink,16);
    p.sets[i].forEach((v,k)=>{
      const overlap=shared.includes(v);
      body+=labelledBox(79+60*k,y,49,39,v,overlap?tint:pale,overlap?violet:ink,17);
    });
  }
  body+=labelledBox(129,174,218,33,shared.length?'Shared · '+shared.join(', '):'Disjoint',shared.length?tint:mint,shared.length?violet:teal,16);
  const tabs=pairs.length>1&&pairs.length<=6;
  if(tabs)body+=studyTabs(270,226,500,pairs.length,j,i=>pairs[i].join(' · '),'pair');
  const links=new Set(q.graph.fields.edges.map(([u,v])=>linkKey(u,v)));
  pairs.forEach(([u,v],k)=>{
    const on=links.has(linkKey(u,v));
    if(on&&k!==j)body+=lineAt(pos(u),pos(v),faint);
  });
  body+=lineAt(pos(a),pos(b),violet,!links.has(linkKey(a,b)),false,4);
  for(let i=0;i<n;i++){
    const [x,y]=pos(i);
    if(i===a||i===b)body+='<circle cx="'+x+'" cy="'+y+'" r="23" stroke="'+violet+'" fill="white" stroke-width="2"/>';
    body+=dotAt([x,y],i,i,w?.[i]?teal:null,null,17);
  }
  return [plate('Two indexed sets and their conflict graph',body),shared.length?'A shared position forces an edge':'Both choices can coexist',
    'Each choice becomes one vertex. An edge forbids taking both endpoints, exactly when the two sets overlap. Test every pair before imposing the size bound.',
    (tabs?'Select a pair below the graph. ':'')+'Rings mark the two choices under inspection. '+(shared.length?'The solid edge forbids taking both.':'The dashed line marks a missing edge.')+(w?' Green vertices are selected.':'')];
}

// A study is tied to one immutable trace edge. Readers get the witness on
// each side of that edge, including the selected decision extension.
function familyParts(key,before,after,add){
  const a=before.object,b=after.object,p=a.fields,q=b.fields;
  const from=before.relation,to=after.relation;
  tourParts(key,before,after,add);
  if(key.startsWith('AT-min-B05-')&&p.nvars<=9999&&p.clauses.length<=512)
    add('records','Triple positions',p.clauses.length,(j,x,w)=>tripleRecord(p,q,j,w));
  if(key==='AT-min-GM02'||key==='AT-min-GM03'&&p.lists.every(row=>row.length)){
    const g=p.graph.fields;
    if(g.nvertices<=99&&g.edges.length<=180)add('domains','Color pairs',g.edges.length,(j,x,w)=>domainStudy(p,q,j,w));
  }
  const scaleRow=scaleData(key,p,q);
  if(scaleRow)add('scaling','Common divisor',1,(j,x,w)=>scaleStudy(scaleRow,w));
  if(key==='SM01'&&p.sets.length<=8&&p.universe<100&&p.sets.every(row=>row.length===3)){
    const pairs=p.sets.flatMap((_,i)=>p.sets.slice(i+1).map((_,k)=>[i,i+1+k]));
    add('overlap','Conflict pairs',pairs.length,(j,x,w)=>conflictStudy(p,q,pairs,j,w));
  }
  if(key==='K25-dhc-uhp'&&p.nvertices>=2)add('seam','Cut the triple',1,(j,x,w)=>seamStudy(p.nvertices,w));
  if(key.startsWith('GM01-'))add('pin','Fixed palette',q.fixed.length,(j,x,w)=>pinStudy(q,j,w,null));
  if(key==='GM02')add('pin','Singleton list',p.fixed.length,(j,x)=>pinStudy(p,j,x,q));
  if(key==='C05')add('product','Binary product',p.quadratic.length,(j,x,w)=>productStudy(p,q,j,w));
  if(a.model==='GraphDeletion'||b.model==='GraphDeletion'){
    const left=a.model==='GraphDeletion', f=left?p:q, cycles=shortCycles(f);
    add('deletion','Cycle deletion',cycles.length,(j,x,w)=>deletionStudy(f,cycles[j],left?x:w));
  }
  if(b.model==='CNF'&&q.clauses.length<=1600&&q.nvars<=9999){
    const gates=findOrBlocks(q);
    add('cnf-or','OR in CNF',gates.length,(j,x,w)=>cnfBlock(q,gates[j],w));
    const binary=q.clauses.flatMap((c,j)=>c.length===2&&Math.abs(c[0])!==Math.abs(c[1])?[j]:[]);
    add('implication','Implication arcs',binary.length,(j,x,w)=>implicationStudy(q,binary[j],w));
  }
  if(key.startsWith('B01-')&&p.nvars===q.nvars&&p.nvars<=9999){
    add('expand','Triple clauses',p.clauses.length,(j,x)=>expandTriple(p,q,j,x));
  }
  if(/^B0[23]-/.test(key)&&b.model==='TripleFormula'&&q.nvars<=9999){
    const nae=q.kind.includes('nae'), gates=tripleBlocks(p,q,nae);
    add('triple-or',nae?'NAE gate':'Exactly-one gate',gates.length,(j,x,w)=>tripleOr(q,gates[j],nae,w));
  }
  if(a.model==='BinaryILP'||b.model==='BinaryILP'){
    const left=a.model==='BinaryILP', rows=ilpRows(left?p:q);
    add('inequality','Weighted inequality',rows.length,(j,x,w)=>inequalityStudy(rows[j],left?x:w,from,to));
  }
  if(a.model==='FiniteCSP'||b.model==='FiniteCSP'){
    const left=b.model!=='FiniteCSP', f=left?p:q;
    const tables=f.tables.flatMap(([scope,rows],j)=>scope.length>0&&scope.length<=4&&rows.length>0&&
      scope.every(v=>v<10000&&f.domains[v].length<=5&&f.domains[v].every(c=>String(c).length<=7))&&
      (scope.length===2||rows.length<=6)?[j]:[]);
    add('allowed','Allowed tuples',tables.length,(j,x,w)=>allowedStudy(f,tables[j],left?x:w,from,to));
  }
  if(isMatching(a)||isMatching(b)){
    const left=isMatching(a), match=left?p:q;
    if(smallMatching(match))add('matching','Triple matching',match.triples.length,
      (j,x,w)=>matchingStudy(match,j,left?x:w,left?b:a));
  }
  if(setModels.has(a.model)||setModels.has(b.model)){
    if(key.startsWith('AT-min-')&&setModels.has(b.model)){
      const table=setComparison(key,a,b);
      if(table)add('requirements','Set requirements',table.rows.length,(j,x,w)=>setStudy(table,j,w));
    }
    const left=setModels.has(a.model), sets=left?a:b, f=sets.fields;
    if(smallSets(f))add('incidence','Set membership',f.kind==='hitting-set'?f.sets.length:f.universe,
      (j,x,w)=>incidenceStudy(sets,j,left?x:w,left?b:a));
  }
  if(key.startsWith('V01-')&&p.graph.fields.nvertices>=2&&p.graph.fields.nvertices<=8)
    add('dual','Subset duality',1,(j,x,w)=>dualPicture(p,q,x,w));
  if(key.startsWith('K25-dom-')&&b.model==='DominatingSet')
    add('diamond','Domination diamond',p.nvars,(j,x,w)=>diamondStudy(p,q,w,j));
  if(key==='S01'&&q.graph.fields.nvertices<=180){
    const cliques=clauseCliques(p,q);
    add('clause-clique','Clause clique',cliques.length,(j,x,w)=>cliqueStudy(cliques[j],w));
    add('tuple','Tuple conflicts',q.graph.fields.nvertices-2*p.nvars,(j,x,w)=>tupleStudy(p,q,j,w));
  }
}
