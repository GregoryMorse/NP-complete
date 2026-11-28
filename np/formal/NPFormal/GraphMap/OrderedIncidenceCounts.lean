import NPFormal.GraphMap.OrderedArcCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OrderedIncidenceCounts
open FiniteDomainTables OrderedArcCounts TableIncidence

def sigmaEnumeration {A : Type} {B : A → Type} (indices : Enumeration A)
    (entries : (i : A) → Enumeration (B i)) : Enumeration (Sigma B) where
  values := indices.values.flatMap (fun i => (entries i).values.map (Sigma.mk i))
  nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      exact (entries i).nodup.map _ (fun _ _ ne e => ne (eq_of_heq (Sigma.mk.inj e).2))
    · apply indices.nodup.imp
      intro i j ne a ain b bin e
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ain
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp bin
      exact ne (congrArg Sigma.fst e)
  complete a := List.mem_flatMap.mpr ⟨a.1,indices.complete _,
    List.mem_map.mpr ⟨a.2,(entries a.1).complete _,rfl⟩⟩

theorem sigma_length {A : Type} {B : A → Type} (indices : Enumeration A)
    (entries : (i : A) → Enumeration (B i)) :
    (sigmaEnumeration indices entries).values.length=
      (indices.values.map (fun i => (entries i).values.length)).sum := by
  change (indices.values.flatMap (fun i => (entries i).values.map (Sigma.mk i))).length=_
  induction indices.values with
  | nil => rfl
  | cons i xs ih => simp [List.flatMap_cons,ih]

def image {A B : Type} (e : Enumeration A) (f : A → B)
    (injective : ∀ a b,f a=f b → a=b) (onto : ∀ b,∃ a,f a=b) : Enumeration B :=
  ⟨e.values.map f,e.nodup.map f (fun a b ne eq => ne (injective a b eq)),fun b => by
    obtain ⟨a,ha⟩ := onto b
    exact List.mem_map.mpr ⟨a,e.complete _,ha⟩⟩

abbrev Column (p : Instance) := Σ t : Fin p.tables.length, Fin (p.tables.get t).scope.length

def colVar (p : Instance) (c : Column p) : Fin p.n := ((p.tables.get c.1).scope.get c.2)

theorem column_injective (p : Instance) (norm : HiddenTableLayout.Normalized p) (a b : Column p)
    (t : a.1=b.1) (v : colVar p a=colVar p b) : a=b := by
  obtain ⟨ta,ca⟩ := a
  obtain ⟨tb,cb⟩ := b
  change ta=tb at t
  subst tb
  have scope := (norm (p.tables.get ta) (List.get_mem _ _)).1
  have pos := scope.eq_of_getElem_eq ca.isLt cb.isLt v
  cases Fin.ext pos
  rfl

abbrev NeededLinks (p : Instance) := Link (TypedIncidence.patternLinks (needed p))

def patternLink (p : Instance) (c : Column p) : NeededLinks p :=
  ⟨(⟨variableId p (colVar p c),()⟩,⟨tableId p c.1,()⟩),
    ⟨colVar p c,c.1,rfl,rfl,List.get_mem _ _⟩⟩

theorem pattern_injective (p : Instance) (norm : HiddenTableLayout.Normalized p)
    (a b : Column p) (equal : patternLink p a=patternLink p b) : a=b :=
  column_injective p norm a b
    (table_injective p (congrArg (fun x => x.val.2.1) equal))
    (variable_injective p (congrArg (fun x => x.val.1.1) equal))

theorem pattern_onto (p : Instance) (link : NeededLinks p) :
    ∃ c,patternLink p c=link := by
  rcases link with ⟨⟨⟨i,⟨⟩⟩,⟨j,⟨⟩⟩⟩,⟨v,t,iv,jt,inScope⟩⟩
  change i=variableId p v at iv
  change j=tableId p t at jt
  subst i j
  obtain ⟨c,location⟩ := List.mem_iff_get.mp inScope
  refine ⟨⟨t,c⟩,Subtype.ext ?_⟩
  change ((⟨variableId p ((p.tables.get t).scope.get c),()⟩,⟨tableId p t,()⟩) :
    Candidates (fun _ : Fin (order p) => Unit) × Candidates (fun _ : Fin (order p) => Unit))=_
  rw [location]

def patternLinks (p : Instance) (norm : HiddenTableLayout.Normalized p) : Enumeration (NeededLinks p) :=
  image (sigmaEnumeration (finEnumeration p.tables.length) (fun t => finEnumeration (p.tables.get t).scope.length))
    (patternLink p) (pattern_injective p norm) (pattern_onto p)

theorem pattern_count (p : Instance) (norm : HiddenTableLayout.Normalized p) :
    (patternLinks p norm).values.length=(p.tables.map (fun t => t.scope.length)).sum := by
  rw [patternLinks,image,List.length_map,sigma_length]
  simp only [finEnumeration,List.length_finRange]
  rw [List.finRange,List.map_ofFn]
  change (List.ofFn ((fun t : Table p.n => t.scope.length) ∘ p.tables.get)).sum=_
  have read : List.ofFn p.tables.get=p.tables := List.ofFn_getElem
  rw [← List.map_ofFn,read]

abbrev Cell (p : Instance) := Σ t : Fin p.tables.length,
    Fin (p.tables.get t).scope.length × Fin (p.tables.get t).tuples.length

def putVariable (p : Instance) (v : Fin p.n) (value : variableType p v) : labelType p (variableId p v) :=
  cast (SplitProduct.left_type (variableType p) (tableType p) v).symm value

def putTable (p : Instance) (t : Fin p.tables.length) (row : tableType p t) : labelType p (tableId p t) :=
  cast (SplitProduct.right_type (variableType p) (tableType p) t).symm row

theorem cast_inverse {A B : Type} (e : A=B) (x : B) : cast e (cast e.symm x)=x := by
  cases e
  rfl

theorem read_put_var (p : Instance) (v : Fin p.n) (x : variableType p v) :
    readVariable p v (putVariable p v x)=x := by
  exact cast_inverse (SplitProduct.left_type (variableType p) (tableType p) v) x

theorem read_put_tab (p : Instance) (t : Fin p.tables.length) (x : tableType p t) :
    readTable p t (putTable p t x)=x := by
  exact cast_inverse (SplitProduct.right_type (variableType p) (tableType p) t) x

theorem var_injective (p : Instance) (v : Fin p.n) (a b : labelType p (variableId p v))
    (eq : readVariable p v a=readVariable p v b) : a=b := by
  let e := SplitProduct.left_type (variableType p) (tableType p) v
  exact (cast_inverse e.symm a).symm.trans ((congrArg (cast e.symm) eq).trans (cast_inverse e.symm b))

theorem tab_injective (p : Instance) (t : Fin p.tables.length) (a b : labelType p (tableId p t))
    (eq : readTable p t a=readTable p t b) : a=b := by
  let e := SplitProduct.right_type (variableType p) (tableType p) t
  exact (cast_inverse e.symm a).symm.trans ((congrArg (cast e.symm) eq).trans (cast_inverse e.symm b))

def rowCode (p : Instance) (typed : TableLabels.WellTyped p) (cell : Cell p) :
    variableType p ((p.tables.get cell.1).scope.get cell.2.1) :=
  let table := p.tables.get cell.1
  let legal := typed table (List.get_mem _ _) (table.tuples.get cell.2.2) (List.get_mem _ _)
  TableLabels.rowIndices p table (table.tuples.get cell.2.2) legal cell.2.1

theorem code_match (p : Instance) (typed : TableLabels.WellTyped p) (cell : Cell p) :
    ((p.tables.get cell.1).tuples.get cell.2.2)[cell.2.1.val]? =
      some ((p.domain ((p.tables.get cell.1).scope.get cell.2.1)).get (rowCode p typed cell)) := by
  let t := p.tables.get cell.1
  let r := t.tuples.get cell.2.2
  have fit := (typed t (List.get_mem _ _) r (List.get_mem _ _)).shape
  have index : cell.2.1.val<r.length := fit.symm ▸ cell.2.1.isLt
  rw [List.getElem?_eq_getElem index]
  exact congrArg some (List.getElem_idxOf (rowCode p typed cell).isLt).symm

def hostLink (p : Instance) (norm : HiddenTableLayout.Normalized p) (typed : TableLabels.WellTyped p)
    (cell : Cell p) : Link (links p) := by
  let t := cell.1
  let c := cell.2.1
  let r := cell.2.2
  let v := (p.tables.get t).scope.get c
  refine ⟨(⟨variableId p v,putVariable p v (rowCode p typed cell)⟩,⟨tableId p t,putTable p t r⟩),
    ⟨v,t,rfl,rfl,List.get_mem _ _,?_⟩⟩
  intro j matched
  have unique : j=c := by
    apply Fin.ext
    exact ((norm (p.tables.get t) (List.get_mem _ _)).1).eq_of_getElem_eq j.isLt c.isLt matched
  subst j
  change ((p.domain v).get (readVariable p v (putVariable p v (rowCode p typed cell))),
    (readTable p t (putTable p t r)).val) ∈ _
  have domain : readVariable p v (putVariable p v (rowCode p typed cell))=rowCode p typed cell :=
    read_put_var p v _
  have row : readTable p t (putTable p t r)=r := read_put_tab p t r
  exact (HiddenTableCodec.coordinate (p.tables.get t) c (readTable p t (putTable p t r)) _).mpr
    (by simpa only [domain,row] using code_match p typed cell)

theorem host_injective (p : Instance) (norm : HiddenTableLayout.Normalized p) (typed : TableLabels.WellTyped p)
    (a b : Cell p) (equal : hostLink p norm typed a=hostLink p norm typed b) : a=b := by
  obtain ⟨ta,ca,ra⟩ := a
  obtain ⟨tb,cb,rb⟩ := b
  have tables : ta=tb := table_injective p (congrArg (fun x => x.val.2.1) equal)
  subst tb
  have columns : ca=cb := by
    apply Fin.ext
    have same : (p.tables.get ta).scope.get ca=(p.tables.get ta).scope.get cb :=
      variable_injective p (congrArg (fun x => x.val.1.1) equal)
    exact ((norm (p.tables.get ta) (List.get_mem _ _)).1).eq_of_getElem_eq ca.isLt cb.isLt same
  subst cb
  have host := congrArg (fun x => x.val.2) equal
  change (⟨tableId p ta,putTable p ta ra⟩ : Candidates (labelType p))=⟨tableId p ta,putTable p ta rb⟩ at host
  have ranks := congrArg (readTable p ta) (eq_of_heq (Sigma.mk.inj host).2)
  have same : ra=rb := (read_put_tab p ta ra).symm.trans (ranks.trans (read_put_tab p ta rb))
  subst rb
  rfl

theorem host_onto (p : Instance) (norm : HiddenTableLayout.Normalized p) (typed : TableLabels.WellTyped p)
    (edge : Link (links p)) : ∃ c,hostLink p norm typed c=edge := by
  rcases edge with ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,⟨v,t,iv,jt,scope,valid⟩⟩
  dsimp only at iv jt
  subst i j
  obtain ⟨c,col⟩ := List.mem_iff_get.mp scope
  let r := readTable p t b
  have included := valid c col
  let w : Cell p := ⟨t,c,r⟩
  refine ⟨w,Subtype.ext (Prod.ext ?_ ?_)⟩
  · subst v
    have values := (HiddenTableCodec.coordinate _ _ _ _).mp included
    have computed := code_match p typed w
    let v := (p.tables.get t).scope.get c
    have label : (p.domain v).get (rowCode p typed w) = (p.domain v).get (readVariable p v a) :=
      Option.some.inj (computed.symm.trans values)
    change (⟨variableId p v,putVariable p v (rowCode p typed w)⟩ : Candidates (labelType p))=
      ⟨variableId p v,a⟩
    apply congrArg (Sigma.mk (variableId p v))
    apply var_injective
    rw [read_put_var]
    apply Fin.ext
    exact (p.domain_unique v).eq_of_getElem_eq (rowCode p typed w).isLt (readVariable p v a).isLt label
  · change (⟨tableId p t,putTable p t r⟩ : Candidates (labelType p))=⟨tableId p t,b⟩
    apply congrArg (Sigma.mk (tableId p t))
    apply tab_injective
    exact read_put_tab _ _ _

def hostLinks (p : Instance) (norm : HiddenTableLayout.Normalized p) (typed : TableLabels.WellTyped p) :
    Enumeration (Link (links p)) :=
  let cells := sigmaEnumeration (finEnumeration p.tables.length) (fun t =>
    (finEnumeration (p.tables.get t).scope.length).product (finEnumeration (p.tables.get t).tuples.length))
  image cells (hostLink p norm typed) (host_injective p norm typed) (host_onto p norm typed)

theorem host_count (p : Instance) (norm : HiddenTableLayout.Normalized p) (typed : TableLabels.WellTyped p) :
    (hostLinks p norm typed).values.length=
      (p.tables.map (fun t => t.scope.length*t.tuples.length)).sum := by
  rw [hostLinks,image,List.length_map,sigma_length]
  simp only [Enumeration.product_length,finEnumeration,List.length_finRange]
  rw [List.finRange,List.map_ofFn]
  change (List.ofFn ((fun t : Table p.n => t.scope.length*t.tuples.length) ∘ p.tables.get)).sum=_
  have read : List.ofFn p.tables.get=p.tables := List.ofFn_getElem
  rw [← List.map_ofFn,read]

end NPFormal.OrderedIncidenceCounts
