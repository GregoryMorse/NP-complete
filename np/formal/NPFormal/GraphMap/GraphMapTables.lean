import NPFormal.GraphMap.GraphMapData
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapTables
open GraphMapData GraphMapRelations FiniteDomainTables

abbrev PairAt (p : GraphMapData.Instance) := Fin p.sources × Fin p.sources

def includePair (mode : Mode) (p : GraphMapData.Instance) (e : PairAt p) : Bool :=
  decide (mode≠.homomorphism) || p.pattern e.1 e.2 || p.pattern e.2 e.1

def requirements (mode : Mode) (p : GraphMapData.Instance) (e : PairAt p) (a b : Fin p.targets) : Prop :=
  (p.pattern e.1 e.2=true → p.host a b=true) ∧
  (p.pattern e.2 e.1=true → p.host b a=true) ∧
  (mode≠.homomorphism → a≠b) ∧
  (mode=.induced → (p.host a b=true → p.pattern e.1 e.2=true) ∧
                  (p.host b a=true → p.pattern e.2 e.1=true))

def test (mode : Mode) (p : GraphMapData.Instance) (e : PairAt p) (a b : Fin p.targets) : Bool :=
  (!p.pattern e.1 e.2 || p.host a b) &&
  (!p.pattern e.2 e.1 || p.host b a) &&
  (if mode=.homomorphism then true else a != b) &&
  (if mode=.induced then (!p.host a b || p.pattern e.1 e.2) && (!p.host b a || p.pattern e.2 e.1) else true)

theorem test_iff (mode : Mode) (p : GraphMapData.Instance) (e : PairAt p) (a b : Fin p.targets) :
    test mode p e a b=true ↔ requirements mode p e a b := by
  have reflects :
      ((!p.host a b || p.pattern e.1 e.2) && (!p.host b a || p.pattern e.2 e.1))=true ↔
       (p.host a b=true → p.pattern e.1 e.2=true) ∧
       (p.host b a=true → p.pattern e.2 e.1=true) := by
    simp only [Bool.and_eq_true,implies_iff]
  simp only [test,Bool.and_eq_true,implies_iff]
  cases mode <;> simp [requirements,reflects,and_assoc,beq_iff_eq]

theorem omitted (mode : Mode) (p : GraphMapData.Instance) (e : PairAt p)
    (no : includePair mode p e=false) (a b : Fin p.targets) :
    requirements mode p e a b := by
  cases mode <;> simp [includePair] at no
  simp [requirements,no.1,no.2]

def selected (mode : Mode) (p : GraphMapData.Instance) : List (PairAt p) :=
  (PermutationMatrix.pairs p.sources).filter (includePair mode p)

theorem valid_iff (mode : Mode) (p : GraphMapData.Instance) (w : Fin p.sources → Fin p.targets) :
    (GraphMapData.problem mode).valid p w ↔
      ∀ e∈selected mode p,requirements mode p e (w e.1) (w e.2) := by
  constructor
  · rintro ⟨edges,inj,induced⟩ e kept
    have sorted := (PermutationMatrix.mem_pairs p.sources _ _).mp (List.mem_filter.mp kept).1
    have distinct : e.1≠e.2 := fun h => (Nat.ne_of_lt sorted) (congrArg Fin.val h)
    exact ⟨edges _ _,edges _ _,fun modeH same => distinct (inj modeH _ _ same),
      fun modeI => ⟨induced modeI _ _,induced modeI _ _⟩⟩
  · intro holds
    have ordered (a b : Fin p.sources) (lt : a.val<b.val) : requirements mode p (a,b) (w a) (w b) := by
      cases valid : includePair mode p (a,b)
      · exact omitted mode p (a,b) valid _ _
      · exact holds (a,b) (List.mem_filter.mpr ⟨(PermutationMatrix.mem_pairs _ _ _).mpr lt,valid⟩)
    refine ⟨?_,?_,?_⟩
    · intro a b edge
      change p.pattern a b=true at edge
      rcases Nat.lt_trichotomy a.val b.val with lt|eq|gt
      · exact (ordered a b lt).1 edge
      · have same : a=b := Fin.ext eq
        subst b
        exact (Bool.false_ne_true ((p.pattern_simple.1 a).symm.trans edge)).elim
      · exact (ordered b a gt).2.1 edge
    · intro inject a b same
      rcases Nat.lt_trichotomy a.val b.val with lt|eq|gt
      · exact False.elim ((ordered a b lt).2.2.1 inject same)
      · exact Fin.ext eq
      · exact False.elim ((ordered b a gt).2.2.1 inject same.symm)
    · intro induced a b edge
      change p.host (w a) (w b)=true at edge
      rcases Nat.lt_trichotomy a.val b.val with lt|eq|gt
      · exact ((ordered a b lt).2.2.2 induced).1 edge
      · have same : a=b := Fin.ext eq
        subst b
        exact (Bool.false_ne_true ((p.host_simple.1 (w a)).symm.trans edge)).elim
      · exact ((ordered b a gt).2.2.2 induced).2 edge

def row {n : Nat} (a b : Fin n) : List Nat := [a.val,b.val]

def tuples (mode : Mode) (p : GraphMapData.Instance) (e : PairAt p) : List (List Nat) :=
  (List.finRange p.targets).flatMap (fun a =>
    ((List.finRange p.targets).filter (test mode p e a)).map (row a))

theorem row_iff (mode : Mode) (p : GraphMapData.Instance) (e : PairAt p) (a b : Fin p.targets) :
    row a b∈tuples mode p e ↔ requirements mode p e a b := by
  constructor
  · intro h
    obtain ⟨u,_,tail⟩ := List.mem_flatMap.mp h
    obtain ⟨v,pass,equal⟩ := List.mem_map.mp tail
    have same : u.val=a.val ∧ v.val=b.val := by simpa [row] using equal
    have first : u=a := Fin.ext same.1
    have second : v=b := Fin.ext same.2
    subst u v
    exact (test_iff mode p e a b).mp (List.mem_filter.mp pass).2
  · intro pass
    exact List.mem_flatMap.mpr ⟨a,List.mem_finRange a,List.mem_map.mpr
      ⟨b,List.mem_filter.mpr ⟨List.mem_finRange b,(test_iff mode p e a b).mpr pass⟩,rfl⟩⟩

theorem tuples_unique (mode : Mode) (p : GraphMapData.Instance) (e : PairAt p) :
    (tuples mode p e).Nodup := by
  unfold tuples
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro a _
    exact ((List.nodup_finRange p.targets).filter _).map _ (fun u v different equal => by
      have same : u.val=v.val := by simpa [row] using equal
      exact different (Fin.ext same))
  · apply (List.nodup_finRange p.targets).imp
    intro a b different x inA y inB equal
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp inA
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp inB
    have same : a.val=b.val ∧ u.val=v.val := by simpa [row] using equal
    exact different (Fin.ext same.1)

def table (mode : Mode) (p : GraphMapData.Instance) (e : PairAt p) : Table p.sources :=
  ⟨[e.1,e.2],tuples mode p e⟩

def output (mode : Mode) (p : GraphMapData.Instance) : FiniteDomainTables.Instance :=
  ⟨p.sources,fun _ => List.range p.targets,fun _ => List.nodup_range,
    (selected mode p).map (table mode p)⟩

theorem normalized (mode : Mode) (p : GraphMapData.Instance) : HiddenTableLayout.Normalized (output mode p) := by
  intro t included
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp included
  have sorted := (PermutationMatrix.mem_pairs p.sources _ _).mp (List.mem_filter.mp found).1
  have distinct : e.1≠e.2 := fun same => (Nat.ne_of_lt sorted) (congrArg Fin.val same)
  have scope : [e.1,e.2].Nodup := List.nodup_cons.mpr
    ⟨fun h => distinct (List.mem_singleton.mp h),by simp⟩
  refine ⟨scope,tuples_unique mode p e,?_⟩
  intro r present
  obtain ⟨a,_,seen⟩ := List.mem_flatMap.mp present
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp seen
  rfl

theorem typed (mode : Mode) (p : GraphMapData.Instance) :
    TableLabels.WellTyped (output mode p) := by
  intro t included r present
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp included
  obtain ⟨a,_,seen⟩ := List.mem_flatMap.mp present
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp seen
  refine ⟨rfl,?_⟩
  intro i
  change Fin 2 at i
  have bound : i.val<2 := i.isLt
  have cases : i.val=0 ∨ i.val=1 := by omega
  rcases cases with zero|one
  · have same : i=0 := Fin.ext zero
    subst i
    exact List.mem_range.mpr a.isLt
  · have same : i=1 := Fin.ext one
    subst i
    exact List.mem_range.mpr b.isLt

def labels (mode : Mode) (p : GraphMapData.Instance) :
    WitnessEquiv (Fin p.sources → Fin p.targets) {w // InDomains (output mode p) w} where
  encode w := ⟨fun i => (w i).val,fun i => List.mem_range.mpr (w i).isLt⟩
  decode w i := ⟨w.val i,List.mem_range.mp (w.property i)⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem label_valid (mode : Mode) (p : GraphMapData.Instance) (w : Fin p.sources → Fin p.targets) :
    (GraphMapData.problem mode).valid p w ↔ InTables (output mode p) ((labels mode p).encode w).val := by
  rw [valid_iff]
  constructor
  · intro source t there
    obtain ⟨e,selected,rfl⟩ := List.mem_map.mp there
    exact (row_iff mode p e _ _).mpr (source e selected)
  · intro target e selected
    exact (row_iff mode p e _ _).mp (target (table mode p e) (List.mem_map.mpr ⟨e,selected,rfl⟩))

def toBinary (mode : Mode) : ParsimoniousReduction (GraphMapData.problem mode) CSPCNF.binaryProblem where
  map p := ⟨⟨⟨output mode p,normalized mode p⟩,by
    intro t there
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp there
    exact Nat.le_refl 2⟩,typed mode p⟩
  witnesses p :=
    ((labels mode p).restrict ((GraphMapData.problem mode).valid p)
      (fun a => InTables (output mode p) a.val) (label_valid mode p)).trans
      ⟨fun w => ⟨w.val.val,w.val.property,w.property⟩,
        fun w => ⟨⟨w.val,w.property.1⟩,w.property.2⟩,fun _ => rfl,fun _ => rfl⟩

theorem table_shapes (mode : Mode) (p : GraphMapData.Instance) :
    (output mode p).n=p.sources ∧
    ((output mode p).tables.map (fun t => t.scope.length))=List.replicate (selected mode p).length 2 ∧
    ((output mode p).tables.map (fun t => t.tuples.length))=
      (selected mode p).map (fun e => ((List.finRange p.targets).map (fun a =>
        ((List.finRange p.targets).filter (test mode p e a)).length)).sum) := by
  simp [output,table,tuples,List.map_map,Function.comp_def,List.length_flatMap,List.length_map,List.map_const']

end NPFormal.GraphMapTables
