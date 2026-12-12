import PartitionBinaryWidth
import DeletionConstantCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionBinaryCNF
open CliquePartitionWords PartitionPrefix PartitionBinaryPlan

structure Encoding (p : CliquePartitionWords.Instance) (narrow : Bool) where
  target : CNF
  witnesses : WitnessEquiv (Solutions problem p) (Solutions satProblem target)
  width : narrow=true → ∀ r∈target.clauses,r.length≤3

def constant (p : CliquePartitionWords.Instance) (narrow verdict : Bool)
    (codec : WitnessEquiv (Solutions problem p) (Solutions satProblem (DeletionConstantCNF.output verdict))) :
    Encoding p narrow :=
  ⟨DeletionConstantCNF.output verdict,codec,fun _ => (DeletionConstantCNF.narrowed verdict).property⟩

def reject (p : CliquePartitionWords.Instance) (narrow : Bool) (impossible : Solutions problem p → False) :
    Encoding p narrow :=
  constant p narrow false (FiniteResolution.empty impossible DeletionConstantCNF.rejects)

def accept (p : CliquePartitionWords.Instance) (narrow : Bool) (word : Solutions problem p)
    (unique : ∀ w,w=word) : Encoding p narrow :=
  constant p narrow true (FiniteResolution.singleton word unique DeletionConstantCNF.singleton
    DeletionConstantCNF.singleton_unique)

abbrev cap (p : CliquePartitionWords.Instance) : Nat := min p.graph.n p.bound.toNat

theorem empty_compatible (p : CliquePartitionWords.Instance) (empty : p.graph.n=0) (w : Word p.graph.n) :
    Compatible p.graph w := fun a => False.elim (by have fit := a.isLt; omega)

def emptyGraphCase (p : CliquePartitionWords.Instance) (narrow : Bool) (sign : 0≤p.bound) (empty : p.graph.n=0) :
    Encoding p narrow := by
  let word : Solutions problem p :=
    ⟨fun _ => 0,sign,fun i => False.elim (by have fit := i.isLt; omega),
      fun i => False.elim (by have fit := i.isLt; omega),empty_compatible p empty _⟩
  refine accept p narrow word (fun w => Subtype.ext (funext fun i => ?_))
  have fit := i.isLt
  omega

theorem cap_zero_rejects (p : CliquePartitionWords.Instance) (nonempty : p.graph.n≠0) (zero : cap p=0)
    (w : Solutions problem p) : False := by
  have h := (cap_iff w.val w.property.2.2.1 _).mpr w.property.2.1
  change Bounded w.val (cap p) at h
  rw [zero] at h
  exact Nat.not_lt_zero _ (h ⟨0,by omega⟩)

theorem all_edge (g : SymmetricGraphs.Instance) (none : nonedges g=[]) (i j : Fin g.n) (prior : i.val<j.val) :
    g.adjacent i j=true := by
  cases edge : g.adjacent i j
  · have member := (mem_nonedges g i j).mpr ⟨prior,edge⟩
    rw [none] at member
    cases member
  · rfl

theorem all_zero (p : CliquePartitionWords.Instance) (one : cap p=1) (w : Solutions problem p) :
    w.val=fun _ => 0 := by
  have h := (cap_iff w.val w.property.2.2.1 _).mpr w.property.2.1
  change Bounded w.val (cap p) at h
  rw [one] at h
  funext i
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h i))

def oneBlock (p : CliquePartitionWords.Instance) (narrow : Bool) (sign : 0≤p.bound) (one : cap p=1) :
    Encoding p narrow :=
  if all : nonedges p.graph=[] then
    let word : Solutions problem p := ⟨fun _ => 0,sign,fun _ => by
      have fit : cap p≤p.bound.toNat := Nat.min_le_right _ _
      change 0<p.bound.toNat
      omega, fun _ _ h => False.elim (Nat.not_lt_zero _ h),
      fun i j prior _ => all_edge p.graph all i j prior⟩
    accept p narrow word (fun w => Subtype.ext (all_zero p one w))
  else
    reject p narrow (fun w => all (List.eq_nil_iff_forall_not_mem.mpr (fun ⟨i,j⟩ member => by
      obtain ⟨prior,miss⟩ := (mem_nonedges p.graph i j).mp member
      have same : w.val i=w.val j := by rw [all_zero p one w]
      rw [w.property.2.2.2 i j prior same] at miss
      contradiction)))

def edges (g : SymmetricGraphs.Instance) : List (Fin g.n × Fin g.n) :=
  ((List.finRange g.n).flatMap (fun i => (List.finRange g.n).map (fun j => (i,j)))).filter
    (fun p => decide (p.1.val<p.2.val) && g.adjacent p.1 p.2)

theorem mem_edges (g : SymmetricGraphs.Instance) (a b : Fin g.n) :
    (a,b)∈edges g ↔ a.val<b.val ∧ g.adjacent a b=true := by
  simp [edges,List.mem_flatMap,List.mem_map]

theorem edgeless_growth {n : Nat} : Growth (fun i : Fin n => i.val) := by
  intro i label prior
  exact ⟨⟨label,Nat.lt_trans prior i.isLt⟩,prior,rfl⟩

theorem edgeless_unique (p : CliquePartitionWords.Instance) (empty : edges p.graph=[]) (w : Solutions problem p) :
    w.val=fun i => i.val := by
  apply growth_unique w.property.2.2.1 edgeless_growth
  intro i j prior
  constructor
  · intro same
    have member := (mem_edges p.graph i j).mpr ⟨prior,w.property.2.2.2 i j prior same⟩
    rw [empty] at member
    cases member
  · exact fun same => False.elim ((Nat.ne_of_lt prior) same)

def edgelessCase (p : CliquePartitionWords.Instance) (narrow : Bool) (sign : 0≤p.bound) (empty : edges p.graph=[]) :
    Encoding p narrow :=
  if enough : cap p=p.graph.n then
    let word : Solutions problem p := ⟨fun i => i.val, sign,fun i => Nat.lt_of_lt_of_le i.isLt
      (enough ▸ Nat.min_le_right _ _),edgeless_growth,
      fun i j prior same => False.elim ((Nat.ne_of_lt prior) same)⟩
    accept p narrow word (fun w => Subtype.ext (edgeless_unique p empty w))
  else
    reject p narrow (fun w => by
      have below : cap p<p.graph.n := Nat.lt_of_le_of_ne (Nat.min_le_left _ _) enough
      have fit := (cap_iff w.val w.property.2.2.1 _).mpr w.property.2.1
      change Bounded w.val (cap p) at fit
      rw [edgeless_unique p empty w] at fit
      exact Nat.lt_irrefl _ (fit ⟨cap p,below⟩))

def cube (n : Nat) : CNF := ⟨n,[]⟩

def cubeWitnesses (n : Nat) : WitnessEquiv (Fin n → Bool) (Solutions satProblem (cube n)) where
  encode w := ⟨w,fun i => Fin.elim0 i⟩
  decode w := w.val
  decode_encode _ := rfl
  encode_decode _ := rfl

def tailIndex {n : Nat} (i : Fin (n-1)) : Fin n :=
  ⟨i.val+1,by have fit := i.isLt; omega⟩

def bitLabel {n : Nat} (bits : Fin (n-1) → Bool) (i : Fin n) : Nat :=
  if h : i.val=0 then 0 else (bits ⟨i.val-1,by have fit := i.isLt; omega⟩).toNat

theorem bitLabel_bound {n : Nat} (bits : Fin (n-1) → Bool) (i : Fin n) : bitLabel bits i<2 := by
  unfold bitLabel
  split
  · decide
  · rename_i nz
    cases bits ⟨i.val-1,by have := i.isLt; omega⟩ <;> decide

def twoCodec (p : CliquePartitionWords.Instance) (sign : 0≤p.bound) (two : cap p=2)
    (complete : nonedges p.graph=[]) : WitnessEquiv (Solutions problem p) (Fin (p.graph.n-1) → Bool) where
  encode w := fun i => decide (w.val (tailIndex i)=1)
  decode bits := ⟨bitLabel bits,sign,fun i => by
    have fit : cap p≤p.bound.toNat := Nat.min_le_right _ _
    have label := bitLabel_bound bits i
    omega,fun i c less => by
      have small := bitLabel_bound bits i
      have index : 0<i.val := by
        apply Nat.pos_of_ne_zero
        intro zero
        simp [bitLabel,zero] at less
      have czero : c=0 := by omega
      exact ⟨⟨0,Nat.lt_trans index i.isLt⟩,index,by simp [bitLabel,czero]⟩,
    fun i j prior _ => all_edge p.graph complete i j prior⟩
  decode_encode w := by
    apply Subtype.ext
    funext i
    have bound := (cap_iff w.val w.property.2.2.1 _).mpr w.property.2.1
    change Bounded w.val (cap p) at bound
    rw [two] at bound
    change bitLabel (fun j => decide (w.val (tailIndex j)=1)) i=w.val i
    by_cases zero : i.val=0
    · have h := growth_label w.val w.property.2.2.1 i
      simp [bitLabel,zero]
      omega
    · rw [bitLabel,dite_eq_right zero]
      have back : tailIndex (⟨i.val-1,by have := i.isLt; omega⟩ : Fin (p.graph.n-1))=i := by
        apply Fin.ext
        change i.val-1+1=i.val
        omega
      rw [back]
      have h := bound i
      by_cases last : w.val i=1 <;> simp [last] <;> omega
  encode_decode b := by
    funext i
    change decide (bitLabel b (tailIndex i)=1)=b i
    have h : (tailIndex i).val≠0 := by simp [tailIndex]
    rw [bitLabel,dite_eq_right h]
    have back : (⟨(tailIndex i).val-1,by have fit := i.isLt; simp [tailIndex]⟩ : Fin (p.graph.n-1))=i := by
      apply Fin.ext
      simp [tailIndex]
    rw [back]
    cases b i <;> rfl

def twoBlocks (p : CliquePartitionWords.Instance) (narrow : Bool) (sign : 0≤p.bound) (two : cap p=2)
    (complete : nonedges p.graph=[]) : Encoding p narrow :=
  ⟨cube (p.graph.n-1),(twoCodec p sign two complete).trans (cubeWitnesses _),
    fun _ _ h => False.elim (List.not_mem_nil h)⟩

def live (p : CliquePartitionWords.Instance) (narrow : Bool) (sign : 0≤p.bound)
    (positive : 0<cap p) : Encoding p narrow := by
  let s := (compile p (cap p) positive narrow).state
  let codec := (rawCodec p (cap p) sign rfl).trans
    (((WitnessEquiv.refl _).restrict _ _ (fun w => (PartitionBinaryPlan.valid p _ positive narrow w).symm)).trans
      (MemoizedPrograms.cachedWitnesses s.script))
  refine ⟨GuardedPrograms.output s.script,codec,?_⟩
  intro small row member
  subst narrow
  have fit := (ClauseCosts.width_le _ _).mp (PartitionBinaryWidth.compile_small p _ positive)
  obtain ⟨before,seen,rfl⟩ := List.mem_map.mp member
  change (before.map (fun l => (⟨l.var,l.positive⟩ : Literal s.N))).length≤3
  rw [List.length_map]
  exact fit before seen

def build (p : CliquePartitionWords.Instance) (narrow : Bool) : Encoding p narrow :=
  if sign : p.bound<0 then reject p narrow (negative_empty p sign)
  else
    let nonnegative := Int.le_of_not_gt sign
    if empty : p.graph.n=0 then emptyGraphCase p narrow nonnegative empty
    else if zero : cap p=0 then reject p narrow (cap_zero_rejects p empty zero)
    else if one : cap p=1 then oneBlock p narrow nonnegative one
    else if none : edges p.graph=[] then edgelessCase p narrow nonnegative none
    else if two : cap p=2 ∧ nonedges p.graph=[] then twoBlocks p narrow nonnegative two.1 two.2
    else live p narrow nonnegative (Nat.pos_of_ne_zero zero)

def sat : ParsimoniousReduction problem satProblem where
  map p := (build p false).target
  witnesses p := (build p false).witnesses

def three : ParsimoniousReduction problem NumericRoutes.threeSatProblem where
  map p := ⟨(build p true).target,(build p true).width rfl⟩
  witnesses p := (build p true).witnesses

theorem emitted_parameters (p : CliquePartitionWords.Instance) (k : Nat) (positive : 0<k) (narrow : Bool) :
    let s := (compile p k positive narrow).state
    let f := GuardedPrograms.output s.script
    let program := GuardedPrograms.program s.script
    let guards := GuardedPrograms.guards s.script
    f.n=s.N ∧ f.clauses.length=program.clauseCost+guards.length ∧
      (f.clauses.map List.length).sum=program.occurrenceCost+(guards.map List.length).sum ∧
      ClauseCosts.width f.clauses=ClauseCosts.width (GuardedPrograms.rows s.script) := by
  let s := (compile p k positive narrow).state
  have lengths : ((GuardedPrograms.output s.script).clauses.map List.length)=
      (GuardedPrograms.rows s.script).map List.length := by
    simp [GuardedPrograms.output,FiniteCNF.formula,List.map_map,Function.comp_def]
  have sizes := GuardedPrograms.parameters s.script
  refine ⟨rfl,?_,?_,?_⟩
  · have eq := congrArg List.length lengths
    simp only [List.length_map] at eq
    exact eq.trans sizes.1
  · exact (congrArg List.sum lengths).trans sizes.2
  · exact congrArg (List.foldr max 0) lengths

end NPFormal.PartitionBinaryCNF
