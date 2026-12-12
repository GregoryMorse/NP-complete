import PathVerifierCNF
import NPFormal.FinitePairCounts
import NPFormal.FiniteGraphCounts
import NPFormal.CanonicalColumns
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PathVerifierSizes
open PathVerifierRows PathVerifierCNF PermutationMatrix GadgetSubstitution

structure Size where
  clauses : Nat
  literals : Nat
  helpers : Nat

def add (a b : Size) : Size := ⟨a.clauses+b.clauses,a.literals+b.literals,a.helpers+b.helpers⟩
def scale (s : Size) (n : Nat) : Size := ⟨n*s.clauses,n*s.literals,n*s.helpers⟩
def unit (width : Nat) : Size := ⟨1,width,width-3⟩

def measure {V : Type} (f : Formula V) : Size :=
  ⟨f.length,(f.map List.length).sum,(f.map (fun r => r.length-3)).sum⟩

theorem measure_append {V : Type} (a b : Formula V) : measure (a++b)=add (measure a) (measure b) := by
  simp [measure,add,List.sum_append]

theorem measure_constant {V : Type} (f : Formula V) (w : Nat) (widths : ∀ r∈f,r.length=w) :
    measure f=scale (unit w) f.length := by
  induction f with
  | nil => simp [measure,scale]
  | cons r rs ih =>
    have tail := ih (fun s found => widths s (List.mem_cons_of_mem _ found))
    have front := widths r List.mem_cons_self
    rw [show r::rs=[r]++rs by rfl,measure_append,tail]
    simp [measure,add,scale,unit,front,Nat.add_mul,Nat.succ_mul,Nat.add_comm]

theorem measure_flat {A V : Type} (xs : List A) (emit : A → Formula V) (s : Size)
    (same : ∀ a∈xs,measure (emit a)=s) : measure (xs.flatMap emit)=scale s xs.length := by
  induction xs with
  | nil => simp [measure,scale]
  | cons a xs ih =>
    simp only [List.flatMap_cons,measure_append,same a List.mem_cons_self,
      ih (fun b found => same b (List.mem_cons_of_mem _ found)),List.length_cons]
    simp [add,scale,Nat.succ_mul,Nat.add_comm]

def pairCount (n : Nat) : Nat := n*(n-1)/2

theorem mapped_rows {A V : Type} (xs : List A) (emit : A → List (Signed V)) (k : Nat)
    (width : ∀ a, (emit a).length=k) : measure (xs.map emit)=scale (unit k) xs.length := by
  rw [measure_constant _ k (fun r member => by obtain ⟨a,_,rfl⟩ := List.mem_map.mp member; exact width a),
    List.length_map]

theorem perm_rows (n : Nat) :
    measure (matrixRows n)=scale (add (unit n) (scale (unit 2) (pairCount n))) (2*n) := by
  have one {V : Type} (coord : Fin n → V) :
      measure (oneRows n coord)=add (unit n) (scale (unit 2) (pairCount n)) := by
    unfold oneRows
    rw [show ((List.finRange n).map (fun i => (⟨coord i,true⟩ : Signed V))) :: _ = [_] ++ _ by rfl]
    rw [measure_append,mapped_rows _ _ 2 (fun _ => rfl),FinitePairCounts.pairs_length]
    simp [measure,unit,pairCount]
  rw [matrixRows,measure_append,measure_flat _ _ _ (fun i _ => one (fun j => (j,i))),
    measure_flat _ _ _ (fun i _ => one (fun j => (i,j))),List.length_finRange]
  simp [add,scale,Nat.two_mul,Nat.add_mul]

theorem step_rows {n : Nat} (adj : Fin n → Fin n → Bool) (compact : Bool) :
    measure (stepRows adj compact)=scale (unit 2) ((n-1)*(missing adj compact).length) := by
  rw [stepRows,measure_flat _ _ _ (fun i _ => mapped_rows _ _ 2 (fun _ => rfl)),
    List.length_finRange]
  simp [scale,Nat.mul_assoc]

def orientationCount (g : HamiltonianEncoding.Instance) (compact : Bool) : Nat :=
  if g.directed then 0 else (descending g.n compact).length

theorem orientation_rows (g : HamiltonianEncoding.Instance) (compact : Bool) (large : 2≤g.n) :
    measure (orientationRows g compact large)=scale (unit 2) (orientationCount g compact) := by
  unfold orientationRows orientationCount
  split
  · simp [measure,scale]
  · exact mapped_rows _ _ 2 (fun _ => rfl)

def pins (g : Input) : Nat := if g.endpoints.isSome then 2 else 0

theorem pin_rows (g : Input) : measure (pinRows g.endpoints)=scale (unit 1) (pins g) := by
  cases h : g.endpoints with
  | none => simp [h,pinRows,measure,scale,pins]
  | some p => obtain ⟨s,t⟩ := p; simp [h,pinRows,measure,scale,pins,unit]

def binaryRows (g : Input) (compact : Bool) : Nat :=
  let n := g.graph.n
  2*n*pairCount n+(n-1)*(missing g.graph.adjacent compact).length+orientationCount g.graph compact

theorem row_measure (g : Input) (compact : Bool) (large : 2≤g.graph.n) :
    measure (rows g compact large) =
      ⟨2*g.graph.n+binaryRows g compact+pins g,
        2*g.graph.n*g.graph.n+2*binaryRows g compact+pins g,2*g.graph.n*(g.graph.n-3)⟩ := by
  rw [PathVerifierRows.rows,measure_append,measure_append,measure_append,perm_rows,step_rows,orientation_rows,pin_rows]
  simp only [add,scale,unit,binaryRows,Nat.mul_zero,Nat.sub_eq_zero_of_le (by decide : 2≤3),
    Nat.sub_eq_zero_of_le (by decide : 1≤3),Nat.mul_one,Nat.add_zero,Nat.mul_add,Nat.add_mul]
  congr 1 <;> ac_rfl

theorem length_tape (g : Input) (compact : Bool) (large : 2≤g.graph.n) :
    ((liveCNF g compact large).clauses.map List.length)=(rows g compact large).map List.length := by
  simp [liveCNF,liveRows,FiniteCNF.formula,FiniteCNF.reindex,substitute,List.map_map,Function.comp_def]

theorem live_shape (g : Input) (compact narrow : Bool) (large : 2≤g.graph.n) :
    let n := g.graph.n
    let b := binaryRows g compact
    let a := if narrow then 2*n*(n-3) else 0
    let base := liveCNF g compact large
    let f := if narrow then (TypedCNF.exactPrefix.map base).val else base
    (f.n,f.clauses.length,(f.clauses.map List.length).sum) =
      (n*n+a,2*n+b+pins g+3*a,2*n*n+2*b+pins g+6*a) := by
  let base := liveCNF g compact large
  let fs := rows g compact large
  have layout := length_tape g compact large
  have m : fs.length=2*g.graph.n+binaryRows g compact+pins g := congrArg Size.clauses (row_measure g compact large)
  have l : (fs.map List.length).sum=2*g.graph.n*g.graph.n+2*binaryRows g compact+pins g :=
    congrArg Size.literals (row_measure g compact large)
  have a : (fs.map (fun r => r.length-3)).sum=2*g.graph.n*(g.graph.n-3) :=
    congrArg Size.helpers (row_measure g compact large)
  have same : base.clauses.length=fs.length := by simpa only [List.length_map] using congrArg List.length layout
  have mass : FlatCompiler.literals (PalomarBridge.formula base)=(fs.map List.length).sum := by
    simpa [FlatCompiler.literals,PalomarBridge.formula,List.map_map,Function.comp_def] using congrArg List.sum layout
  have aux : FlatCompiler.auxiliaries (PalomarBridge.formula base)=(fs.map (fun c => c.length-3)).sum := by
    simpa [FlatCompiler.auxiliaries,FlatCompiler.extra,PalomarBridge.formula,List.map_map,Function.comp_def] using
      congrArg (fun w : List Nat => (w.map (fun x => x-3)).sum) layout
  cases narrow
  · change (base.n,base.clauses.length,(base.clauses.map List.length).sum) =
      (g.graph.n*g.graph.n,2*g.graph.n+binaryRows g compact+pins g,
        2*g.graph.n*g.graph.n+2*binaryRows g compact+pins g)
    rw [same,m,(congrArg List.sum layout).trans l]
    rfl
  · let target := (TypedCNF.exactPrefix.map base).val
    change (target.n,target.clauses.length,(target.clauses.map List.length).sum) =
      (g.graph.n*g.graph.n+2*g.graph.n*(g.graph.n-3),
        2*g.graph.n+binaryRows g compact+pins g+3*(2*g.graph.n*(g.graph.n-3)),
        2*g.graph.n*g.graph.n+2*binaryRows g compact+pins g+6*(2*g.graph.n*(g.graph.n-3)))
    rcases TypedCNF.exact_shape base with ⟨vn,cn,ln⟩
    have sourceRows : (PalomarBridge.formula base).length=fs.length := by simpa [PalomarBridge.formula] using same
    apply Prod.ext
    · change target.n=_
      rw [vn,aux,a]
      rfl
    · apply Prod.ext
      · change target.clauses.length=_
        rw [cn,sourceRows,m,aux,a]
      · change (target.clauses.map List.length).sum=_
        rw [ln,mass,l,aux,a]

def cells (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map fun v => (u,v))

theorem sum_const {A : Type} (xs : List A) (k : Nat) : (xs.map (fun _ => k)).sum=xs.length*k := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem cells_length (n : Nat) : (cells n).length=n*n := by
  simp [cells,List.length_flatMap,sum_const]

theorem cells_simple (n : Nat) : (cells n).Nodup := by
  unfold cells
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => (List.nodup_finRange n).map _ (fun _ _ ne eq => ne (congrArg Prod.snd eq)),?_⟩
  apply (List.nodup_finRange n).imp
  intro u v ne a ha b hb eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact ne (congrArg Prod.fst eq)

theorem diagonal_count (n : Nat) : ((cells n).filter (fun e => e.1==e.2)).length=n := by
  have single (v : Fin n) : (((List.finRange n).filter (fun u => v==u))).length=1 := by
    rw [show (fun u : Fin n => v==u)=(fun u => u==v) by
      funext u
      by_cases eq : v=u
      · subst u; rfl
      · rw [beq_eq_false_iff_ne.mpr eq,beq_eq_false_iff_ne.mpr (Ne.symm eq)]]
    rw [List.filter_beq,(List.nodup_finRange n).count_of_mem (List.mem_finRange v)]
    rfl
  simp [cells,List.filter_flatMap,List.filter_map,Function.comp_def,List.length_flatMap,single,sum_const]

theorem partition_count {A : Type} (xs : List A) (p q : A → Bool) :
    (xs.filter p).length=(xs.filter (fun x => p x && q x)).length+
      (xs.filter (fun x => p x && !q x)).length := by
  simpa only [List.filter_filter,Bool.and_comm] using (CanonicalColumns.filter_partition_length q (xs.filter p)).symm

theorem missing_filter {n : Nat} (adj : Fin n → Fin n → Bool) (compact : Bool) :
    missing adj compact=(cells n).filter (fun e => !(adj e.1 e.2) && (!compact || e.1 != e.2)) := by
  simp [missing,cells,List.filter_flatMap,List.filter_map,Function.comp_def]

theorem missing_raw {n : Nat} (adj : Fin n → Fin n → Bool) :
    (missing adj false).length=n*n-((cells n).filter (fun e => adj e.1 e.2)).length := by
  have part := CanonicalColumns.filter_partition_length (fun e : Fin n × Fin n => adj e.1 e.2) (cells n)
  rw [cells_length] at part
  rw [missing_filter]
  simp only [Bool.not_false,Bool.true_or,Bool.and_true]
  omega

theorem missing_savings {n : Nat} (adj : Fin n → Fin n → Bool) (loopless : ∀ u,adj u u=false) :
    (missing adj false).length=(missing adj true).length+n := by
  have part := partition_count (cells n) (fun e => !(adj e.1 e.2)) (fun e => e.1 != e.2)
  have same : (fun e : Fin n × Fin n => !(adj e.1 e.2) && !(e.1 != e.2))=(fun e => e.1==e.2) := by
    funext e
    obtain ⟨u,v⟩ := e
    by_cases h : u=v
    · subst v; simp [loopless]
    · simp [bne,h]
  rw [same,diagonal_count] at part
  simpa [missing_filter] using part

theorem descending_filter (n : Nat) (compact : Bool) :
    descending n compact=(cells n).filter (fun e => if compact then e.2.val<e.1.val else e.2.val≤e.1.val) := by
  simp [descending,cells,List.filter_flatMap,List.filter_map,Function.comp_def]

theorem descending_savings (n : Nat) : (descending n false).length=(descending n true).length+n := by
  have part := partition_count (cells n) (fun e => decide (e.2.val≤e.1.val)) (fun e => e.1 != e.2)
  have lt : (fun e : Fin n × Fin n => (e.2.val≤e.1.val) && e.1 != e.2)=(fun e => decide (e.2.val<e.1.val)) := by
    funext e
    by_cases h : e.1=e.2
    · simp [h]
    · have ne : e.1.val≠e.2.val := fun eq => h (Fin.ext eq)
      by_cases less : e.2.val<e.1.val
      · simp [less,h,Nat.le_of_lt less]
      · have ge : ¬e.2.val≤e.1.val := by omega
        simp [less,ge,h]
  have eq : (fun e : Fin n × Fin n => (e.2.val≤e.1.val) && !(e.1 != e.2))=(fun e => e.1==e.2) := by
    funext e
    by_cases same : e.1=e.2 <;> simp [bne,same]
  rw [lt,eq,diagonal_count] at part
  simpa [descending_filter] using part

theorem descending_count (n : Nat) : (descending n true).length=pairCount n := by
  let forward := PermutationMatrix.pairs n
  let backward := forward.map Prod.swap
  have forward_simple : forward.Nodup := by
    have same : forward=(cells n).filter (fun e => e.1.val<e.2.val) := by
      simp [forward,cells,PermutationMatrix.pairs,List.filter_flatMap,List.filter_map,Function.comp_def]
    rw [same]
    exact (cells_simple n).filter _
  have backward_simple : backward.Nodup :=
    forward_simple.map _ (fun _ _ ne eq => ne (congrArg Prod.swap eq))
  have desc_simple : (descending n true).Nodup := by
    rw [descending_filter]
    exact (cells_simple n).filter _
  have same (e : Fin n × Fin n) : e∈descending n true ↔ e∈backward := by
    obtain ⟨u,v⟩ := e
    simp only [backward,List.mem_map,forward]
    constructor
    · intro seen
      have order := (mem_descending n true u v).mp seen
      have less := Nat.lt_of_le_of_ne order.1 (fun eq => order.2 rfl (Fin.ext eq.symm))
      exact ⟨(v,u),(mem_pairs n v u).mpr less,rfl⟩
    · rintro ⟨⟨a,b⟩,seen,eq⟩
      cases eq
      have less := (mem_pairs n a b).mp seen
      exact (mem_descending n true b a).mpr ⟨Nat.le_of_lt less,fun _ eq => by rw [eq] at less; omega⟩
  have count := Nat.le_antisymm (desc_simple.length_le_of_subset (fun e h => (same e).mp h))
    (backward_simple.length_le_of_subset (fun e h => (same e).mpr h))
  simpa [backward,forward,pairCount,FinitePairCounts.pairs_length] using count

theorem binary_savings (g : Input) (loopless : ∀ u,g.graph.adjacent u u=false) :
    binaryRows g false=binaryRows g true+(g.graph.n-1)*g.graph.n+(if g.graph.directed then 0 else g.graph.n) := by
  unfold binaryRows orientationCount
  simp only [missing_savings _ loopless,Nat.mul_add,descending_savings]
  cases d : g.graph.directed <;> simp only [d,Bool.false_eq_true,ite_false,ite_true] <;> omega

end NPFormal.PathVerifierSizes
