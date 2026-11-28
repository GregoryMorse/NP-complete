import NPFormal.PermutationMatrix
set_option linter.unusedSimpArgs false

namespace NPFormal.HamiltonianMatrix
open GadgetSubstitution PermutationMatrix

def next {n : Nat} (p : Fin n) : Fin n :=
  ⟨(p.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)⟩

theorem next_ne {n : Nat} (large : 2≤n) (p : Fin n) : next p≠p := by
  intro same
  have values := congrArg Fin.val same
  change (p.val+1)%n=p.val at values
  by_cases before : p.val+1<n
  · rw [Nat.mod_eq_of_lt before] at values
    omega
  · have last : p.val+1=n := by have := p.isLt; omega
    rw [last,Nat.mod_self] at values
    omega

def zero (n : Nat) (large : 2≤n) : Fin n := ⟨0,by omega⟩
def first (n : Nat) (large : 2≤n) : Fin n := ⟨1,by omega⟩
def last (n : Nat) (large : 2≤n) : Fin n := ⟨n-1,by omega⟩

def Rooted {n : Nat} (large : 2≤n) (order : Fin n → Fin n) : Prop :=
  order (zero n large)=zero n large

def Oriented {n : Nat} (large : 2≤n) (order : Fin n → Fin n) : Prop :=
  (order (first n large)).val < (order (last n large)).val

def Traversal {n : Nat} (adjacent : Fin n → Fin n → Bool) (order : Fin n → Fin n) : Prop :=
  ∀ p, adjacent (order p) (order (next p))=true

def forbidden {n : Nat} (adjacent : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u =>
    ((List.finRange n).filter (fun v => u != v && !(adjacent u v))).map (fun v => (u,v)))

theorem mem_forbidden {n : Nat} (adjacent : Fin n → Fin n → Bool) (u v : Fin n) :
    (u,v) ∈ forbidden adjacent ↔ u≠v ∧ adjacent u v=false := by
  simp [forbidden]

def adjacencyRows {n : Nat} (adjacent : Fin n → Fin n → Bool) : Formula (Fin n × Fin n) :=
  (forbidden adjacent).flatMap (fun e => (List.finRange n).map (fun p =>
    [⟨(e.1,p),false⟩,⟨(e.2,next p),false⟩]))

theorem adjacency_semantics {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (a : Fin n → Fin n → Bool) :
    evaluate .cnf (adjacencyRows adjacent) (fun p => a p.1 p.2)=true ↔
      ∀ u v p, u≠v → adjacent u v=false → ¬(a u p=true ∧ a v (next p)=true) := by
  have neg (u v p : Fin n) :
      rowTruth .cnf (([⟨(u,p),false⟩,⟨(v,next p),false⟩] : List (Signed (Fin n × Fin n))).map
        (fun l => l.eval (fun q => a q.1 q.2)))=true ↔ ¬(a u p=true ∧ a v (next p)=true) := by
    simp only [List.map_cons,List.map_nil,rowTruth,Signed.eval,ite_false,List.any_cons,List.any_nil,Bool.or_false]
    cases a u p <;> cases a v (next p) <;> decide
  simp only [adjacencyRows,evaluate,List.all_flatMap,List.all_map,List.all_eq_true,
    List.mem_finRange,forall_const]
  constructor
  · intro valid u v p unequal absent
    exact (neg u v p).mp (valid (u,v) ((mem_forbidden adjacent u v).mpr ⟨unequal,absent⟩) p)
  · intro valid e he p
    have pair := (mem_forbidden adjacent e.1 e.2).mp he
    exact (neg e.1 e.2 p).mpr (valid e.1 e.2 p pair.1 pair.2)

theorem adjacency_matrix {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool)
    (order : Permutation n) :
    evaluate .cnf (adjacencyRows adjacent) (fun p => matrix order.val p.1 p.2)=true ↔
      Traversal adjacent order.val := by
  rw [adjacency_semantics]
  constructor
  · intro valid p
    have different : order.val p≠order.val (next p) := by
      intro same
      exact next_ne large p ((order.property.1 _ _ same).symm)
    cases edge : adjacent (order.val p) (order.val (next p)) with
    | true => rfl
    | false => exact False.elim (valid _ _ p different edge ⟨by simp [matrix],by simp [matrix]⟩)
  · intro valid u v p _ absent both
    have hu : u=order.val p := eq_of_beq both.1
    have hv : v=order.val (next p) := eq_of_beq both.2
    have edge := valid p
    rw [← hu,← hv,absent] at edge
    contradiction

def rootRows (n : Nat) (large : 2≤n) : Formula (Fin n × Fin n) :=
  [[⟨(zero n large,zero n large),true⟩]]

theorem root_matrix {n : Nat} (large : 2≤n) (order : Fin n → Fin n) :
    evaluate .cnf (rootRows n large) (fun p => matrix order p.1 p.2)=true ↔ Rooted large order := by
  simp only [rootRows,evaluate,rowTruth,List.all_cons,List.all_nil,List.map_cons,List.map_nil,
    Signed.eval,ite_true,List.any_cons,List.any_nil,Bool.or_false,Bool.and_true,matrix,Rooted,id_eq]
  rw [beq_iff_eq]
  exact eq_comm

def descending (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u =>
    ((List.finRange n).filter (fun v => 0<v.val && v.val<u.val)).map (fun v => (u,v)))

theorem mem_descending (n : Nat) (u v : Fin n) :
    (u,v) ∈ descending n ↔ 0<v.val ∧ v.val<u.val := by
  simp [descending]

def orientationRows (n : Nat) (large : 2≤n) : Formula (Fin n × Fin n) :=
  (descending n).map (fun e => [⟨(e.1,first n large),false⟩,⟨(e.2,last n large),false⟩])

theorem orientation_semantics {n : Nat} (large : 2≤n) (a : Fin n → Fin n → Bool) :
    evaluate .cnf (orientationRows n large) (fun p => a p.1 p.2)=true ↔
      ∀ u v, 0<v.val → v.val<u.val → ¬(a u (first n large)=true ∧ a v (last n large)=true) := by
  have neg (u v : Fin n) :
      rowTruth .cnf (([⟨(u,first n large),false⟩,⟨(v,last n large),false⟩] : List (Signed (Fin n × Fin n))).map
        (fun l => l.eval (fun q => a q.1 q.2)))=true ↔
      ¬(a u (first n large)=true ∧ a v (last n large)=true) := by
    simp only [List.map_cons,List.map_nil,rowTruth,Signed.eval,ite_false,List.any_cons,List.any_nil,Bool.or_false]
    cases a u (first n large) <;> cases a v (last n large) <;> decide
  simp only [orientationRows,evaluate,List.all_map,List.all_eq_true]
  constructor
  · intro valid u v positive less
    exact (neg u v).mp (valid (u,v) ((mem_descending n u v).mpr ⟨positive,less⟩))
  · intro valid e he
    have pair := (mem_descending n e.1 e.2).mp he
    exact (neg e.1 e.2).mpr (valid e.1 e.2 pair.1 pair.2)

theorem orientation_matrix {n : Nat} (large : 3≤n) (order : Permutation n)
    (rooted : Rooted (by omega) order.val) :
    evaluate .cnf (orientationRows n (by omega)) (fun p => matrix order.val p.1 p.2)=true ↔
      Oriented (by omega) order.val := by
  rw [orientation_semantics]
  have positive : 0<(order.val (last n (by omega))).val := by
    apply Nat.pos_of_ne_zero
    intro isZero
    have zeroEq : order.val (last n (by omega))=zero n (by omega) := Fin.ext isZero
    have same := order.property.1 _ _ (zeroEq.trans rooted.symm)
    have values := congrArg Fin.val same
    simp only [last,zero] at values
    omega
  have unequal : (order.val (first n (by omega))).val≠(order.val (last n (by omega))).val := by
    intro same
    have positions := order.property.1 _ _ (Fin.ext same)
    have values := congrArg Fin.val positions
    simp only [first,last] at values
    omega
  constructor
  · intro valid
    change (order.val (first n (by omega))).val<(order.val (last n (by omega))).val
    by_cases less : (order.val (last n (by omega))).val<(order.val (first n (by omega))).val
    · exact False.elim (valid _ _ positive less ⟨by simp [matrix],by simp [matrix]⟩)
    · omega
  · intro valid u v _ less both
    have hu : u=order.val (first n (by omega)) := eq_of_beq both.1
    have hv : v=order.val (last n (by omega)) := eq_of_beq both.2
    rw [hu,hv] at less
    change (order.val (first n (by omega))).val<(order.val (last n (by omega))).val at valid
    omega

def Valid {n : Nat} (adjacent : Fin n → Fin n → Bool) (directed : Bool)
    (large : (if directed then 2 else 3)≤n) (order : Permutation n) : Prop :=
  Rooted (by cases directed <;> simp_all <;> omega) order.val ∧ Traversal adjacent order.val ∧
    (directed=false → Oriented (by cases directed <;> simp_all <;> omega) order.val)

def rows {n : Nat} (adjacent : Fin n → Fin n → Bool) (directed : Bool)
    (large : (if directed then 2 else 3)≤n) : Formula (Fin n × Fin n) :=
  interleaved n ++ adjacencyRows adjacent ++ rootRows n (by cases directed <;> simp_all <;> omega) ++
    if directed then [] else orientationRows n (by cases directed <;> simp_all <;> omega)

theorem rows_matrix {n : Nat} (adjacent : Fin n → Fin n → Bool) (directed : Bool)
    (large : (if directed then 2 else 3)≤n) (order : Permutation n) :
    evaluate .cnf (rows adjacent directed large) (fun p => matrix order.val p.1 p.2)=true ↔
      Valid adjacent directed large order := by
  have small : 2≤n := by cases directed <;> simp_all <;> omega
  have evalAppend {V : Type} (a : V → Bool) (left right : Formula V) :
      evaluate .cnf (left++right) a=true ↔ evaluate .cnf left a=true ∧ evaluate .cnf right a=true := by
    simp only [evaluate,List.all_append,Bool.and_eq_true]
  have matrixGood := matrix_valid order.val order.property
  unfold rows
  simp only [evalAppend,interleaved_semantics,matrixGood,true_and,adjacency_matrix small,root_matrix]
  cases directed with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    constructor
    · rintro ⟨⟨traversal,rooted⟩,oriented⟩
      exact ⟨rooted,traversal,fun _ => (orientation_matrix large order rooted).mp oriented⟩
    · rintro ⟨rooted,traversal,oriented⟩
      exact ⟨⟨traversal,rooted⟩,(orientation_matrix large order rooted).mpr (oriented rfl)⟩
  | true =>
    simp only [ite_true,evaluate,List.all_nil]
    constructor
    · rintro ⟨⟨traversal,rooted⟩,_⟩
      exact ⟨rooted,traversal,fun impossible => Bool.noConfusion impossible⟩
    · rintro ⟨rooted,traversal,_⟩
      exact ⟨⟨traversal,rooted⟩,True.intro⟩

theorem rows_valid {n : Nat} (adjacent : Fin n → Fin n → Bool) (directed : Bool)
    (large : (if directed then 2 else 3)≤n) (a : Fin n → Fin n → Bool)
    (valid : evaluate .cnf (rows adjacent directed large) (fun p => a p.1 p.2)=true) :
    MatrixValid n a := by
  simp only [rows,evaluate,List.all_append,Bool.and_eq_true] at valid
  exact (interleaved_semantics n a).mp valid.1.1.1

/-- Every satisfying matrix is decoded. The source relation is not inserted
    into the destination predicate, and no extra valid matrices are discarded. -/
def matrixWitnesses {n : Nat} (adjacent : Fin n → Fin n → Bool) (directed : Bool)
    (large : (if directed then 2 else 3)≤n) :
    WitnessEquiv {order : Permutation n // Valid adjacent directed large order}
      {a : Fin n → Fin n → Bool // evaluate .cnf (rows adjacent directed large) (fun p => a p.1 p.2)=true} :=
  constrainedWitnesses n (rows adjacent directed large) (Valid adjacent directed large)
    (rows_valid adjacent directed large) (rows_matrix adjacent directed large)

end NPFormal.HamiltonianMatrix
