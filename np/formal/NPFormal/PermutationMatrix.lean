import NPFormal.Composition
import NPFormal.GadgetSubstitution
set_option linter.unusedSimpArgs false

namespace NPFormal.PermutationMatrix
open GadgetSubstitution

def ExactlyOne {A : Type} (f : A → Bool) : Prop :=
  (∃ a, f a=true) ∧ ∀ a b, f a=true → f b=true → a=b

/-- A finite linear scan chooses a true entry. It does not enumerate matrices
    or permutations; no default element is needed for an empty domain. -/
def select {A : Type} (ea : Enumeration A) (f : A → Bool) (existsTrue : ∃ a, f a=true) :
    {a // f a=true} :=
  let entries := ea.values.filter f
  have positive : 0<entries.length := by
    obtain ⟨a,ha⟩ := existsTrue
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ea.complete a,ha⟩)
  let a := entries[0]'positive
  ⟨a,(List.mem_filter.mp (List.getElem_mem positive)).2⟩

def vertices (n : Nat) : Enumeration (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange n,List.mem_finRange⟩

def Bijection (n : Nat) (order : Fin n → Fin n) : Prop :=
  (∀ p q, order p=order q → p=q) ∧ ∀ v, ∃ p, order p=v

def Permutation (n : Nat) := {order : Fin n → Fin n // Bijection n order}

def MatrixValid (n : Nat) (a : Fin n → Fin n → Bool) : Prop :=
  (∀ p, ExactlyOne (fun v => a v p)) ∧ ∀ v, ExactlyOne (a v)

def matrix {n : Nat} (order : Fin n → Fin n) : Fin n → Fin n → Bool :=
  fun v p => v == order p

theorem matrix_valid {n : Nat} (order : Fin n → Fin n) (valid : Bijection n order) :
    MatrixValid n (matrix order) := by
  constructor
  · intro p
    refine ⟨⟨order p,by simp [matrix]⟩,?_⟩
    intro u v hu hv
    have hu' : u=order p := eq_of_beq hu
    have hv' : v=order p := eq_of_beq hv
    exact hu'.trans hv'.symm
  · intro v
    obtain ⟨p,hp⟩ := valid.2 v
    refine ⟨⟨p,by simp [matrix,hp]⟩,?_⟩
    intro p q hp hq
    have hp' : v=order p := eq_of_beq hp
    have hq' : v=order q := eq_of_beq hq
    exact valid.1 p q (hp'.symm.trans hq')

def order {n : Nat} (a : Fin n → Fin n → Bool) (valid : MatrixValid n a) : Fin n → Fin n :=
  fun p => (select (vertices n) (fun v => a v p) (valid.1 p).1).val

theorem order_true {n : Nat} (a : Fin n → Fin n → Bool) (valid : MatrixValid n a) (p : Fin n) :
    a (order a valid p) p=true := (select (vertices n) (fun v => a v p) (valid.1 p).1).property

theorem order_bijection {n : Nat} (a : Fin n → Fin n → Bool) (valid : MatrixValid n a) :
    Bijection n (order a valid) := by
  constructor
  · intro p q same
    have hp := order_true a valid p
    have hq := order_true a valid q
    rw [← same] at hq
    exact (valid.2 _).2 p q hp hq
  · intro v
    obtain ⟨p,hp⟩ := (valid.2 v).1
    exact ⟨p,(valid.1 p).2 _ v (order_true a valid p) hp⟩

theorem order_matrix {n : Nat} (p : Permutation n) : order (matrix p.val) (matrix_valid p.val p.property)=p.val := by
  funext i
  have h := order_true (matrix p.val) (matrix_valid p.val p.property) i
  exact eq_of_beq h

theorem matrix_order {n : Nat} (a : Fin n → Fin n → Bool) (valid : MatrixValid n a) :
    matrix (order a valid)=a := by
  funext v p
  by_cases yes : a v p=true
  · have same := (valid.1 p).2 v _ yes (order_true a valid p)
    change (v == order a valid p)=a v p
    rw [yes]
    exact beq_iff_eq.mpr same
  · have different : v≠order a valid p := by
      intro same
      rw [same] at yes
      exact yes (order_true a valid p)
    simp [matrix,different,Bool.eq_false_iff.mpr yes]

def witnesses (n : Nat) :
    WitnessEquiv (Permutation n) {a : Fin n → Fin n → Bool // MatrixValid n a} where
  encode p := ⟨matrix p.val,matrix_valid p.val p.property⟩
  decode a := ⟨order a.val a.property,order_bijection a.val a.property⟩
  decode_encode p := Subtype.ext (order_matrix p)
  encode_decode a := Subtype.ext (matrix_order a.val a.property)

def pairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun a =>
    ((List.finRange n).filter (fun b => a.val<b.val)).map (fun b => (a,b)))

theorem mem_pairs (n : Nat) (a b : Fin n) : (a,b) ∈ pairs n ↔ a.val<b.val := by
  simp [pairs]

def oneRows {V : Type} (n : Nat) (coordinate : Fin n → V) : Formula V :=
  (List.finRange n).map (fun i => ⟨coordinate i,true⟩) ::
    (pairs n).map (fun p => [⟨coordinate p.1,false⟩,⟨coordinate p.2,false⟩])

theorem oneRows_semantics {V : Type} (n : Nat) (coordinate : Fin n → V) (a : V → Bool) :
    evaluate .cnf (oneRows n coordinate) a=true ↔ ExactlyOne (fun i => a (coordinate i)) := by
  have rows : evaluate .cnf (oneRows n coordinate) a=true ↔
      (∃ i, a (coordinate i)=true) ∧
        (∀ i j, i.val<j.val → (!(a (coordinate i)) || !(a (coordinate j)))=true) := by
    simp only [evaluate,oneRows,List.all_cons,Bool.and_eq_true,rowTruth,List.map_map,
      Function.comp_def,Signed.eval,ite_true,ite_false,List.any_map,List.all_map]
    constructor
    · rintro ⟨first,rest⟩
      obtain ⟨i,_,hi⟩ := List.any_eq_true.mp first
      refine ⟨⟨i,hi⟩,?_⟩
      intro i j less
      have pair := List.all_eq_true.mp rest (i,j) ((mem_pairs n i j).mpr less)
      simpa using pair
    · rintro ⟨⟨i,hi⟩,rest⟩
      refine ⟨List.any_eq_true.mpr ⟨i,List.mem_finRange i,hi⟩,List.all_eq_true.mpr ?_⟩
      intro p hp
      simpa using rest p.1 p.2 ((mem_pairs n p.1 p.2).mp hp)
  rw [rows]
  constructor
  · rintro ⟨existsTrue,pairwise⟩
    refine ⟨existsTrue,?_⟩
    intro i j hi hj
    apply Fin.ext
    by_cases less : i.val<j.val
    · have bad := pairwise i j less
      simp [hi,hj] at bad
    · by_cases greater : j.val<i.val
      · have bad := pairwise j i greater
        simp [hi,hj] at bad
      · omega
  · rintro ⟨existsTrue,unique⟩
    refine ⟨existsTrue,?_⟩
    intro i j less
    cases hi : a (coordinate i) <;> cases hj : a (coordinate j) <;> simp [hi,hj]
    have same := unique i j hi hj
    have := congrArg Fin.val same
    omega

def twoRows {V : Type} (n : Nat) (left right : Fin n → V) : Formula V :=
  [(List.finRange n).map (fun i => ⟨left i,true⟩),
   (List.finRange n).map (fun i => ⟨right i,true⟩)] ++
    (pairs n).flatMap (fun p => [[⟨left p.1,false⟩,⟨left p.2,false⟩],
      [⟨right p.1,false⟩,⟨right p.2,false⟩]])

theorem twoRows_semantics {V : Type} (n : Nat) (left right : Fin n → V) (a : V → Bool) :
    evaluate .cnf (twoRows n left right) a=true ↔
      ExactlyOne (fun i => a (left i)) ∧ ExactlyOne (fun i => a (right i)) := by
  rw [← oneRows_semantics n left a,← oneRows_semantics n right a]
  simp only [evaluate,twoRows,oneRows,List.all_append,List.all_cons,List.all_nil,
    Bool.and_true,List.all_flatMap,List.all_map,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨⟨hl,hr⟩,pairs⟩
    exact ⟨⟨hl,fun p hp => (pairs p hp).1⟩,hr,fun p hp => (pairs p hp).2⟩
  · rintro ⟨⟨hl,pl⟩,hr,pr⟩
    exact ⟨⟨hl,hr⟩,fun p hp => ⟨pl p hp,pr p hp⟩⟩

/-- This interleaved row order is the order used by the Python position
    matrix encoder: vertex row, position column, then both pair exclusions. -/
def interleaved (n : Nat) : Formula (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => twoRows n (fun p => (u,p)) (fun v => (v,u)))

theorem interleaved_semantics (n : Nat) (a : Fin n → Fin n → Bool) :
    evaluate .cnf (interleaved n) (fun p => a p.1 p.2)=true ↔ MatrixValid n a := by
  unfold interleaved
  have eval : evaluate .cnf ((List.finRange n).flatMap
      (fun u => twoRows n (fun p => (u,p)) (fun v => (v,u)))) (fun p => a p.1 p.2)=true ↔
      ∀ u, evaluate .cnf (twoRows n (fun p => (u,p)) (fun v => (v,u))) (fun p => a p.1 p.2)=true := by
    simp only [evaluate,List.all_flatMap,List.all_eq_true,List.mem_finRange,forall_const]
  rw [eval]
  simp only [twoRows_semantics]
  constructor
  · intro h
    exact ⟨fun p => (h p).2,fun v => (h v).1⟩
  · intro h u
    exact ⟨h.2 u,h.1 u⟩

def rows (n : Nat) : Formula (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun v => oneRows n (fun p => (v,p))) ++
    (List.finRange n).flatMap (fun p => oneRows n (fun v => (v,p)))

theorem rows_semantics (n : Nat) (a : Fin n → Fin n → Bool) :
    evaluate .cnf (rows n) (fun p => a p.1 p.2)=true ↔ MatrixValid n a := by
  simp only [rows,evaluate,List.all_append,Bool.and_eq_true,List.all_flatMap]
  change ((List.finRange n).all (fun v => evaluate .cnf (oneRows n (fun p => (v,p))) (fun p => a p.1 p.2))=true ∧
    (List.finRange n).all (fun p => evaluate .cnf (oneRows n (fun v => (v,p))) (fun p => a p.1 p.2))=true) ↔ _
  simp only [List.all_eq_true,List.mem_finRange,forall_const,oneRows_semantics]
  exact And.comm

/-- Additional matrix constraints reuse the full permutation codec. The
    soundness premise must follow from emitted rows, not a hidden predicate. -/
def constrainedWitnesses (n : Nat) (constraints : Formula (Fin n × Fin n))
    (source : Permutation n → Prop)
    (matrixSound : ∀ a : Fin n → Fin n → Bool,
      evaluate .cnf constraints (fun p => a p.1 p.2)=true → MatrixValid n a)
    (models : ∀ p, evaluate .cnf constraints (fun q => matrix p.val q.1 q.2)=true ↔ source p) :
    WitnessEquiv {p : Permutation n // source p}
      {a : Fin n → Fin n → Bool // evaluate .cnf constraints (fun p => a p.1 p.2)=true} where
  encode p := ⟨matrix p.val.val,(models p.val).mpr p.property⟩
  decode a :=
    let valid := matrixSound a.val a.property
    let p : Permutation n := ⟨order a.val valid,order_bijection a.val valid⟩
    ⟨p,(models p).mp (by
      change evaluate .cnf constraints (fun q => matrix (order a.val valid) q.1 q.2)=true
      rw [matrix_order a.val valid]
      exact a.property)⟩
  decode_encode p := by
    apply Subtype.ext
    apply Subtype.ext
    exact order_matrix p.val
  encode_decode a := Subtype.ext (matrix_order a.val (matrixSound a.val a.property))

end NPFormal.PermutationMatrix
