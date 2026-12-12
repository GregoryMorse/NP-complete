import NPFormal.Hamiltonian.PathCycleSemantics
import NPFormal.FiniteCNF
import FixedCyclePaths
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PathVerifierRows
open GadgetSubstitution PermutationMatrix PathCycleSemantics

structure Input where
  graph : HamiltonianEncoding.Instance
  endpoints : Option (Fin graph.n × Fin graph.n)

def atEnds {n : Nat} (ends : Option (Fin n × Fin n)) (p : Permutation n) : Prop :=
  match ends with
  | none => True
  | some (s,t) => p.val (head n (Nat.zero_lt_of_lt s.isLt))=s ∧
      p.val (tail n (Nat.zero_lt_of_lt s.isLt))=t

def accepts (g : Input) (p : Permutation g.graph.n) : Prop :=
  PathCycleSemantics.problem.valid g.graph p ∧ atEnds g.endpoints p

def problem : Problem := ⟨Input,fun g => Permutation g.graph.n,accepts⟩

def freePath : ParsimoniousReduction PathCycleSemantics.problem problem where
  map g := ⟨g,none⟩
  witnesses _ := (WitnessEquiv.refl _).restrict _ _ (fun _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩)

def fixedPath : ParsimoniousReduction FixedCyclePaths.problem problem where
  map g := ⟨g.graph,some (g.start,g.finish)⟩
  witnesses _ := WitnessEquiv.refl _

abbrev Cell (n : Nat) := Fin n × Fin n

def ban {n : Nat} (left right : Cell n) : List (Signed (Cell n)) :=
  [⟨left,false⟩,⟨right,false⟩]

theorem banned {n : Nat} (p : Permutation n) (a i b j : Fin n) :
    rowTruth .cnf ((ban (a,i) (b,j)).map (fun l => l.eval (fun v => matrix p.val v.1 v.2)))=true ↔
      ¬(a=p.val i ∧ b=p.val j) := by
  by_cases first : a=p.val i <;> by_cases second : b=p.val j <;>
    simp [ban,rowTruth,Signed.eval,matrix,first,second]

def left {n : Nat} (i : Fin (n-1)) : Fin n := ⟨i.val,by have := i.isLt; omega⟩
def right {n : Nat} (i : Fin (n-1)) : Fin n := ⟨i.val+1,by have := i.isLt; omega⟩

def missing {n : Nat} (adj : Fin n → Fin n → Bool) (compact : Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun a =>
    ((List.finRange n).filter (fun b => !(adj a b) && (!compact || a != b))).map (fun b => (a,b)))

theorem mem_missing {n : Nat} (adj : Fin n → Fin n → Bool) (compact : Bool) (u v : Fin n) :
    (u,v) ∈ missing adj compact ↔ adj u v=false ∧ (compact=true → u≠v) := by
  cases compact <;> simp [missing]

def stepRows {n : Nat} (adj : Fin n → Fin n → Bool) (compact : Bool) : Formula (Cell n) :=
  (List.finRange (n-1)).flatMap (fun i => (missing adj compact).map (fun (u,v) =>
    ban (u,left i) (v,right i)))

theorem step_matrix {n : Nat} (adj : Fin n → Fin n → Bool) (compact : Bool) (p : Permutation n) :
    evaluate .cnf (stepRows adj compact) (fun v => matrix p.val v.1 v.2)=true ↔ steps adj p := by
  simp only [stepRows,evaluate,List.all_flatMap,List.all_map,List.all_eq_true,List.mem_finRange,forall_const]
  constructor
  · intro valid i j succ
    let k : Fin (n-1) := ⟨i.val,by have := j.isLt; omega⟩
    have first : left k=i := rfl
    have second : right k=j := Fin.ext succ.symm
    have different : p.val i≠p.val j := by
      intro same
      have eq := congrArg Fin.val (p.property.1 _ _ same)
      omega
    cases edge : adj (p.val i) (p.val j)
    · have h := valid k (p.val i,p.val j) ((mem_missing adj compact _ _).mpr ⟨edge,fun _ => different⟩)
      exact False.elim ((banned p _ _ _ _).mp h ⟨congrArg p.val first.symm,congrArg p.val second.symm⟩)
    · rfl
  · intro valid i pair included
    obtain ⟨u,v⟩ := pair
    apply (banned p u (left i) v (right i)).mpr
    rintro ⟨rfl,rfl⟩
    have edge := valid (left i) (right i) rfl
    rw [(mem_missing adj compact _ _).mp included |>.1] at edge
    contradiction

def descending (n : Nat) (compact : Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun a =>
    ((List.finRange n).filter (fun b => if compact then b.val<a.val else b.val≤a.val)).map (fun b => (a,b)))

theorem mem_descending (n : Nat) (compact : Bool) (u v : Fin n) :
    (u,v) ∈ descending n compact ↔ v.val≤u.val ∧ (compact=true → u≠v) := by
  have member : (u,v) ∈ descending n compact ↔ (if compact then v.val<u.val else v.val≤u.val) := by
    cases compact <;> simp [descending]
  rw [member]
  cases compact with
  | false => simp
  | true =>
    change v.val<u.val ↔ v.val≤u.val ∧ (true=true → u≠v)
    constructor
    · intro h
      exact ⟨by omega,fun _ eq => by rw [eq] at h; omega⟩
    · rintro ⟨le,ne⟩
      exact Nat.lt_of_le_of_ne le (fun eq => ne rfl (Fin.ext eq.symm))

def orientationRows (g : HamiltonianEncoding.Instance) (compact : Bool) (live : 2≤g.n) : Formula (Cell g.n) :=
  if g.directed then [] else (descending g.n compact).map (fun (u,v) =>
    ban (u,head g.n (by omega)) (v,tail g.n (by omega)))

theorem orientation_matrix (g : HamiltonianEncoding.Instance) (compact : Bool) (live : 2≤g.n)
    (p : Permutation g.n) :
    evaluate .cnf (orientationRows g compact live) (fun v => matrix p.val v.1 v.2)=true ↔
      direction g.directed p := by
  have positive : 0<g.n := by omega
  let first := head g.n positive
  let last := tail g.n positive
  cases directed : g.directed with
  | true => simp [orientationRows,directed,evaluate,direction]
  | false =>
    simp only [orientationRows,directed,Bool.false_eq_true,ite_false,evaluate,List.all_map,List.all_eq_true]
    constructor
    · intro valid _ i j hi hj _
      have fi : i=first := Fin.ext hi
      have la : j=last := Fin.ext (by change j.val=g.n-1; omega)
      have distinct : p.val i≠p.val j := by
        intro same
        have eq := congrArg Fin.val (p.property.1 _ _ same)
        omega
      by_cases order : (p.val i).val<(p.val j).val
      · exact order
      · have ge : (p.val j).val≤(p.val i).val := by omega
        have h := valid (p.val i,p.val j) ((mem_descending _ _ _ _).mpr ⟨ge,fun _ => distinct⟩)
        exact False.elim ((banned p _ first _ last).mp h ⟨congrArg p.val fi,congrArg p.val la⟩)
    · intro order pair seen
      obtain ⟨u,v⟩ := pair
      apply (banned p u first v last).mpr
      rintro ⟨rfl,rfl⟩
      have less := order rfl first last rfl (by change g.n-1+1=g.n; omega) live
      have ge := ((mem_descending _ _ _ _).mp seen).1
      omega

def pinRows {n : Nat} (ends : Option (Fin n × Fin n)) : Formula (Cell n) :=
  match ends with
  | none => []
  | some (u,v) =>
    let positive := Nat.zero_lt_of_lt u.isLt
    [[⟨(u,head n positive),true⟩],[⟨(v,tail n positive),true⟩]]

theorem pin_matrix {n : Nat} (ends : Option (Fin n × Fin n)) (p : Permutation n) :
    evaluate .cnf (pinRows ends) (fun v => matrix p.val v.1 v.2)=true ↔ atEnds ends p := by
  cases ends with
  | none => simp [pinRows,evaluate,atEnds]
  | some pair =>
    cases pair
    simp [pinRows,evaluate,atEnds,rowTruth,Signed.eval,matrix]
    exact and_congr eq_comm eq_comm

theorem append_check {V : Type} (a : V → Bool) (lhs rhs : Formula V) :
    evaluate .cnf (lhs++rhs) a=true ↔ evaluate .cnf lhs a=true ∧ evaluate .cnf rhs a=true := by
  simp [evaluate,List.all_append]

def matrixRows (n : Nat) : Formula (Cell n) :=
  (List.finRange n).flatMap (fun p => oneRows n (fun v => (v,p))) ++
    (List.finRange n).flatMap (fun v => oneRows n (fun p => (v,p)))

theorem matrix_rows (n : Nat) (a : Fin n → Fin n → Bool) :
    evaluate .cnf (matrixRows n) (fun p => a p.1 p.2)=true ↔ MatrixValid n a := by
  have valid := rows_semantics n a
  rw [PermutationMatrix.rows,append_check,and_comm] at valid
  rw [matrixRows,append_check]
  exact valid

def rows (g : Input) (compact : Bool) (live : 2≤g.graph.n) : Formula (Cell g.graph.n) :=
  matrixRows g.graph.n ++ stepRows g.graph.adjacent compact ++
    orientationRows g.graph compact live ++ pinRows g.endpoints

theorem matrix_check (g : Input) (compact : Bool) (live : 2≤g.graph.n) (p : Permutation g.graph.n) :
    evaluate .cnf (rows g compact live) (fun v => matrix p.val v.1 v.2)=true ↔ accepts g p := by
  rw [rows,append_check,append_check,append_check,matrix_rows,step_matrix,orientation_matrix,pin_matrix]
  have valid := matrix_valid p.val p.property
  change (((MatrixValid _ _ ∧ steps _ p) ∧ direction _ p) ∧ atEnds _ p) ↔ _
  simp only [valid,true_and,accepts,PathCycleSemantics.problem]

theorem matrix_sound (g : Input) (compact : Bool) (live : 2≤g.graph.n)
    (a : Fin g.graph.n → Fin g.graph.n → Bool)
    (valid : evaluate .cnf (rows g compact live) (fun v => a v.1 v.2)=true) :
    MatrixValid g.graph.n a := by
  rw [rows,append_check,append_check,append_check,matrix_rows] at valid
  exact valid.1.1.1

def matrixCodec (g : Input) (compact : Bool) (live : 2≤g.graph.n) :
    WitnessEquiv (Solutions problem g)
      {a : Fin g.graph.n → Fin g.graph.n → Bool // evaluate .cnf (rows g compact live) (fun v => a v.1 v.2)=true} :=
  constrainedWitnesses _ _ (accepts g) (matrix_sound g compact live) (matrix_check g compact live)

end NPFormal.PathVerifierRows
