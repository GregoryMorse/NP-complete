import NPFormal.CompilerBounds
import NPFormal.CountCubes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DecisionPrefix
open Complexity.SAT FlatCompiler

def rows (start : Nat) (xs : Complexity.SAT.Clause) : Complexity.SAT.CNF :=
  match xs with
  | a::b::c::d::tail =>
    let z := positive start
    [a,b,negative z] :: rows (start+1) (z::c::d::tail)
  | _ => [xs]
termination_by xs.length
decreasing_by simp_all <;> omega

def clauses (start : Nat) : Complexity.SAT.CNF → Complexity.SAT.CNF
  | [] => []
  | c::cs => rows start c ++ clauses (start+extra c) cs

theorem rows_subset (start : Nat) (xs : Complexity.SAT.Clause) :
    ∀ row∈rows start xs, row∈FlatCompiler.clause start xs := by
  match xs with
  | [] => simp [rows,FlatCompiler.clause]
  | [a] => simp [rows,FlatCompiler.clause]
  | [a,b] => simp [rows,FlatCompiler.clause]
  | [a,b,c] => simp [rows,FlatCompiler.clause]
  | a::b::c::d::tail =>
    intro row found
    simp only [rows,FlatCompiler.clause,List.mem_cons] at found ⊢
    rcases found with rfl|rest
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (rows_subset (start+1) (positive start::c::d::tail) row rest)))
termination_by xs.length
decreasing_by simp_all <;> omega

theorem clauses_subset (start : Nat) (cs : Complexity.SAT.CNF) :
    ∀ row∈clauses start cs, row∈FlatCompiler.formula start cs := by
  induction cs generalizing start with
  | nil => simp [clauses]
  | cons c cs ih =>
    intro row found
    rcases List.mem_append.mp found with h|h
    · exact List.mem_append.mpr (Or.inl (rows_subset start c row h))
    · exact List.mem_append.mpr (Or.inr (ih _ row h))

theorem rows_sound (a : Assignment) (start : Nat) (xs : Complexity.SAT.Clause) :
    evalCNF a (rows start xs)=true → evalClause a xs=true := by
  match xs with
  | [] => simp [rows,evalCNF_cons]
  | [p] => simp [rows,evalCNF_cons]
  | [p,q] => simp [rows,evalCNF_cons]
  | [p,q,r] => simp [rows,evalCNF_cons]
  | p::q::r::s::tail =>
    intro good
    simp only [rows,evalCNF_cons,Bool.and_eq_true] at good
    have continuation := rows_sound a (start+1) (positive start::r::s::tail) good.2
    have first := good.1
    simp only [evalClause,List.any_cons,List.any_nil,eval_negative,eval_positive,Bool.or_false]
      at first continuation ⊢
    cases hp : evalLiteral a p <;> cases hq : evalLiteral a q <;> cases hz : a start <;>
      simp_all
termination_by xs.length
decreasing_by simp_all <;> omega

theorem clauses_sound (a : Assignment) (start : Nat) (cs : Complexity.SAT.CNF) :
    evalCNF a (clauses start cs)=true → evalCNF a cs=true := by
  induction cs generalizing start with
  | nil => simp [evalCNF]
  | cons c cs ih =>
    simp only [clauses,evalCNF_append,evalCNF_cons,Bool.and_eq_true]
    exact fun h => ⟨rows_sound a start c h.1,ih _ h.2⟩

def output (f : NPFormal.CNF) : Nat × Complexity.SAT.CNF :=
  ((FlatCompiler.output f).1,clauses f.n (PalomarBridge.formula f))

def encode (f : NPFormal.CNF) (w : Solutions satProblem f) :
    Solutions flatProblem (output f) :=
  ⟨FlatCompiler.encoding f w.val,by
    have h := FlatCompiler.encoding_valid f w.val w.property
    change evalCNF (PalomarBridge.extend (FlatCompiler.encoding f w.val)) (output f).2=true
    unfold evalCNF at h ⊢
    apply List.all_eq_true.mpr
    intro c hc
    exact List.all_eq_true.mp h c (clauses_subset _ _ _ hc)⟩

def decode (f : NPFormal.CNF) (w : Solutions flatProblem (output f)) :
    Solutions satProblem f :=
  ⟨PalomarBridge.restrict f.n (PalomarBridge.extend w.val),
    (PalomarBridge.eval_iff f _).mp (clauses_sound _ _ _ w.property)⟩

def reduction : DecisionReduction satProblem flatProblem where
  map := output
  correct f := ⟨fun ⟨w⟩ => ⟨encode f w⟩,fun ⟨w⟩ => ⟨decode f w⟩⟩

theorem rows_cost (start : Nat) (xs : Complexity.SAT.Clause) :
    (rows start xs).length=1+extra xs ∧ literals (rows start xs)=xs.length+2*extra xs := by
  match xs with
  | [] => simp [rows,literals,extra]
  | [a] => simp [rows,literals,extra]
  | [a,b] => simp [rows,literals,extra]
  | [a,b,c] => simp [rows,literals,extra]
  | a::b::c::d::tail =>
    have ih := rows_cost (start+1) (positive start::c::d::tail)
    simp only [rows,literals,extra,List.map_cons,List.sum_cons,List.length_cons,List.length_nil] at ih ⊢
    omega
termination_by xs.length
decreasing_by simp_all <;> omega

theorem clauses_cost (start : Nat) (cs : Complexity.SAT.CNF) :
    (clauses start cs).length=cs.length+auxiliaries cs ∧
    literals (clauses start cs)=literals cs+2*auxiliaries cs := by
  induction cs generalizing start with
  | nil => simp [clauses,auxiliaries,literals]
  | cons c cs ih =>
    have hc := rows_cost start c
    have ht := ih (start+extra c)
    simp only [clauses,List.length_append,literals,List.map_append,List.sum_append,
      auxiliaries,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

theorem parameters (f : NPFormal.CNF) :
    let cs := PalomarBridge.formula f
    (output f).1=f.n+auxiliaries cs ∧
    (output f).2.length=cs.length+auxiliaries cs ∧
    literals (output f).2=literals cs+2*auxiliaries cs ∧
    (∀ c∈(output f).2,c.length≤3) ∧ Below (output f).1 (output f).2 := by
  have full := FlatCompiler.output_parameters f
  have reduced := clauses_cost f.n (PalomarBridge.formula f)
  exact ⟨rfl,reduced.1,reduced.2,
    fun c hc => full.2.2.2.1 c (clauses_subset _ _ c hc),
    fun c hc => full.2.2.2.2 c (clauses_subset _ _ c hc)⟩

def exampleOrFour : NPFormal.CNF := ⟨4,[[⟨0,true⟩,⟨1,true⟩,⟨2,true⟩,⟨3,true⟩]]⟩

theorem unequal_example :
    CountCubes.count (fun a : Fin 4 → Bool =>
      evalCNF (PalomarBridge.extend a) (PalomarBridge.formula exampleOrFour))=15 ∧
    CountCubes.count (fun a : Fin (output exampleOrFour).1 → Bool =>
      evalCNF (PalomarBridge.extend a) (output exampleOrFour).2)=24 := by
  have emitted : output exampleOrFour =
      (5,[[⟨0,true⟩,⟨1,true⟩,⟨4,false⟩],[⟨4,true⟩,⟨2,true⟩,⟨3,true⟩]]) := by
    simp [output,FlatCompiler.output,exampleOrFour,PalomarBridge.formula,PalomarBridge.literal,
      clauses,rows,extra,auxiliaries,positive,negative] <;> decide
  rw [emitted]
  decide

theorem no_uniform_factor_example (q : Nat) : 24≠15*q := by omega

end NPFormal.DecisionPrefix
