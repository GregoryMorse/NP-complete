import DeletionLogic
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionGateGrowth
open DeletionLogic GuardedPrograms

def lengths {n : Nat} (s : State n) : List Nat := (rows s.script).map List.length

def triples : Nat → List Nat
  | 0 => []
  | k+1 => [3,2,2]++triples k

theorem triples_add (a b : Nat) : triples (a+b)=triples a++triples b := by
  induction a with
  | zero => simp [triples]
  | succ a ih => simp [Nat.succ_add,triples,ih,List.append_assoc]

theorem triple_sizes (k : Nat) : (triples k).length=3*k ∧ (triples k).sum=7*k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp [triples,List.length_append,List.sum_append,ih.1,ih.2,Nat.mul_succ,Nat.add_comm]
    omega

structure Growth {n : Nat} (s t : State n) : Prop where
  dimension : s.N≤t.N
  tape : lengths t=lengths s++triples (t.N-s.N)

theorem same {n : Nat} (s : State n) : Growth s s :=
  ⟨Nat.le_refl _,by simp [triples]⟩

theorem trans {n : Nat} {a b c : State n} (ab : Growth a b) (bc : Growth b c) : Growth a c := by
  refine ⟨Nat.le_trans ab.dimension bc.dimension,?_⟩
  rw [bc.tape,ab.tape,List.append_assoc,←triples_add]
  have d₁ := ab.dimension
  have d₂ := bc.dimension
  rw [show b.N-a.N+(c.N-b.N)=c.N-a.N by omega]

theorem fresh {n : Nat} (s : State n) (op : Gate) (a b : Wire s.N) (binary : op≠.xor) :
    Growth s (add s op a b) := by
  refine ⟨Nat.le_succ _,?_⟩
  change (FunctionalBlocks.frame (op.cell a b) (rows s.script)).map List.length=lengths s++triples (s.N+1-s.N)
  rw [GuardedPrograms.frame_lengths,show s.N+1-s.N=1 by omega]
  cases op <;> simp_all [Gate.cell,BooleanCells.conj,BooleanCells.disj,BooleanCells.andRows,BooleanCells.orRows,
    triples,lengths]

theorem inspection {A R : Type} (q : Option A) (p : R → Prop)
    (miss : q=none → R) (hit : ∀ a,q=some a → R)
    (no : ∀ h,p (miss h)) (yes : ∀ a h,p (hit a h)) :
    p ((Option.casesOn (motive:=fun result => q=result → R) q miss hit) rfl) := by
  exact (Option.casesOn (motive:=fun result => ∀ h : q=result,
    p ((Option.casesOn (motive:=fun value => q=value → R) result miss hit) h)) q no yes) rfl

theorem transport_apply {A R : Type} {q x y : A} (move : x=y) (f : q=x → R) (h : q=y) :
    (Eq.rec (motive:=fun z _ => q=z → R) f move) h=f (h.trans move.symm) := by
  cases move
  rfl

theorem memo_growth {n : Nat} (s : State n) (op : Gate) (a b : Wire s.N) (binary : op≠.xor) :
    Growth s (memo s op a b).state ∧ (memo s op a b).state.N≤s.N+1 := by
  unfold memo
  dsimp only
  refine inspection _ (fun r : Result s _ => Growth s r.state ∧ r.state.N≤s.N+1) _ _ ?_ ?_
  · intro _
    simp only [transport_apply]
    exact ⟨fresh s op _ _ binary,Nat.le_refl _⟩
  · intro _ _
    simp only [transport_apply]
    exact ⟨same s,Nat.le_succ _⟩

theorem calculate_growth {n : Nat} (s : State n) (op : Gate) (a b : Wire s.N) (binary : op≠.xor) :
    Growth s (calculate s op a b).state ∧ (calculate s op a b).state.N≤s.N+1 := by
  unfold calculate
  refine inspection _ (fun r : Result s _ => Growth s r.state ∧ r.state.N≤s.N+1) _ _ ?_ ?_
  · intro _
    simp only [transport_apply]
    exact memo_growth s op a b binary
  · intro _ _
    simp only [transport_apply]
    exact ⟨same s,Nat.le_succ _⟩

end NPFormal.DeletionGateGrowth
