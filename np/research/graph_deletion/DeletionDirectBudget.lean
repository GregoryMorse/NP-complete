import TightCoverCNF
import NPFormal.Numeric.SmallOnes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionDirectBudget
open TightCoverBudget

/-- The branch containing the first literal comes first, as in Python's
    combinations iterator. Indices are chosen even if two literals coincide. -/
def groups {A : Type} : Nat → List A → List (List A)
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,x::xs => (groups k xs).map (x :: ·) ++ groups (k+1) xs

theorem group_spec {A : Type} (xs : List A) (k : Nat) (ys : List A) :
    ys∈groups k xs ↔ ys.Sublist xs ∧ ys.length=k := by
  induction xs generalizing k ys with
  | nil =>
    cases k <;> cases ys <;> simp [groups]
  | cons x xs ih =>
    cases k with
    | zero => cases ys <;> simp [groups,List.nil_sublist]
    | succ k =>
      constructor
      · intro member
        rcases List.mem_append.mp member with withHead | without
        · obtain ⟨zs,h,rfl⟩ := List.mem_map.mp withHead
          have p := (ih k zs).mp h
          exact ⟨p.1.cons_cons x,congrArg (·+1) p.2⟩
        · have p := (ih (k+1) ys).mp without
          exact ⟨p.1.cons x,p.2⟩
      · rintro ⟨sub,len⟩
        cases sub with
        | cons _ h => exact List.mem_append_right _ ((ih _ _).mpr ⟨h,len⟩)
        | cons_cons _ h =>
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_,(ih _ _).mpr ⟨h,Nat.succ.inj len⟩,rfl⟩)

theorem group_count {A : Type} (xs : List A) (k : Nat) :
    (groups k xs).length=SmallOnes.binomial xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [groups,SmallOnes.binomial,ih,Nat.add_comm]

theorem group_nodup {A : Type} {xs : List A} (distinct : xs.Nodup) (k : Nat) :
    (groups k xs).Nodup := by
  induction xs generalizing k with
  | nil => cases k <;> simp [groups]
  | cons x xs ih =>
    cases k with
    | zero => simp [groups]
    | succ k =>
      have shape := List.nodup_cons.mp distinct
      apply List.pairwise_append.mpr
      refine ⟨(ih shape.2 k).map _ (by simp),ih shape.2 (k+1),?_⟩
      intro ys first zs second same
      obtain ⟨rest,_,rfl⟩ := List.mem_map.mp first
      have member : x∈zs := same ▸ List.mem_cons_self
      exact shape.1 (((group_spec _ _ _).mp second).1.subset member)

theorem group_map {A B : Type} (f : A → B) (xs : List A) (k : Nat) :
    groups k (xs.map f)=(groups k xs).map (List.map f) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x rest ih => cases k <;> simp [groups,ih,List.map_map,Function.comp_def]

theorem group_exists {A : Type} (pred : A → Bool) (xs : List A) (k : Nat) :
    (∃ s∈groups k xs,s.all pred=true) ↔ k≤(xs.filter pred).length := by
  induction xs generalizing k with
  | nil => cases k <;> simp [groups]
  | cons x xs ih =>
    cases k with
    | zero => simp [groups]
    | succ k =>
      simp only [groups,List.mem_append,List.mem_map]
      constructor
      · rintro ⟨s,(⟨r,hr,rfl⟩|tail),good⟩
        · have facts := (Bool.and_eq_true _ _).mp good
          have count := (ih k).mp ⟨r,hr,facts.2⟩
          simp [List.filter_cons,facts.1]; omega
        · have count := (ih (k+1)).mp ⟨s,tail,good⟩
          cases h : pred x <;> simp [List.filter_cons,h] <;> omega
      · intro many
        cases h : pred x
        · have count : k+1≤(xs.filter pred).length := by simpa [List.filter_cons,h] using many
          obtain ⟨s,mem,good⟩ := (ih (k+1)).mpr count
          exact ⟨s,Or.inr mem,good⟩
        · have count : k≤(xs.filter pred).length := by simp [List.filter_cons,h] at many; omega
          obtain ⟨s,mem,good⟩ := (ih k).mpr count
          exact ⟨x::s,Or.inl ⟨s,mem,rfl⟩,by simp [h,good]⟩

def negate {n : Nat} (l : Literal n) : Literal n := ⟨l.index,!l.positive⟩

def direct {n : Nat} (slots : List (Literal n)) (k : Nat) : CNF :=
  ⟨n,(groups (k+1) slots).map (List.map negate)⟩

theorem row_false {n : Nat} (xs : List (Literal n)) (w : Fin n → Bool) :
    (xs.map negate).any (fun l => l.eval w)=false ↔
      xs.all (fun l => l.eval w)=true := by
  have flip (l : Literal n) :
      (negate l).eval w = !l.eval w := by
    cases l with | mk i b => cases b <;> simp [negate,Literal.eval]
  induction xs with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons,List.any_cons,flip,Bool.or_eq_false_iff,Bool.not_eq_false',
      ih,List.all_cons,Bool.and_eq_true]

theorem correct {n : Nat} (slots : List (Literal n)) (k : Nat) (w : Fin n → Bool) :
    (direct slots k).Satisfied w ↔ (slots.filter (fun l => l.eval w)).length≤k := by
  have sat := PalomarBridge.satisfied_iff_all (direct slots k) w
  change _ ↔ ((groups (k+1) slots).map (List.map negate)).all
    (fun row => row.any fun l => l.eval w)=true at sat
  rw [sat,List.all_map,List.all_eq_true]
  have miss := group_exists (fun l : Literal n => l.eval w) slots (k+1)
  constructor
  · intro h
    by_cases good : (slots.filter (fun l => l.eval w)).length≤k
    · exact good
    · obtain ⟨r,found,a⟩ := miss.mpr (by omega)
      have accepted := h r found
      have bad := (row_false r w).mpr a
      change (r.map negate).any (fun l => l.eval w)=true at accepted
      rw [bad] at accepted
      cases accepted
  · intro h r member
    change (r.map negate).any (fun l => l.eval w)=true
    cases b : (r.map negate).any (fun l => l.eval w)
    · exfalso
      have impossible := miss.mp ⟨r,member,(row_false r w).mp b⟩
      omega
    · rfl

def slots (n : Nat) : List (Literal n) := (List.finRange n).map (fun i => ⟨i,true⟩)

def output (n k : Nat) : CNF := direct (slots n) k

theorem valid (n k : Nat) (w : Fin n → Bool) : (output n k).Satisfied w ↔ selectedCount w≤k := by
  change (direct (slots n) k).Satisfied w ↔ _
  rw [correct]
  simp [slots,List.filter_map,Function.comp_def,Literal.eval,selectedCount]

def witnesses (n k : Nat) :
    WitnessEquiv {w // selectedCount (n:=n) w≤k} (Solutions satProblem (output n k)) :=
  (WitnessEquiv.refl _).restrict _ _ (fun w => (valid n k w).symm)

theorem lengths {n : Nat} (lits : List (Literal n)) (k : Nat) :
    (direct lits k).clauses.map List.length=
      List.replicate (SmallOnes.binomial lits.length (k+1)) (k+1) := by
  change ((groups (k+1) lits).map (List.map negate)).map List.length=_
  rw [List.map_map]
  simp only [Function.comp_def,List.length_map]
  rw [List.map_congr_left (fun row h => (group_spec _ _ _).mp h |>.2),List.map_const',group_count]

theorem sizes (n k : Nat) :
    (output n k).n=n ∧ (output n k).clauses.length=SmallOnes.binomial n (k+1) ∧
      ((output n k).clauses.map List.length).sum=(k+1)*SmallOnes.binomial n (k+1) := by
  have shape := lengths (slots n) k
  rw [show (slots n).length=n by simp [slots]] at shape
  refine ⟨rfl,?_,?_⟩
  · simpa [output] using congrArg List.length shape
  · rw [show (output n k).clauses.map List.length=_ from shape,List.sum_replicate_nat,Nat.mul_comm]

theorem width (n k : Nat) :
    TightCoverCNF.width (output n k)=if SmallOnes.binomial n (k+1)=0 then 0 else k+1 := by
  have shape := lengths (slots n) k
  rw [show (slots n).length=n by simp [slots]] at shape
  have maximum (b d : Nat) : (List.replicate b d).foldr max 0=if b=0 then 0 else d := by
    induction b with
    | zero => rfl
    | succ a ih => by_cases empty : a=0 <;> simp [List.replicate_succ,ih,empty]
  unfold TightCoverCNF.width
  rw [show (output n k).clauses.map List.length=_ from shape,maximum]

def narrow (n k : Nat) : NumericRoutes.threeSatProblem.Instance := TypedCNF.exactPrefix.map (output n k)

theorem narrow_sizes (n k : Nat) :
    let out := (narrow n k).val
    let b := SmallOnes.binomial n (k+1)
    let s := b*(k-2)
    out.n=n+s ∧ out.clauses.length=b+3*s ∧ (out.clauses.map List.length).sum=(k+1)*b+6*s := by
  let f := output n k
  let source := PalomarBridge.formula f
  let b := SmallOnes.binomial n (k+1)
  have raw := sizes n k
  have shape : source.map List.length=List.replicate b (k+1) := by
    have h := lengths (slots n) k
    rw [show (slots n).length=n by simp [slots]] at h
    simpa [source,f,output,PalomarBridge.formula,List.map_map,Function.comp_def] using h
  have m : source.length=b := by simpa [source,f,PalomarBridge.formula] using raw.2.1
  have lit : FlatCompiler.literals source=(k+1)*b := by
    rw [FlatCompiler.literals,shape,List.sum_replicate_nat,Nat.mul_comm]
  have splits : FlatCompiler.auxiliaries source=b*(k-2) := by
    have mapped : source.map FlatCompiler.extra=(source.map List.length).map (fun l => l-3) := by
      rw [List.map_map]
      rfl
    rw [FlatCompiler.auxiliaries,mapped,shape,List.map_replicate,List.sum_replicate_nat]
    congr 1
  have sizes := TypedCNF.exact_shape f
  change _=f.n+FlatCompiler.auxiliaries source ∧ _=source.length+3*FlatCompiler.auxiliaries source ∧
    _=FlatCompiler.literals source+6*FlatCompiler.auxiliaries source at sizes
  rw [show f.n=n from raw.1,m,lit,splits] at sizes
  exact sizes

end NPFormal.DeletionDirectBudget
