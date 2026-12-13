import CliqueFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal
open FiniteRegions OrCubeBounds LocalTupleClauses LocalTupleGraph
namespace CliqueCost

variable (p : CNF)

abbrev Choice := Option (Index p)

def raw : Choice p → SubsetDuality.Instance
  | none => free p
  | some i => doubled p i

def plan (u : Index p) : Choice p × Choice p :=
  let d := width p u
  let v := sizes p 0
  if d≤2 then (some u,some u)
  else if (d=3 ∧ v<15) ∨ (d=4 ∧ v<13) then (none,some u)
  else (none,none)

def select : Choice p × Choice p :=
  if ([] : List (Literal p.n))∈clauses p then (none,none)
  else if h : domain p≠[] then plan p ((domain p).minOn (width p) h)
  else (none,none)

def Fits (k : Choice p) (v e : Nat) : Prop :=
  size (raw p k)≤v ∧ links (raw p k)≤e

def Reaches (choices : Choice p × Choice p) (v e : Nat) : Prop :=
  Fits p choices.1 v e ∨ Fits p choices.2 v e

def Separated (choices : Choice p × Choice p) : Prop :=
  choices.1=choices.2 ∨
    (size (raw p choices.1)<size (raw p choices.2) ∧
     links (raw p choices.2)<links (raw p choices.1))

theorem planProof (u : Index p) (pos : 0<width p u) :
    Reaches p (plan p u) (size (free p)) (links (free p)) ∧
    Reaches p (plan p u) (size (doubled p u)) (links (doubled p u)) ∧
    Separated p (plan p u) := by
  have n : size (base p)=sizes p 0 := order p true 0
  have h := shortWins p u pos
  have j := three p u
  have k := four p u
  have b := wide p u
  simp only [plan]
  split
  · next le =>
    have both := h le
    exact ⟨Or.inl ⟨both.1,Nat.le_of_lt both.2⟩,
      Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩,Or.inl rfl⟩
  · next gt =>
    split
    · next wins =>
      refine ⟨Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩,Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩,Or.inr ?_⟩
      rcases wins with ⟨eq,small⟩|⟨eq,small⟩
      · exact ⟨(j eq).1,(j eq).2.1.mpr (n.symm ▸ small)⟩
      · exact ⟨(k eq).1,(k eq).2.1.mpr (n.symm ▸ small)⟩
    · next lost =>
      refine ⟨Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩,Or.inl ?_,Or.inl rfl⟩
      change size (free p)≤size (doubled p u) ∧ links (free p)≤links (doubled p u)
      rcases (by omega : width p u=3 ∨ width p u=4 ∨ 5≤width p u) with a|a|a
      · have key := j a; omega
      · have key := k a; omega
      · have key := b a; omega

theorem reachedLater (k : Choice p × Choice p) {a b v e : Nat}
    (h : Reaches p k a b) (nodes : a≤v) (cost : b≤e) : Reaches p k v e := by
  rcases h with q|q
  · exact Or.inl ⟨Nat.le_trans q.1 nodes,Nat.le_trans q.2 cost⟩
  · exact Or.inr ⟨Nat.le_trans q.1 nodes,Nat.le_trans q.2 cost⟩

theorem nonzero (live : ([] : List (Literal p.n))∉clauses p) (u : Index p) : 0<width p u :=
  List.length_pos_iff.mpr (fun zero => live (zero ▸ (List.get_mem (clauses p) u : row p u∈clauses p)))

theorem endpoints : Separated p (select p) := by
  unfold select
  split
  · exact Or.inl rfl
  · next live =>
    split
    · exact (planProof p _ (nonzero p live _)).2.2
    · exact Or.inl rfl

theorem coverInternal (live : ([] : List (Literal p.n))∉clauses p)
    (f : Family p) (c : Index p → Nat) (pos : ∀ i,0<c i)
    (law : ∀ i,Uniform (f i) (c i)) (strict : ∃ j,2≤c j) :
    Reaches p (select p) (Nodes p f) (edgesOf p f) := by
  have has : domain p≠[] := List.ne_nil_of_mem (List.mem_finRange strict.choose)
  let u := (domain p).minOn (width p) has
  have best : Shortest p u := fun j =>
    List.apply_minOn_le_of_mem (f:=width p) (List.mem_finRange j)
  have both := narrowest p u best f c pos law strict
  have reaches := (planProof p u (nonzero p live u)).2.1
  simp only [select,ite_eq_right live,dite_eq_left has]
  exact reachedLater p _ reaches both.1 both.2

theorem coverExternal (live : ([] : List (Literal p.n))∉clauses p)
    (f : Family p) (law : ∀ i,Uniform (f i) 1) (t extra : Nat) (two : 2≤t) :
    Reaches p (select p) (Nodes p f+t) (edgesOf p f+t*Nodes p f+extra) := by
  obtain ⟨a,b⟩ := external p f law t extra two
  apply reachedLater p _ _ a b
  simp only [select,ite_eq_right live]
  split
  · exact (planProof p _ (nonzero p live _)).1
  · exact Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem minimize {v e : Nat} (h : Reaches p (select p) v e) :
    size (raw p (select p).1)≤v ∧ links (raw p (select p).2)≤e := by
  rcases endpoints p with same|sep
  · unfold Reaches Fits at h
    rw [same] at h ⊢
    exact h.elim id id
  · rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> omega

end CliqueCost
end SubsetChoices
