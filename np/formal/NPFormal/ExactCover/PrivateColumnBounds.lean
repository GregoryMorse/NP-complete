import NPFormal.CSP.OneHotTables
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PrivateColumnBounds

/-- Marks of one exact-cover column on a two-row Boolean choice and a local tuple block. -/
structure Column (n : Nat) where
  variableRow : Bool → Bool
  tuple : Fin n → Bool

def agrees {n : Nat} (label : Fin n → Bool) (c : Column n) : Prop :=
  ∀ i,c.variableRow (label i)≠c.tuple i

def separates {n : Nat} (label : Fin n → Bool) (c : Column n) (i : Fin n) : Prop :=
  c.variableRow (!label i)=c.tuple i

def port {n : Nat} (label : Fin n → Bool) (side : Bool) : Column n :=
  ⟨fun x => x==side,fun i => (!label i)==side⟩

theorem port_agrees {n : Nat} (label : Fin n → Bool) (side : Bool) : agrees label (port label side) := by
  intro i
  cases h : label i <;> cases side <;> simp [port,h]

theorem port_separates {n : Nat} (label : Fin n → Bool) (side : Bool) (i : Fin n) :
    separates label (port label side) i := rfl

theorem forced_port {n : Nat} (label : Fin n → Bool) (c : Column n) (ok : agrees label c)
    (i : Fin n) (bad : separates label c i) : c=port label (c.variableRow true) := by
  have diff : c.variableRow false≠c.variableRow true := by
    intro same
    have unchanged : c.variableRow (label i)=c.variableRow (!label i) := by
      cases h : label i <;> simp only [h,Bool.not_true,Bool.not_false, same]
    exact ok i (unchanged.trans bad)
  let q := c.variableRow true
  have first : c.variableRow=(port label q).variableRow := by
    funext x
    cases x <;> cases a : c.variableRow false <;> cases b : c.variableRow true <;> simp_all [q,port]
  have second : c.tuple=(port label q).tuple := by
    funext j
    have rejected := ok j
    rw [first] at rejected
    cases h : label j <;> cases side : q <;> cases set : c.tuple j <;> simp_all [port]
  exact congr (congrArg (Column.mk (n:=n)) first) second

def frequency {n : Nat} (label : Fin n → Bool) (b : Bool) : Nat :=
  ((List.finRange n).filter (fun i => label i==b)).length

def cost {n : Nat} (c : Column n) : Nat :=
  (if c.variableRow false then 1 else 0)+(if c.variableRow true then 1 else 0)+
    ((List.finRange n).filter c.tuple).length

theorem port_cost {n : Nat} (label : Fin n → Bool) (side : Bool) :
    cost (port label side)=1+frequency label (!side) := by
  have masks : (fun i => (!label i)==side)=(fun i => label i==(!side)) := by
    funext i
    cases label i <;> cases side <;> decide
  unfold cost frequency
  change (if false==side then 1 else 0)+(if true==side then 1 else 0)+
    ((List.finRange n).filter (fun i => (!label i)==side)).length=_
  rw [masks]
  cases side <;> rfl

def cheapest {n : Nat} (label : Fin n → Bool) : Bool := if frequency label false≤frequency label true then true else false

theorem cost_minimum {n : Nat} (label : Fin n → Bool) :
    cost (port label (cheapest label))=1+min (frequency label false) (frequency label true) := by
  rw [port_cost]
  by_cases h : frequency label false≤frequency label true
  · rw [cheapest,ite_eq_left h,Nat.min_eq_left h]
    rfl
  · rw [cheapest,ite_eq_right h,Nat.min_eq_right (by omega : frequency label true≤frequency label false)]
    rfl

theorem column_cost_le {n : Nat} (c : Column n) (cs : List (Column n)) (present : c∈cs) :
    cost c≤(cs.map cost).sum := by
  induction cs with
  | nil => contradiction
  | cons k rest ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp present with rfl | inRest
    · omega
    · have lower := ih inRest
      omega

/-- A private collection must pass every agreeing pair and reject each disagreeing pair.
    If the tuple block is inhabited, at least one column is necessary and the
    cheapest single column attains the incidence lower bound. -/
theorem minimum {n : Nat} (label : Fin n → Bool) (first : Fin n) (cs : List (Column n))
    (preserve : ∀ c∈cs,agrees label c) (reject : ∀ i,∃ c∈cs,separates label c i) :
    1≤cs.length ∧ cost (port label (cheapest label))≤(cs.map cost).sum := by
  obtain ⟨c,present,bad⟩ := reject first
  constructor
  · exact List.length_pos_of_mem present
  · have single := column_cost_le c cs present
    rw [forced_port label c (preserve c present) first bad,port_cost] at single
    rw [cost_minimum]
    cases h : c.variableRow true with
    | false =>
      have bound := Nat.min_le_right (frequency label false) (frequency label true)
      simp only [h,Bool.not_false] at single
      omega
    | true =>
      have bound := Nat.min_le_left (frequency label false) (frequency label true)
      simp only [h,Bool.not_true] at single
      omega

end NPFormal.PrivateColumnBounds
