import ColorTableBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ListPaletteDomains
open ColorTableBridge

inductive Domain where
  | empty
  | singleton (color : Fin 3)
  | forbid (color : Fin 3)
  | full
  deriving DecidableEq

def Domain.admits : Domain → Fin 3 → Bool
  | .empty, _ => false
  | .singleton label, c => c==label
  | .forbid label, c => c != label
  | .full, _ => true

def classify : Bool → Bool → Bool → Domain
  | false, false, false => .empty
  | true, false, false => .singleton 0
  | false, true, false => .singleton 1
  | false, false, true => .singleton 2
  | false, true, true => .forbid 0
  | true, false, true => .forbid 1
  | true, true, false => .forbid 2
  | true, true, true => .full

private theorem all_colors : ∀ c : Fin 3,c=0 ∨ c=1 ∨ c=2 := by decide

theorem classifies (mask : Fin 3 → Bool) (c : Fin 3) :
    (classify (mask 0) (mask 1) (mask 2)).admits c=mask c := by
  rcases all_colors c with rfl|rfl|rfl <;>
    cases a : mask 0 <;> cases b : mask 1 <;> cases d : mask 2 <;>
    simp [classify,Domain.admits,a,b,d]

def domain (p : Lists) (v : Fin p.graph.n) : Domain :=
  let row := p.domains v
  classify (row.contains 0) (row.contains 1) (row.contains 2)

theorem member_iff (p : Lists) (v : Fin p.graph.n) (c : Fin 3) :
    c.val ∈ p.domains v ↔ (domain p v).admits c=true := by
  exact List.contains_iff_mem.symm.trans (congrArg (·=true)
    (classifies (fun d => (p.domains v).contains d.val) c).symm).to_iff

def singleton (p : Lists) (v : Fin p.graph.n) : Option (Fin 3) :=
  match domain p v with
  | .singleton c => some c
  | _ => none

theorem singleton_iff (p : Lists) (v : Fin p.graph.n) (c : Fin 3) :
    singleton p v=some c ↔ domain p v=.singleton c := by
  cases h : domain p v <;> simp [singleton,h]

def empty (p : Lists) : Bool := (List.finRange p.graph.n).any (fun v => decide (domain p v=.empty))

theorem empty_iff (p : Lists) : empty p=true ↔ ∃ v,domain p v=.empty := by
  simp [empty,List.any_eq_true]

theorem empty_rejects (p : Lists) (h : empty p=true) (w : Solutions listsProblem p) : False := by
  obtain ⟨v,dead⟩ := (empty_iff p).mp h
  let c : Fin 3 := ⟨w.val v,p.colors v _ (w.property.1 v)⟩
  have hit := (member_iff p v c).mp (w.property.1 v)
  rw [dead] at hit
  cases hit

end NPFormal.ListPaletteDomains
