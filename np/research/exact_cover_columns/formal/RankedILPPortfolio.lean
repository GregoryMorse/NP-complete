import FiniteRouteFrontier
import RankedProductILP

/- Keep the exact Pareto frontier and any strict recovery that improves on it. -/
namespace NPFormal.RankedILPPortfolio

open BinaryILP FiniteRouteFrontier

structure Layout (count : Nat) where
  target : Instance
  codec : WitnessEquiv (Fin count) (Solutions problem target)

def interval (count : Nat) : Layout count :=
  ⟨RankedILPInterval.emit count, RankedILPInterval.code count⟩

def byDigit (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) : Layout radices.prod :=
  ⟨RankedProductILP.emit radices, RankedProductILP.code radices live⟩

def recount {a b : Nat} (same : a = b) (layout : Layout a) : Layout b :=
  ⟨layout.target, (WitnessEquiv.finCast same.symm).trans layout.codec⟩

def signature (p : Instance) : Nat × List (List Int) × List Int × Nat × Nat :=
  (p.n, p.rows.map (fun r => (List.finRange p.n).map r.coefficient),
    rhsData p.rows, p.coefficientBits, p.rhsBits)

def appendNew {d : Nat} (menu : List (Layout d)) (layout : Layout d) : List (Layout d) :=
  if menu.any (fun old => signature old.target == signature layout.target) then menu
  else menu ++ [layout]

theorem appendNew_represents {d : Nat} (menu : List (Layout d)) (layout : Layout d) :
    ∃ choice ∈ appendNew menu layout, signature choice.target = signature layout.target := by
  by_cases duplicate : menu.any (fun old => signature old.target == signature layout.target) = true
  · obtain ⟨choice, present, key⟩ := List.any_eq_true.mp duplicate
    exact ⟨choice, by simpa [appendNew, duplicate] using present, eq_of_beq key⟩
  · exact ⟨layout, by simp [appendNew, duplicate], rfl⟩

def metrics : List (Instance → Nat) :=
  [Instance.n, fun p => p.rows.length, nonzeros, Instance.coefficientBits, Instance.rhsBits, payload]

structure Tagged (count : Nat) where
  factor : Nat
  strict : 1 < factor
  layout : Layout (count * factor)

def Tagged.codec {d : Nat} (tagged : Tagged d) :
    WitnessEquiv (Fin d × Fin tagged.factor) (Solutions problem tagged.layout.target) :=
  (WitnessEquiv.finProduct d tagged.factor (Nat.lt_trans (by decide : 0 < 1) tagged.strict)).trans
    tagged.layout.codec

theorem Tagged.recover {d : Nat} (tagged : Tagged d) :
    ILPCountBounds.models tagged.layout.target / tagged.factor = d := by
  rw [RankedProductILP.count_of_codec tagged.layout.codec, Nat.mul_div_cancel _
    (Nat.lt_trans (by decide : 0 < 1) tagged.strict)]

def strictCandidate (count budget : Nat) : Option (Tagged count) :=
  (CountRecoverySearch.choose count budget).map (fun c => ⟨c.factor, c.strict, interval (count*c.factor)⟩)

structure Portfolio (count : Nat) where
  exactLayouts : List (Layout count)
  taggedLayout : Option (Tagged count)

def select {d : Nat} (menu : List (Layout d)) (tagged : Option (Tagged d)) : Portfolio d :=
  ⟨after metrics Layout.target menu,
    tagged.filter (fun plan => !(menu.any (fun e => weak metrics e.target plan.layout.target)))⟩

theorem exact_retained_iff {d : Nat} (menu : List (Layout d)) (tagged : Option (Tagged d)) (a : Layout d) :
    a ∈ (select menu tagged).exactLayouts ↔
      a ∈ menu ∧ ∀ b ∈ menu, strict metrics b.target a.target = false :=
  after_nondominated metrics Layout.target menu a

theorem exact_covers {d : Nat} (menu : List (Layout d)) (tagged : Option (Tagged d))
    (orig : Layout d) (present : orig ∈ menu) :
    ∃ best ∈ (select menu tagged).exactLayouts, weak metrics best.target orig.target = true :=
  after_covers metrics Layout.target menu orig present

theorem tagged_retained_iff {d : Nat} (menu : List (Layout d)) (tagged : Tagged d) :
    (select menu (some tagged)).taggedLayout = some tagged ↔
      ∀ e ∈ menu, weak metrics e.target tagged.layout.target = false := by
  by_cases covered : menu.any (fun e => weak metrics e.target tagged.layout.target) = true
  · obtain ⟨e, inMenu, below⟩ := List.any_eq_true.mp covered
    have absent : (select menu (some tagged)).taggedLayout = none := by
      simp [select, Option.filter, covered]
    rw [absent]
    constructor
    · intro impossible
      cases impossible
    · intro none
      have bad := none e inMenu
      rw [below] at bad
      cases bad
  · have missing : menu.any (fun e => weak metrics e.target tagged.layout.target) = false :=
      Bool.eq_false_iff.mpr covered
    have kept : (select menu (some tagged)).taggedLayout = some tagged := by
      simp [select, Option.filter, missing]
    exact ⟨fun _ e inMenu => Bool.eq_false_iff.mpr (List.any_eq_false.mp missing e inMenu),
      fun _ => kept⟩

theorem tagged_survivors_suffice {d : Nat} (menu : List (Layout d)) (tagged : Tagged d) :
    (select menu (some tagged)).taggedLayout = some tagged ↔
      ∀ e ∈ (select menu (some tagged)).exactLayouts, weak metrics e.target tagged.layout.target = false := by
  rw [tagged_retained_iff]
  constructor
  · intro no e kept
    exact no e ((exact_retained_iff menu (some tagged) e).mp kept).1
  · intro no e present
    apply Bool.eq_false_iff.mpr
    intro covers
    obtain ⟨best, kept, improves⟩ := exact_covers menu (some tagged) e present
    have yes := weak_trans improves covers
    rw [no best kept] at yes
    cases yes

end NPFormal.RankedILPPortfolio
