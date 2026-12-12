import FiniteRouteFrontier
import CountRecoverySearch
import RankedProductCNF
import Count21CNFWitnesses
import FixedDecoderCNF

/- The CNF candidate order and selection policy of the laminar rank encoders. -/

namespace NPFormal.RankedCNFPortfolio

open GadgetSubstitution DisjointCNF Count21CNFFrontier FiniteRouteFrontier

structure Layout (count : Nat) where
  n : Nat
  rows : Formula (Fin n)
  codec : WitnessEquiv (Fin count) (Models rows)

def interval (count : Nat) : Layout count :=
  ⟨OrdinalBits.width count, RankedCNF.rows count,
    (RankedCNF.exactCode count).trans (FiniteCNF.formulaWitnesses _ _).symm⟩

def byDigit (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) : Layout radices.prod :=
  ⟨RankedProductCNF.width radices, RankedProductCNF.rows radices,
    RankedProductCNF.rawCode radices live⟩

def recount {a b : Nat} (same : a = b) (layout : Layout a) : Layout b :=
  ⟨layout.n, layout.rows, (WitnessEquiv.finCast same.symm).trans layout.codec⟩

def signature {d : Nat} (layout : Layout d) : Nat × List (List Int) :=
  let signedId := fun l : Signed (Fin layout.n) =>
    let number := Int.ofNat (l.var.val + 1)
    if l.positive then number else -number
  (layout.n, layout.rows.map (List.map signedId))

def shape {d : Nat} (layout : Layout d) : Footprint :=
  let key := signature layout
  ⟨key.1, key.2.length, (key.2.map List.length).sum, FixedDecoderCNF.width key.2⟩

def metricList : List (Footprint → Nat) :=
  [Footprint.variables, Footprint.clauses, Footprint.literals, Footprint.width]

def appendNew {d : Nat} (menu : List (Layout d)) (layout : Layout d) : List (Layout d) :=
  if menu.any (fun old => signature old == signature layout) then menu else menu ++ [layout]

theorem appendNew_represents {d : Nat} (menu : List (Layout d)) (layout : Layout d) :
    ∃ choice ∈ appendNew menu layout, signature choice = signature layout := by
  by_cases duplicate : menu.any (fun old => signature old == signature layout) = true
  · obtain ⟨choice, present, key⟩ := List.any_eq_true.mp duplicate
    exact ⟨choice, by simpa [appendNew, duplicate] using present, eq_of_beq key⟩
  · exact ⟨layout, by simp [appendNew, duplicate], rfl⟩

private def compact21 : Layout 21 := by
  have live : ∀ d ∈ ([3,7] : List Nat), 0 < d := by
    intro d member
    simp at member
    omega
  exact byDigit [3,7] live

private def binary21 : Layout 21 :=
  ⟨6, binary, Count21CNFWitnesses.binaryCodec.trans (FiniteCNF.formulaWitnesses _ _).symm⟩

def exactMenu (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) : List (Layout radices.prod) :=
  let start := appendNew [interval radices.prod] (byDigit radices live)
  if fixed : radices.prod = 21 then
    appendNew start (recount fixed.symm compact21) ++ [recount fixed.symm binary21]
  else start

theorem layout_count {d : Nat} (layout : Layout d) :
    CountCubes.count (evaluate .cnf layout.rows) = d := by
  let entries := FiniteModels.filterEnumeration (CanonicalColumns.columns layout.n)
    (evaluate .cnf layout.rows)
  calc
    _ = entries.values.length := (FiniteModels.filterEnumeration_length _ _).symm
    _ = (finEnumeration d).values.length := witness_count_eq layout.codec.symm entries (finEnumeration d)
    _ = d := by simp [finEnumeration]

structure Tagged (count : Nat) where
  factor : Nat
  strict : 1 < factor
  layout : Layout (count * factor)

def Tagged.codec {d : Nat} (tagged : Tagged d) :
    WitnessEquiv (Fin d × Fin tagged.factor) (Models tagged.layout.rows) :=
  (WitnessEquiv.finProduct d tagged.factor (Nat.lt_trans (by decide : 0 < 1) tagged.strict)).trans tagged.layout.codec

def strictCandidate (count budget : Nat) : Option (Tagged count) :=
  (CountRecoverySearch.choose count budget).map (fun c => ⟨c.factor, c.strict, interval (count*c.factor)⟩)

structure Portfolio (count : Nat) where
  exactLayouts : List (Layout count)
  taggedLayout : Option (Tagged count)

def select {d : Nat} (menu : List (Layout d)) (tagged : Option (Tagged d)) : Portfolio d :=
  ⟨after metricList shape menu,
    match tagged with
    | none => none
    | some plan =>
      if menu.any (fun e => weak metricList (shape e) (shape plan.layout)) then none else some plan⟩

def compile (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) (budget : Nat) :
    Portfolio radices.prod :=
  select (exactMenu radices live) (strictCandidate radices.prod budget)

def infeasible : Portfolio 0 := ⟨[interval 0], none⟩

theorem exact_retained_iff {d : Nat} (menu : List (Layout d)) (tagged : Option (Tagged d)) (a : Layout d) :
    a ∈ (select menu tagged).exactLayouts ↔
      a ∈ menu ∧ ∀ b ∈ menu, strict metricList (shape b) (shape a) = false :=
  after_nondominated metricList shape menu a

theorem exact_covers {d : Nat} (menu : List (Layout d)) (tagged : Option (Tagged d))
    (orig : Layout d) (present : orig ∈ menu) :
    ∃ best ∈ (select menu tagged).exactLayouts, weak metricList (shape best) (shape orig) = true :=
  after_covers metricList shape menu orig present

theorem tagged_retained_iff {d : Nat} (menu : List (Layout d)) (tagged : Tagged d) :
    (select menu (some tagged)).taggedLayout = some tagged ↔
      ∀ e ∈ menu, weak metricList (shape e) (shape tagged.layout) = false := by
  by_cases dominated : menu.any (fun e => weak metricList (shape e) (shape tagged.layout)) = true
  · obtain ⟨e, present, covers⟩ := List.any_eq_true.mp dominated
    have absent : (select menu (some tagged)).taggedLayout = none := by simp [select, dominated]
    rw [absent]
    constructor
    · intro impossible
      cases impossible
    · intro none
      have bad := none e present
      rw [covers] at bad
      cases bad
  · have kept : (select menu (some tagged)).taggedLayout = some tagged := by simp [select, dominated]
    refine ⟨fun _ e present => ?_, fun _ => kept⟩
    apply Bool.eq_false_iff.mpr
    exact List.any_eq_false.mp (Bool.eq_false_iff.mpr dominated) e present

theorem tagged_survivors_suffice {d : Nat} (menu : List (Layout d)) (tagged : Tagged d) :
    (select menu (some tagged)).taggedLayout = some tagged ↔
      ∀ e ∈ (select menu (some tagged)).exactLayouts, weak metricList (shape e) (shape tagged.layout) = false := by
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

end NPFormal.RankedCNFPortfolio
