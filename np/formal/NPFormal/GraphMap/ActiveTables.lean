import NPFormal.CSP.CSPCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ActiveTables
open FiniteDomainTables TableLabels

def kept (p : Instance) (t : Table p.n) : Bool :=
  t.tuples.length != combinations p t

def output (p : Instance) : Instance :=
  { p with tables := p.tables.filter (kept p) }

theorem normal (p : Instance) (well : HiddenTableLayout.Normalized p) :
    HiddenTableLayout.Normalized (output p) :=
  fun t seen => well t (List.mem_filter.mp seen).1

theorem typed (p : Instance) (well : WellTyped p) : WellTyped (output p) :=
  fun t seen row present =>
    let original := well t (List.mem_filter.mp seen).1 row present
    ⟨original.shape,original.member⟩

theorem accepts (p : Instance) (normalized : HiddenTableLayout.Normalized p) (typing : WellTyped p)
    (w : Fin p.n → Nat) :
    (problem.valid p w) ↔ (problem.valid (output p) w) := by
  change InDomains p w ∧ InTables p w ↔ InDomains p w ∧ InTables (output p) w
  constructor
  · rintro ⟨domains,all⟩
    exact ⟨domains,fun t seen => all t (List.mem_filter.mp seen).1⟩
  · rintro ⟨domains,active⟩
    refine ⟨domains,?_⟩
    intro t seen
    by_cases full : t.tuples.length=combinations p t
    · exact full_table p t (normalized t seen).2.1 (typing t seen) full ⟨w,domains⟩
    · exact active t (List.mem_filter.mpr ⟨seen,by simp [kept,full]⟩)

def reduction : ParsimoniousReduction CSPCNF.finiteProblem CSPCNF.finiteProblem where
  map p := ⟨⟨output p.val.val,normal p.val.val p.val.property⟩,typed p.val.val p.property⟩
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (accepts p.val.val p.val.property p.property)

end NPFormal.ActiveTables
