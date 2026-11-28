import NPFormal.CellWidths
import NPFormal.FullAdderBounds
import NPFormal.HalfAdderBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CellWidthCodecs
open GadgetSubstitution MajorityClosure

def prefixRetain (b h : Nat) : Fin b → Fin (b+h) := Fin.castAdd h

theorem prefix_code (b h u : Nat) :
    u%2^b=BitCodes.encode b (project (prefixRetain b h) (TemplateBridge.world (b+h) u)) := by
  have same : TemplateBridge.world b (u%2^b)=
      project (prefixRetain b h) (TemplateBridge.world (b+h) u) := by
    funext i
    change (u%2^b).testBit i.val=u.testBit i.val
    rw [Nat.testBit_mod_two_pow]
    simp [i.isLt]
  have decoded := (BitCodes.equivalence b).encode_decode ⟨u%2^b,Nat.mod_lt _ (by exact Nat.pow_pos (by decide))⟩
  have value := congrArg Fin.val decoded
  change BitCodes.encode b (TemplateBridge.world b (u%2^b))=u%2^b at value
  rw [same] at value
  exact value.symm

theorem encoded_bit {n : Nat} (source : Fin n → Bool) (i : Fin n) :
    (BitCodes.encode n source).testBit i.val=source i := congrFun (BitCodes.decode_encode n source) i

theorem half_wanted (source : Fin 4 → Bool) :
    halfAdder source ↔ HalfAdder.Catalogue4.wanted (BitCodes.encode 4 source)=true := by
  rw [HalfAdder.Catalogue4.wanted,Bool.and_eq_true_iff]
  simp only [decide_eq_true_eq,Nat.beq_eq_true_eq]
  rw [encoded_bit source (⟨0,by decide⟩ : Fin 4),encoded_bit source (⟨1,by decide⟩ : Fin 4),
    encoded_bit source (⟨2,by decide⟩ : Fin 4),encoded_bit source (⟨3,by decide⟩ : Fin 4)]
  exact ⟨fun accepted => ⟨BitCodes.encode_lt 4 source,accepted⟩,fun accepted => accepted.2⟩

theorem full_wanted (source : Fin 5 → Bool) :
    fullAdder source ↔ FullAdder.Catalogue5.wanted (BitCodes.encode 5 source)=true := by
  rw [FullAdder.Catalogue5.wanted,Bool.and_eq_true_iff]
  simp only [decide_eq_true_eq,Nat.beq_eq_true_eq]
  rw [encoded_bit source (⟨0,by decide⟩ : Fin 5),encoded_bit source (⟨1,by decide⟩ : Fin 5),encoded_bit source (⟨2,by decide⟩ : Fin 5),
    encoded_bit source (⟨3,by decide⟩ : Fin 5),encoded_bit source (⟨4,by decide⟩ : Fin 5)]
  exact ⟨fun accepted => ⟨BitCodes.encode_lt 5 source,accepted⟩,fun accepted => accepted.2⟩

/-- The existing adder catalogue contracts, for every helper count and positive lower fiber count. -/
theorem half_lower {h : Nat} (rows : Formula (Fin (4+h))) (q : Nat) (maximum : Option Nat)
    (positive : 0<q)
    (valid : CatalogueBridge.FormulaValid .cnf (List.range (2^(4+h)))
      HalfAdder.Catalogue4.project HalfAdder.Catalogue4.wanted q maximum rows) :
    ∃ row∈rows,3≤row.length :=
  coded_width_lower halfAdder halfAdder_not_closed rows (prefixRetain 4 h)
    HalfAdder.Catalogue4.project HalfAdder.Catalogue4.wanted
    (fun u _ => prefix_code 4 h u) half_wanted q maximum positive valid

theorem full_lower {h : Nat} (rows : Formula (Fin (5+h))) (q : Nat) (maximum : Option Nat)
    (positive : 0<q)
    (valid : CatalogueBridge.FormulaValid .cnf (List.range (2^(5+h)))
      FullAdder.Catalogue5.project FullAdder.Catalogue5.wanted q maximum rows) :
    ∃ row∈rows,3≤row.length :=
  coded_width_lower fullAdder fullAdder_not_closed rows (prefixRetain 5 h)
    FullAdder.Catalogue5.project FullAdder.Catalogue5.wanted
    (fun u _ => prefix_code 5 h u) full_wanted q maximum positive valid

theorem padded_prefix (b h : Nat) :
    CountedFibers.padRetain (prefixRetain b h)=prefixRetain b (h+1) := by
  funext i
  rfl

theorem half_ports : (id : Fin 4 → Fin 4)=prefixRetain 4 0 := by
  funext i
  rfl

theorem full_ports : CountedFibers.reindexRetain FullAdderBounds.permutation CellWidths.fullRetain=
    prefixRetain 5 1 := by
  apply funext
  change ∀ i : Fin 5, FullAdderBounds.permutation.encode (CellWidths.fullRetain i)=Fin.castAdd 1 i
  decide +kernel

theorem half_exact : Counted halfAdder HalfAdderBounds.construction (prefixRetain 4 0) 1 := by
  have counted : Counted halfAdder HalfAdderBounds.construction id 1 := CellWidths.exact .half
  rw [half_ports] at counted
  exact counted

theorem full_exact : Counted fullAdder FullAdderBounds.construction (prefixRetain 5 1) 1 := by
  have counted := CountedFibers.reindexed_counted fullAdder FullAdderBounds.permutation
    (CellWidths.rows .full) CellWidths.fullRetain 1 (CellWidths.exact .full)
  change Counted fullAdder FullAdderBounds.construction
    (CountedFibers.reindexRetain FullAdderBounds.permutation CellWidths.fullRetain) 1 at counted
  rw [full_ports] at counted
  exact counted

theorem half_strict : Counted halfAdder HalfAdderBounds.strictConstruction (prefixRetain 4 1) 2 := by
  have counted := CountedFibers.padded_counted halfAdder HalfAdderBounds.construction (prefixRetain 4 0) 1 half_exact
  rw [padded_prefix] at counted
  exact counted

theorem full_strict : Counted fullAdder FullAdderBounds.strictConstruction (prefixRetain 5 2) 2 := by
  have counted := CountedFibers.padded_counted fullAdder FullAdderBounds.construction (prefixRetain 5 1) 1 full_exact
  rw [padded_prefix] at counted
  exact counted

theorem full_construction_width : ClauseCosts.width FullAdderBounds.construction=3 := by
  change ClauseCosts.width (FiniteCNF.reindex FullAdderBounds.permutation (CellWidths.rows .full))=3
  exact (ClauseCosts.width_substitute (fun v => ⟨FullAdderBounds.permutation.encode v,true⟩)
    (CellWidths.rows .full)).trans (CellWidths.width .full)

theorem half_construction_width : ClauseCosts.width HalfAdderBounds.construction=3 := CellWidths.width .half

theorem full_strict_width : ClauseCosts.width FullAdderBounds.strictConstruction=3 :=
  (ClauseCosts.width_substitute _ FullAdderBounds.construction).trans full_construction_width

theorem half_strict_width : ClauseCosts.width HalfAdderBounds.strictConstruction=3 :=
  (ClauseCosts.width_substitute _ HalfAdderBounds.construction).trans half_construction_width

theorem half_minimum {h : Nat} (rows : Formula (Fin (4+h))) (q : Nat) (maximum : Option Nat)
    (positive : 0<q)
    (valid : CatalogueBridge.FormulaValid .cnf (List.range (2^(4+h)))
      HalfAdder.Catalogue4.project HalfAdder.Catalogue4.wanted q maximum rows) :
    ClauseCosts.width HalfAdderBounds.construction≤ClauseCosts.width rows := by
  rw [half_construction_width]
  obtain ⟨row,member,large⟩ := half_lower rows q maximum positive valid
  exact Nat.le_trans large ((ClauseCosts.width_le rows _).mp (Nat.le_refl _) row member)

theorem full_minimum {h : Nat} (rows : Formula (Fin (5+h))) (q : Nat) (maximum : Option Nat)
    (positive : 0<q)
    (valid : CatalogueBridge.FormulaValid .cnf (List.range (2^(5+h)))
      FullAdder.Catalogue5.project FullAdder.Catalogue5.wanted q maximum rows) :
    ClauseCosts.width FullAdderBounds.construction≤ClauseCosts.width rows := by
  rw [full_construction_width]
  obtain ⟨row,member,large⟩ := full_lower rows q maximum positive valid
  exact Nat.le_trans large ((ClauseCosts.width_le rows _).mp (Nat.le_refl _) row member)

end NPFormal.CellWidthCodecs
