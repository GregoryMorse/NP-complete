import DeletionPortWholeScanConverse
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionPortWholeScanCheck
open TightCoverBudget (Edges)
open DeletionPortParser (pairs layout vertexName arcName used incoming outgoing)
open DeletionPortScanConditions (entry exit)
open DeletionPortWholeScan (scanVertices scanArcs)
open DeletionPortWholeScanConverse (Roles shape_iff_scan)
open DeletionPortShapeInventory (inventoryMatch)

def roleCheck {m : Nat} (raw : Edges m) : Bool :=
  let indices := List.finRange (pairs raw).length
  ((List.finRange m).all fun v => used (pairs raw) v || indices.any (fun i => indices.any (fun j =>
      decide (i ≠ j ∧ incoming raw v = [exit raw i] ∧ outgoing raw v = [entry raw j])))) &&
    (indices.all fun i => (outgoing raw (exit raw i)).all fun v =>
      !(used (pairs raw) v) || indices.any (fun j => decide (i ≠ j ∧ v = entry raw j)))

private theorem flipped (b : Bool) : (!b) = true ↔ b = false := by cases b <;> simp

theorem role_check_iff {m : Nat} (raw : Edges m) : roleCheck raw = true ↔ Roles raw := by
  simp only [roleCheck,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_finRange,forall_const,
    true_and,Bool.or_eq_true,flipped,decide_eq_true_eq]
  constructor
  · intro ⟨detours,direction⟩
    exact ⟨fun v free => (detours v).resolve_left (by simp [free]),
      fun i v busy link => (direction i v link).resolve_left (by simp [busy])⟩
  · intro roles
    exact ⟨fun v => by
      cases occupied : used (pairs raw) v
      · exact Or.inr (roles.detour v occupied)
      · exact Or.inl rfl,
      fun i v link => by
        cases occupied : used (pairs raw) v
        · exact Or.inl rfl
        · exact Or.inr (roles.direct i v occupied link)⟩

def inventoryCheck {m : Nat} (raw : Edges m) (vs : List (Fin m)) (es : Edges m) : Bool :=
  decide (vs.length = m) && ((List.finRange m).all fun v => decide (v ∈ vs)) &&
    decide es.Nodup && (es.all fun e => decide (e ∈ raw)) && (raw.all fun e => decide (e ∈ es))

theorem inventory_check_iff {m : Nat} (raw : Edges m) (vs : List (Fin m)) (es : Edges m) :
    inventoryCheck raw vs es = true ↔ inventoryMatch raw vs es := by
  simp only [inventoryCheck,inventoryMatch,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    decide_eq_true_eq,and_assoc]
  exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ =>
    ⟨fun ⟨forward,back⟩ e => ⟨forward e,back e⟩,fun exactSets =>
      ⟨fun e => (exactSets e).mp,fun e => (exactSets e).mpr⟩⟩)))

def scanCheck {m : Nat} (raw : Edges m) : Bool :=
  roleCheck raw && inventoryCheck raw (scanVertices raw) (scanArcs raw)

theorem scan_check_iff {m : Nat} (raw : Edges m) (live : 0 < raw.length) (simple : raw.Nodup) :
    scanCheck raw = true ↔ DeletionPortScanConditions.PortShape raw live := by
  simp only [scanCheck,Bool.and_eq_true,role_check_iff,inventory_check_iff]
  exact (shape_iff_scan raw live simple).symm

theorem scan_check_agrees {m : Nat} (raw : Edges m) (live : 0 < raw.length) (simple : raw.Nodup) :
    scanCheck raw = DeletionPortRaw.checkShape (layout raw) raw (vertexName raw) (arcName raw live) := by
  have equivalent := (scan_check_iff raw live simple).trans
    (DeletionPortRecognition.check_shape_iff (layout raw) raw (vertexName raw) (arcName raw live)).symm
  cases a : scanCheck raw <;> cases b : DeletionPortRaw.checkShape (layout raw) raw (vertexName raw) (arcName raw live) <;>
    simp [a,b] at equivalent ⊢

end NPFormal.DeletionPortWholeScanCheck
