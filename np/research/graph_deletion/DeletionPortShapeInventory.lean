import DeletionPortRecognition
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionPortShapeInventory
open TightCoverBudget (Edges)
open DeletionFan (Fan)
open DeletionAsymmetricPorts (Layout Vertex Arc start finish)
open DeletionPortRaw (Shape vertices arcs)
open DeletionPortParser (layout vertexName arcName)

def ends {n m : Nat} {p : Fan n} {l : Layout p} (v : Vertex l → Fin m) (a : Arc l) : Fin m × Fin m :=
  (v (start a),v (finish a))

theorem labels_iff {A : Type} {m : Nat} {xs : List A} {label : A → Fin m} :
    DeletionFiniteLabels.Certified xs label ↔ (xs.map label).Perm (List.finRange m) := by
  constructor
  · intro valid
    apply (List.perm_ext_iff_of_nodup valid.distinct (List.nodup_finRange m)).mpr
    intro i
    exact ⟨fun _ => List.mem_finRange i,fun _ => valid.complete i⟩
  · intro order
    exact ⟨order.nodup_iff.mpr (List.nodup_finRange m),fun i => order.mem_iff.mpr (List.mem_finRange i)⟩

private theorem all_slots {A : Type} (xs : List A) : (List.finRange xs.length).map xs.get = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

theorem from_shape {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (valid : Shape l raw v a) :
    ((vertices l).map v).Perm (List.finRange m) ∧ ((arcs l).map (ends v)).Perm raw := by
  have ranked := (labels_iff.mp valid.arcLabels).map raw.get
  rw [all_slots,List.map_map] at ranked
  have equal : raw.get ∘ a = ends v := funext valid.endpoint
  rw [equal] at ranked
  exact ⟨labels_iff.mp valid.vertexLabels,ranked⟩

theorem to_shape {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (simple : raw.Nodup)
    (vertexTape : ((vertices l).map v).Perm (List.finRange m))
    (arcTape : ((arcs l).map (ends v)).Perm raw) (lookup : ∀ e, raw.get (a e) = ends v e) :
    Shape l raw v a := by
  have mapped : (((arcs l).map a).map raw.get).Nodup := by
    rw [List.map_map,show raw.get ∘ a = ends v from funext lookup]
    exact arcTape.nodup_iff.mpr simple
  refine ⟨labels_iff.mpr vertexTape,⟨?_,?_⟩,lookup⟩
  · exact (List.pairwise_map.mp mapped).imp (fun ne eq => ne (congrArg raw.get eq))
  · intro j
    obtain ⟨e,member,found⟩ := List.mem_map.mp (arcTape.mem_iff.mpr (List.get_mem raw j))
    have same := (lookup e).trans found
    exact List.mem_map.mpr ⟨e,member,Fin.ext (simple.eq_of_getElem_eq (a e).isLt j.isLt same)⟩

theorem parser_inventories_iff {m : Nat} (raw : Edges m) (live : 0 < raw.length) (simple : raw.Nodup) :
    Shape (layout raw) raw (vertexName raw) (arcName raw live) ↔
      ((vertices (layout raw)).map (vertexName raw)).Perm (List.finRange m) ∧
      ((arcs (layout raw)).map (ends (vertexName raw))).Perm raw := by
  refine ⟨from_shape,?_⟩
  rintro ⟨vertexTape,arcTape⟩
  apply to_shape simple vertexTape arcTape
  intro a
  have member : ends (vertexName raw) a ∈ raw :=
    arcTape.mem_iff.mp (List.mem_map.mpr ⟨a,DeletionPortRaw.arc_member _ a,rfl⟩)
  have fits : raw.idxOf (vertexName raw (start a),vertexName raw (finish a)) < raw.length :=
    List.idxOf_lt_length_of_mem member
  unfold arcName
  rw [dite_eq_left fits]
  exact List.getElem_idxOf fits

/-- The directed branch of Python's inventory test, expressed on in-range labels. -/
def inventoryMatch {m : Nat} (raw : Edges m) (vs : List (Fin m)) (es : Edges m) : Prop :=
  vs.length = m ∧ (∀ v, v ∈ vs) ∧ es.Nodup ∧ (∀ e, e ∈ es ↔ e ∈ raw)

private theorem cover_tape {A : Type} [BEq A] [LawfulBEq A] {xs ys : List A} (unique : xs.Nodup)
    (same : xs.length = ys.length) (includes : ∀ a ∈ xs, a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons b tail => simp at same
  | cons a tail ih =>
    obtain ⟨outside,nodup⟩ := List.nodup_cons.mp unique
    have order := List.perm_cons_erase (includes a List.mem_cons_self)
    have length := same.trans order.length_eq
    have smaller : tail.length = (ys.erase a).length := by
      simp only [List.length_cons] at length
      omega
    have remaining : ∀ b ∈ tail, b ∈ ys.erase a := by
      intro b member
      have different : b ≠ a := fun eq => outside (eq ▸ member)
      exact (List.mem_erase_of_ne different).mpr (includes b (List.mem_cons_of_mem _ member))
    exact (List.Perm.cons a (ih nodup smaller remaining)).trans order.symm

theorem matches_iff {m : Nat} {raw : Edges m} {vs : List (Fin m)} {es : Edges m} (simple : raw.Nodup) :
    inventoryMatch raw vs es ↔ vs.Perm (List.finRange m) ∧ es.Perm raw := by
  constructor
  · rintro ⟨size,total,distinct,members⟩
    have equal : (List.finRange m).length = vs.length := by simpa using size.symm
    exact ⟨(cover_tape (List.nodup_finRange m) equal (fun i _ => total i)).symm,
      (List.perm_ext_iff_of_nodup distinct simple).mpr members⟩
  · rintro ⟨vertexTape,arcTape⟩
    exact ⟨vertexTape.length_eq.trans List.length_finRange,
      fun i => vertexTape.mem_iff.mpr (List.mem_finRange i),arcTape.nodup_iff.mpr simple,
      fun _ => arcTape.mem_iff⟩

theorem parser_matches_iff {m : Nat} (raw : Edges m) (live : 0 < raw.length) (simple : raw.Nodup) :
    Shape (layout raw) raw (vertexName raw) (arcName raw live) ↔
      inventoryMatch raw ((vertices (layout raw)).map (vertexName raw))
        ((arcs (layout raw)).map (ends (vertexName raw))) :=
  (parser_inventories_iff raw live simple).trans (matches_iff simple).symm

theorem link_iff {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (valid : Shape l raw v a) (u w : Fin m) :
      (u,w) ∈ raw ↔ ∃ e, v (start e) = u ∧ v (finish e) = w := by
  have tape := (from_shape valid).2
  constructor
  · intro member
    obtain ⟨e,_,found⟩ := List.mem_map.mp (tape.mem_iff.mpr member)
    exact ⟨e,congrArg Prod.fst found,congrArg Prod.snd found⟩
  · rintro ⟨e,left,right⟩
    exact tape.mem_iff.mp (List.mem_map.mpr ⟨e,DeletionPortRaw.arc_member _ e,Prod.ext left right⟩)

end NPFormal.DeletionPortShapeInventory
