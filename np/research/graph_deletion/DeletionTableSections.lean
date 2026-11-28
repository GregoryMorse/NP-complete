import TightCoverCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionTableSections
open TightCoverBudget DeletionCliqueBudget

def independent {n q : Nat} {owner : Fin n → Fin q} (edges : Edges n)
    (s : BlockTransversals.Section owner) : Prop :=
  ∀ i j, ¬ adjacent edges (s.val i) (s.val j)

def Sections {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) :=
  {s : BlockTransversals.Section owner // independent edges s}

theorem cover_nonadjacent {n : Nat} (edges : Edges n) (w : Fin n → Bool) (cover : covers edges w)
    {a b : Fin n} (keptA : w a=false) (keptB : w b=false) : ¬ adjacent edges a b := by
  intro link
  rcases link with forward | back
  · have hit := cover (a,b) forward
    simp [keptA,keptB] at hit
  · have hit := cover (b,a) back
    simp [keptA,keptB] at hit

theorem keep_unique {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) (cl : cliques edges owner)
    (w : Fin n → Bool) (cover : covers edges w) {a b : Fin n}
    (keptA : w a=false) (keptB : w b=false) (same : owner a=owner b) : a=b := by
  by_cases h : a=b
  · exact h
  · exact False.elim (cover_nonadjacent edges w cover keptA keptB (cl a b h same))

def select {n q : Nat} (owner : Fin n → Fin q) (w : Fin n → Bool) (fill : TightCoverCNF.Filled owner w)
    (i : Fin q) : {v : Fin n // w v=false ∧ owner v=i} := by
  let test := fun v => decide (w v=false ∧ owner v=i)
  let got := PermutationMatrix.select (finEnumeration n) test (by
    obtain ⟨v,yes,g⟩ := fill i
    exact ⟨v,decide_eq_true ⟨yes,g⟩⟩)
  exact ⟨got.val,of_decide_eq_true got.property⟩

def toSection {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q)
    (w : {w // covers edges w ∧ TightCoverCNF.Filled owner w}) : Sections edges owner :=
  let pick := select owner w.val w.property.2
  ⟨⟨fun i => (pick i).val,fun i => (pick i).property.2⟩,
    fun i j => cover_nonadjacent edges w.val w.property.1 (pick i).property.1 (pick j).property.1⟩

theorem marked_iff {n q : Nat} (owner : Fin n → Fin q) (s : BlockTransversals.Section owner) (v : Fin n) :
    BlockTransversals.mark owner s v=true ↔ v=s.val (owner v) := by
  simp [BlockTransversals.mark]

def ofSection {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) (s : Sections edges owner) :
    {w // covers edges w ∧ TightCoverCNF.Filled owner w} := by
  let w := fun v => !(BlockTransversals.mark owner s.val v)
  refine ⟨w,?_,?_⟩
  · intro (a,b) edge
    cases ha : w a <;> cases hb : w b <;> simp
    have ma : a=s.val.val (owner a) := (marked_iff owner s.val a).mp (by simpa [w] using ha)
    have mb : b=s.val.val (owner b) := (marked_iff owner s.val b).mp (by simpa [w] using hb)
    exact s.property _ _ (ma ▸ mb ▸ Or.inl edge)
  · intro i
    exact ⟨s.val.val i,by simp [w,BlockTransversals.mark_selected],s.val.property i⟩

def codec {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) (cl : cliques edges owner) :
    WitnessEquiv {w // covers edges w ∧ TightCoverCNF.Filled owner w} (Sections edges owner) where
  encode := toSection edges owner
  decode := ofSection edges owner
  decode_encode w := by
    apply Subtype.ext
    funext v
    let got := select owner w.val w.property.2 (owner v)
    apply Bool.eq_iff_iff.mpr
    suffices BlockTransversals.mark owner (toSection edges owner w).val v=true ↔ w.val v=false by
      change (!BlockTransversals.mark owner (toSection edges owner w).val v)=true ↔ w.val v=true
      cases h : w.val v <;> cases hs : BlockTransversals.mark owner (toSection edges owner w).val v <;>
        simp_all
    rw [marked_iff]
    change v=got.val ↔ w.val v=false
    exact ⟨fun eq => eq ▸ got.property.1,
      fun kept => keep_unique edges owner cl w.val w.property.1 kept got.property.1 got.property.2.symm⟩
  encode_decode s := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    let w := ofSection edges owner s
    let got := select owner w.val w.property.2 i
    have kept : BlockTransversals.mark owner s.val got.val=true := by
      simpa [w,ofSection] using got.property.1
    change got.val=s.val.val i
    exact ((marked_iff owner s.val got.val).mp kept).trans (congrArg s.val.val got.property.2)

end NPFormal.DeletionTableSections
