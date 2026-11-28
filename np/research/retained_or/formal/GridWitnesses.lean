import GridRows
import AxisModels
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GridWitnesses
open GadgetSubstitution GridRows

def assemble {k r s : Nat} (b : Fin k → Bool) (c : Cell r s) : Variable k r s → Bool :=
  Sum.elim b (Sum.elim (AxisModels.word c.1) (AxisModels.word c.2))

theorem assemble_interpreted {k r s : Nat} (b : Fin k → Bool) (c : Cell r s) : interpreted (assemble b c) c :=
  ⟨(AxisModels.word_interpreted c.1).1,(AxisModels.word_interpreted c.2).1,
    (AxisModels.word_interpreted c.1).2,(AxisModels.word_interpreted c.2).2⟩

def Supported {k r s : Nat} (b : Fin k → Bool) (c : Cell r s) : Prop :=
  ∃ p, portIndex k c=some p ∧ b p=true

def Selection {k r s : Nat} (b : Fin k → Bool) (first : Bool) :=
  {c : Cell r s // Supported b c ∧
    (first=true → ∀ other : Cell r s, Supported b other → GridSelection.cellCode c≤GridSelection.cellCode other)}

def Completion {k r s : Nat} (b : Fin k → Bool) (first : Bool) :=
  {a : Variable k r s → Bool // (∀ i,a (.inl i)=b i) ∧ evaluate .cnf (rows k r s first) a=true}

theorem assemble_accepted {k r s : Nat} (b : Fin k → Bool) (first : Bool) (c : Selection (r:=r) (s:=s) b first) :
    evaluate .cnf (rows k r s first) (assemble b c.val)=true := by
  rw [rows,AxisRows.evaluate_append,Bool.and_eq_true,axes_spec,
    selection_spec _ _ (assemble_interpreted b c.val)]
  exact ⟨⟨(AxisModels.model_iff _).mpr ⟨c.val.1,AxisModels.word_interpreted _⟩,
    (AxisModels.model_iff _).mpr ⟨c.val.2,AxisModels.word_interpreted _⟩⟩,c.property⟩

private theorem accepted_pieces {k r s : Nat} {b : Fin k → Bool} {first : Bool}
    (a : Completion (r:=r) (s:=s) b first) : evaluate .cnf (axisRows k r s) a.val=true ∧
      evaluate .cnf (selectionRows k r s first) a.val=true := by
  simpa only [rows,AxisRows.evaluate_append,Bool.and_eq_true] using a.property.2

private def picked {k r s : Nat} {b : Fin k → Bool} {first : Bool}
    (a : Completion (r:=r) (s:=s) b first) : Cell r s :=
  have axes := (axes_spec a.val).mp (accepted_pieces a).1
  (AxisModels.selected _ axes.1,AxisModels.selected _ axes.2)

private theorem picked_interpreted {k r s : Nat} {b : Fin k → Bool} {first : Bool}
    (a : Completion (r:=r) (s:=s) b first) : interpreted a.val (picked a) := by
  have axes := (axes_spec a.val).mp (accepted_pieces a).1
  have row := AxisModels.selected_interpreted _ axes.1
  have col := AxisModels.selected_interpreted _ axes.2
  exact ⟨row.1,col.1,row.2,col.2⟩

private theorem active_boundary {k r s : Nat} {b : Fin k → Bool} {first : Bool}
    (a : Completion (r:=r) (s:=s) b first) (c : Cell r s) : active a.val (portIndex k c) ↔ Supported b c := by
  simp only [active,Supported,a.property.1]

def witnessed {k r s : Nat} (b : Fin k → Bool) (first : Bool) :
    WitnessEquiv (Selection (r:=r) (s:=s) b first) (Completion (r:=r) (s:=s) b first) where
  encode c := ⟨assemble b c.val,fun _ => rfl,assemble_accepted b first c⟩
  decode a := ⟨picked a,by
    have choose := (selection_spec _ _ (picked_interpreted a) _).mp (accepted_pieces a).2
    exact ⟨(active_boundary a _).mp choose.1,fun exact other hot => choose.2 exact other
      ((active_boundary a _).mpr hot)⟩⟩
  decode_encode c := by
    let a : Completion (r:=r) (s:=s) b first := ⟨assemble b c.val,fun _ => rfl,assemble_accepted b first c⟩
    apply Subtype.ext
    change picked a=c.val
    have selected := picked_interpreted a
    have intended := assemble_interpreted b c.val
    exact Prod.ext ((intended.1 _).mp ((selected.1 _).mpr rfl))
      ((intended.2.1 _).mp ((selected.2.1 _).mpr rfl))
  encode_decode a := by
    apply Subtype.ext
    change assemble b (picked a)=a.val
    funext v
    cases v with
    | inl i => exact (a.property.1 i).symm
    | inr side =>
      have good := picked_interpreted a
      cases side with
      | inl rv => exact (congrFun (AxisModels.unique_word (fun v => a.val (.inr (.inl v)))
          (picked a).1 ⟨good.1,good.2.2.1⟩) rv).symm
      | inr cv => exact (congrFun (AxisModels.unique_word (fun v => a.val (.inr (.inr v)))
          (picked a).2 ⟨good.2.1,good.2.2.2⟩) cv).symm

private def packing (r s : Nat) := WitnessEquiv.finProduct (r+2) (s+2) (by omega)

theorem cellCode_injective {r s : Nat} {a b : Cell r s}
    (same : GridSelection.cellCode a=GridSelection.cellCode b) : a=b :=
  (packing r s).encode_injective (Fin.ext same)

def cellOf {k r s : Nat} (cover : k≤(r+2)*(s+2)) (p : Fin k) : Cell r s :=
  (packing r s).decode (p.castLE cover)

theorem code_of {k r s : Nat} (cover : k≤(r+2)*(s+2)) (p : Fin k) :
    GridSelection.cellCode (cellOf cover p)=p.val :=
  congrArg Fin.val ((packing r s).encode_decode (p.castLE cover))

theorem port_of {k r s : Nat} (cover : k≤(r+2)*(s+2)) (p : Fin k) :
    portIndex k (cellOf cover p)=some p := by
  unfold portIndex
  split
  · exact congrArg some (Fin.ext (code_of cover p))
  · exact False.elim (by rw [code_of] at *; exact ‹¬p.val<k› p.isLt)

theorem code_of_port {k r s : Nat} (c : Cell r s) (p : Fin k)
    (found : portIndex k c=some p) : GridSelection.cellCode c=p.val := by
  unfold portIndex at found
  split at found
  · injection found with eq
    exact congrArg Fin.val eq
  · simp at found

def selectionDecision {k r s : Nat} (b : Fin k → Bool) (cover : k≤(r+2)*(s+2)) :
    WitnessEquiv {p : Fin k // b p=true} (Selection (r:=r) (s:=s) b false) where
  encode p := ⟨cellOf cover p.val,⟨p.val,port_of cover p.val,p.property⟩,by simp⟩
  decode c := by
    have bound : GridSelection.cellCode c.val<k := by
      obtain ⟨p,found,_⟩ := c.property.1
      rw [code_of_port c.val p found]
      exact p.isLt
    refine ⟨⟨GridSelection.cellCode c.val,bound⟩,?_⟩
    obtain ⟨p,found,yes⟩ := c.property.1
    exact (Fin.ext (code_of_port c.val p found) : (⟨GridSelection.cellCode c.val,bound⟩ : Fin k)=p) ▸ yes
  decode_encode p := by apply Subtype.ext; exact Fin.ext (code_of cover p.val)
  encode_decode c := by apply Subtype.ext; exact cellCode_injective (code_of cover _)

def decision {k r s : Nat} (b : Fin k → Bool) (cover : k≤(r+2)*(s+2)) :
    WitnessEquiv {p : Fin k // b p=true} (Completion (r:=r) (s:=s) b false) :=
  (selectionDecision b cover).trans (witnessed b false)

theorem selection_unique {k r s : Nat} {b : Fin k → Bool}
    (a c : Selection (r:=r) (s:=s) b true) : a=c := by
  apply Subtype.ext
  exact cellCode_injective (Nat.le_antisymm (a.property.2 rfl c.val c.property.1)
    (c.property.2 rfl a.val a.property.1))

def selectionExact {k r s : Nat} (b : Fin k → Bool) (cover : k≤(r+2)*(s+2))
    (positive : ∃ p,b p=true) : WitnessEquiv Unit (Selection (r:=r) (s:=s) b true) := by
  let first := GridSelection.earliest b positive
  let c : Selection (r:=r) (s:=s) b true := ⟨cellOf cover first.val,
    ⟨first.val,port_of cover first.val,first.property.1⟩,by
      intro _ other hot
      obtain ⟨p,found,accepted⟩ := hot
      rw [code_of,code_of_port other p found]
      exact first.property.2 p accepted⟩
  exact ⟨fun _ => c,fun _ => (),fun u => by cases u; rfl,selection_unique c⟩

def exactWitnesses {k r s : Nat} (b : Fin k → Bool) (cover : k≤(r+2)*(s+2))
    (positive : ∃ p,b p=true) : WitnessEquiv Unit (Completion (r:=r) (s:=s) b true) :=
  (selectionExact b cover positive).trans (witnessed b true)

theorem reject_empty {k r s : Nat} {b : Fin k → Bool} {first : Bool}
    (empty : ∀ p,b p=false) (a : Completion (r:=r) (s:=s) b first) : False := by
  obtain ⟨p,_,yes⟩ := ((witnessed b first).decode a).property.1
  rw [empty] at yes
  exact Bool.false_ne_true yes

def strictRows (k r s : Nat) : Formula (Sum (Variable k r s) Unit) :=
  substitute (fun v => ⟨.inl v,true⟩) (rows k r s true)

def StrictCompletion {k r s : Nat} (b : Fin k → Bool) :=
  {a : Sum (Variable k r s) Unit → Bool // (∀ i,a (.inl (.inl i))=b i) ∧
    evaluate .cnf (strictRows k r s) a=true}

theorem strict_accepts {k r s : Nat} (a : Sum (Variable k r s) Unit → Bool) :
    evaluate .cnf (strictRows k r s) a=evaluate .cnf (rows k r s true) (fun i => a (.inl i)) := by
  rw [strictRows,evaluate_substitute]
  rfl

def strictSplit {k r s : Nat} (b : Fin k → Bool) :
    WitnessEquiv (StrictCompletion (r:=r) (s:=s) b) (Completion (r:=r) (s:=s) b true × Bool) where
  encode a := (⟨fun i => a.val (.inl i),a.property.1,by
    rw [← strict_accepts]; exact a.property.2⟩,a.val (.inr ()))
  decode pair := ⟨Sum.elim pair.1.val (fun _ => pair.2),pair.1.property.1,by
    rw [strict_accepts]; exact pair.1.property.2⟩
  decode_encode a := by
    apply Subtype.ext
    funext v
    cases v with
    | inl _ => rfl
    | inr u => cases u; rfl
  encode_decode _ := rfl

def strictWitnesses {k r s : Nat} (b : Fin k → Bool) (cover : k≤(r+2)*(s+2))
    (positive : ∃ p,b p=true) : WitnessEquiv (StrictCompletion (r:=r) (s:=s) b) (Unit × Fin 2) :=
  (strictSplit b).trans ((exactWitnesses b cover positive).symm.product WitnessEquiv.boolFin)

end NPFormal.GridWitnesses
