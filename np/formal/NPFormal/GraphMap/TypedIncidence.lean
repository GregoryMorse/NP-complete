import NPFormal.GraphMap.TypedSpine
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.TypedIncidence
open TypedSpine

abbrev Pattern (s : Nat) := Slot s (fun _ => Unit)
abbrev Required (s : Nat) := Fin s → Fin s → Prop

def patternLinks {s : Nat} (req : Required s) : Links (fun _ : Fin s => Unit) :=
  fun i j _ _ => req i j

def Preserves {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V)
    (map : Pattern s → Slot s V) : Prop :=
  ∀ a b,Edge (patternLinks req) a b → Edge links (map a) (map b)

def Agrees {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V)
    (values : (i : Fin s) → V i) : Prop :=
  ∀ i j, i.val<j.val → req i j → links i j (values i) (values j)

def mapValues {s : Nat} {V : Fin s → Type} (values : (i : Fin s) → V i) :
    Pattern s → Slot s V
  | .anchor i => .anchor i
  | .value i _ => .value i (values i)

theorem preserves {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V)
    (values : (i : Fin s) → V i) (agree : Agrees req links values) :
    Preserves req links (mapValues values) := by
  intro a b edge
  cases a <;> cases b
  · exact edge
  · exact edge
  · exact edge
  · exact ⟨edge.1,agree _ _ edge.1 edge.2⟩

theorem anchorImage {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (f : {f : Pattern s → Slot s V // Preserves req links f}) (i : Fin (s+3)) :
    f.val (.anchor i)=.anchor i :=
  anchors_fixed (fun a b h => f.property (.anchor a) (.anchor b) h) i

def valueImage {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (f : {f : Pattern s → Slot s V // Preserves req links f}) (i : Fin s) :
    {v : V i // f.val (.value i ())=.value i v} := by
  have begins := f.property (.anchor (start i)) (.value i ()) rfl
  have ends := f.property (.value i ()) (.anchor (finish i)) rfl
  rw [anchorImage f] at begins ends
  exact readBlock i _ begins ends

def decode {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (f : {f : Pattern s → Slot s V // Preserves req links f}) :
    {values : (i : Fin s) → V i // Agrees req links values} := by
  refine ⟨fun i => (valueImage f i).val,?_⟩
  intro i j ordered relation
  have edge := f.property (.value i ()) (.value j ()) ⟨ordered,relation⟩
  rw [(valueImage f i).property,(valueImage f j).property] at edge
  exact edge.2

def encode {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V)
    (values : {values : (i : Fin s) → V i // Agrees req links values}) :
    {f : Pattern s → Slot s V // Preserves req links f} :=
  ⟨mapValues values.val,preserves req links values.val values.property⟩

theorem decode_encode {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V)
    (values : {values : (i : Fin s) → V i // Agrees req links values}) :
    decode (encode req links values)=values := by
  apply Subtype.ext
  funext i
  have equal := (valueImage (encode req links values) i).property
  change Slot.value i (values.val i)=Slot.value i ((valueImage (encode req links values) i).val) at equal
  cases equal
  rfl

theorem encode_decode {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (f : {f : Pattern s → Slot s V // Preserves req links f}) :
    encode req links (decode f)=f := by
  apply Subtype.ext
  funext x
  cases x with
  | anchor i => exact (anchorImage f i).symm
  | value i marker =>
    cases marker
    exact (valueImage f i).property.symm

def homWitnesses {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V) :
    WitnessEquiv {v : (i : Fin s) → V i // Agrees req links v}
      {f : Pattern s → Slot s V // Preserves req links f} :=
  ⟨encode req links,decode,decode_encode req links,encode_decode⟩

def erase {s : Nat} {V : Fin s → Type} : Slot s V → Pattern s
  | .anchor i => .anchor i
  | .value i _ => .value i ()

theorem map_injective {s : Nat} {V : Fin s → Type} (values : (i : Fin s) → V i) :
    ∀ a b,mapValues values a=mapValues values b → a=b := by
  have left (a : Pattern s) : erase (mapValues values a)=a := by
    cases a with
    | anchor _ => rfl
    | value _ u => cases u; rfl
  intro a b equal
  simpa only [left] using congrArg erase equal

def Reflects {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V)
    (map : Pattern s → Slot s V) : Prop :=
  ∀ a b,Edge links (map a) (map b) → Edge (patternLinks req) a b

theorem reflects {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V)
    (only : ∀ i j a b,links i j a b → req i j) (values : (i : Fin s) → V i) :
    Reflects req links (mapValues values) := by
  intro a b edge
  cases a <;> cases b
  · exact edge
  · exact edge
  · exact edge
  · exact ⟨edge.1,only _ _ _ _ edge.2⟩

theorem hom_injective {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (f : {f : Pattern s → Slot s V // Preserves req links f}) :
    ∀ a b,f.val a=f.val b → a=b := by
  rw [← encode_decode f]
  exact map_injective (decode f).val

theorem hom_induced {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (only : ∀ i j a b,links i j a b → req i j)
    (f : {f : Pattern s → Slot s V // Preserves req links f}) : Reflects req links f.val := by
  rw [← encode_decode f]
  exact reflects req links only (decode f).val

end NPFormal.TypedIncidence
