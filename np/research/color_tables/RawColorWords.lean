import NPFormal.GraphComplements
import NPFormal.BitCodes
import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RawColorWords

structure Instance where
  graph : SymmetricGraphs.Instance
  palette : Nat

def proper (g : SymmetricGraphs.Instance) (w : Fin g.n → Nat) : Prop :=
  ∀ a b, a.val<b.val → g.adjacent a b=true → w a≠w b

def accepts (p : Instance) (w : Fin p.graph.n → Nat) : Prop :=
  (∀ i,w i<p.palette) ∧ proper p.graph w

def problem : Problem := ⟨Instance,fun p => Fin p.graph.n → Nat,accepts⟩

def three : Problem := ⟨SymmetricGraphs.Instance,fun g => Fin g.n → Nat,fun g => accepts ⟨g,3⟩⟩

def includeThree : ParsimoniousReduction three problem where
  map g := ⟨g,3⟩
  witnesses _ := WitnessEquiv.refl _

def bits (k : Nat) : Nat := BinaryWidths.width (k-1)

theorem palette_fits (k : Nat) (positive : 0<k) : k≤2^bits k := by
  have fit := BinaryWidths.fits (k-1)
  change k-1<2^bits k at fit
  omega

abbrev dimension (p : Instance) : Nat := p.graph.n*bits p.palette

def index (p : Instance) : WitnessEquiv (Fin p.graph.n × Fin (bits p.palette)) (Fin (dimension p)) :=
  WitnessEquiv.finProduct p.graph.n (bits p.palette) (BinaryWidths.positive _)

def read (p : Instance) (w : Fin (dimension p) → Bool) (v : Fin p.graph.n) : Nat :=
  BitCodes.encode (bits p.palette) (fun j => w ((index p).encode (v,j)))

def write (p : Instance) (w : Fin p.graph.n → Nat) (i : Fin (dimension p)) : Bool :=
  let (v,j) := (index p).decode i
  (w v).testBit j.val

theorem read_write (p : Instance) (w : Solutions problem p) (v : Fin p.graph.n) :
    read p (write p w.val) v=w.val v := by
  have cap := w.property.1 v
  have positive : 0<p.palette := Nat.zero_lt_of_lt cap
  have fit := Nat.lt_of_lt_of_le cap (palette_fits _ positive)
  simp only [read,write,(index p).decode_encode]
  exact BitCodes.encode_world (bits p.palette) (w.val v) fit

theorem write_read (p : Instance) (w : Fin (dimension p) → Bool) :
    write p (read p w)=w := by
  funext i
  rcases parts : (index p).decode i with ⟨v,j⟩
  have point : (index p).encode (v,j)=i := by rw [←parts,(index p).encode_decode]
  have bit := congrFun (BitCodes.decode_encode (bits p.palette)
    (fun z => w ((index p).encode (v,z)))) j
  change (read p w v).testBit j.val=w ((index p).encode (v,j)) at bit
  simpa only [write,parts,point] using bit

def rawCodec (p : Instance) :
    WitnessEquiv (Solutions problem p) {w : Fin (dimension p) → Bool // accepts p (read p w)} where
  encode w := ⟨write p w.val,by
    rw [show read p (write p w.val)=w.val from funext (read_write p w)]
    exact w.property⟩
  decode w := ⟨read p w.val,w.property⟩
  decode_encode w := Subtype.ext (funext (read_write p w))
  encode_decode w := Subtype.ext (write_read p w.val)

def Complete (g : SymmetricGraphs.Instance) : Prop :=
  ∀ a b, a.val<b.val → g.adjacent a b=true

instance (g : SymmetricGraphs.Instance) : Decidable (Complete g) := by
  unfold Complete
  infer_instance

theorem complete_palette (p : Instance) (h : Complete p.graph) (w : Solutions problem p) :
    p.graph.n≤p.palette := by
  let map := fun i : Fin p.graph.n => (⟨w.val i,w.property.1 i⟩ : Fin p.palette)
  apply FiniteGraphCounts.retained_vertices map
  intro i j same
  have equal := congrArg Fin.val same
  by_cases unequal : i=j
  · exact unequal
  exfalso
  have distinct : i.val≠j.val := fun h => unequal (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne distinct with left | right
  · exact w.property.2 i j left (h i j left) equal
  · exact w.property.2 j i right (h j i right) equal.symm

end NPFormal.RawColorWords
