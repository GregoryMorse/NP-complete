import NPFormal.GraphSubset.SatIndependentSet
import NPFormal.GraphSubset.OrCubeAttainment
import NPFormal.GraphSubset.SetPackingBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal

open BlockRanks BlockTransversals

/-- Two sets of blocks. Every conflict outside a block joins a bit to a choice. -/
structure Plan where
  n : Nat
  m : Nat
  d : Fin m → Nat
  fits : (Fin n × Bool) → (Σ j, Fin (d j)) → Bool

namespace Plan
variable (p : Plan)
abbrev Left := Fin p.n × Bool
abbrev Right := Σ j, Fin (p.d j)
abbrev Vertex := Sum p.Left p.Right
abbrev Block := Sum (Fin p.n) (Fin p.m)
abbrev Picks := (Fin p.n → Bool) × ((j : Fin p.m) → Fin (p.d j))
abbrev order := p.n*2 + SequentialSlots.size p.m p.d

def ids : WitnessEquiv p.Vertex (Fin p.order) :=
  let bits := ((WitnessEquiv.refl (Fin p.n)).product WitnessEquiv.boolFin).trans
    (WitnessEquiv.finProduct p.n 2 (by decide))
  let rows := orderedBlocks p.m p.d
  let code : WitnessEquiv p.Vertex (Sum (Fin (p.n*2)) (Fin (SequentialSlots.size p.m p.d))) :=
    ⟨Sum.map bits.encode rows.encode, Sum.map bits.decode rows.decode,
     by intro v; cases v <;> simp [bits.decode_encode,rows.decode_encode],
     by intro v; cases v <;> simp [bits.encode_decode,rows.encode_decode]⟩
  code.trans (finSum _ _)

def blocks := finSum p.n p.m
def group : p.Vertex → p.Block := Sum.map Prod.fst Sigma.fst
def owner (v : Fin p.order) := p.blocks.encode (p.group (p.ids.decode v))

def link : p.Vertex → p.Vertex → Bool
  | .inl a, .inl b => a.1 != b.1
  | .inr a, .inr b => a.1 != b.1
  | .inl a, .inr b => p.fits a b
  | .inr a, .inl b => p.fits b a

def host : SymmetricGraphs.Instance where
  n := p.order
  adjacent u v := p.link (p.ids.decode u) (p.ids.decode v)
  symmetric u v := by
    cases p.ids.decode u <;> cases p.ids.decode v <;> simp [link,bne_comm]

theorem within (u v : Fin p.order) (same : p.owner u=p.owner v) :
    p.host.adjacent u v=false := by
  have eq := p.blocks.encode_injective same
  change p.link (p.ids.decode u) (p.ids.decode v)=false
  revert eq
  cases p.ids.decode u <;> cases p.ids.decode v <;> simp [group,link]

def atBlock (x : p.Picks) : p.Block → p.Vertex
  | .inl i => .inl (i,x.1 i)
  | .inr j => .inr ⟨j,x.2 j⟩

def pack (x : p.Picks) : Section p.owner :=
  ⟨fun i => p.ids.encode (p.atBlock x (p.blocks.decode i)),by
    intro i
    have right (b : p.Block) : p.group (p.atBlock x b)=b := by cases b <;> rfl
    simp [owner,p.ids.decode_encode,right,p.blocks.encode_decode]⟩

def read (s : Section p.owner) (b : p.Block) : p.Vertex :=
  p.ids.decode (s.val (p.blocks.encode b))

theorem located (s : Section p.owner) (b : p.Block) : p.group (p.read s b)=b :=
  p.blocks.encode_injective (s.property _)

def field : (b : p.Block) → (v : p.Vertex) → p.group v=b →
    Sum.elim (fun _ => Bool) (fun j => Fin (p.d j)) b
  | .inl _, .inl a, _ => a.2
  | .inr _, .inr a, eq => (Sum.inr.inj eq : a.1=_) ▸ a.2
  | .inl _, .inr _, eq => by contradiction
  | .inr _, .inl _, eq => by contradiction

def unpack (s : Section p.owner) : p.Picks :=
  (fun i => p.field (.inl i) _ (p.located s _),fun j => p.field (.inr j) _ (p.located s _))

theorem restore (s : Section p.owner) (b : p.Block) :
    p.atBlock (p.unpack s) b=p.read s b := by
  have eq := p.located s b
  cases b with
  | inl i =>
    change Sum.inl (i,p.field (.inl i) _ eq)=_
    generalize p.read s (.inl i)=v at *
    rcases v with ⟨a,y⟩|r
    · have h : a=i := Sum.inl.inj eq
      subst i
      rfl
    · contradiction
  | inr j =>
    change Sum.inr (⟨j,p.field (.inr j) _ eq⟩ : p.Right)=_
    generalize p.read s (.inr j)=v at *
    rcases v with a|⟨k,y⟩
    · contradiction
    · have h : k=j := Sum.inr.inj eq
      subst j
      rfl

theorem packed (x : p.Picks) (b : p.Block) : p.read (p.pack x) b=p.atBlock x b := by
  simp [read,pack,p.blocks.decode_encode,p.ids.decode_encode]

def sections : WitnessEquiv p.Picks (Section p.owner) where
  encode := p.pack
  decode := p.unpack
  decode_encode x := by
    have key (b : p.Block) := (p.restore (p.pack x) b).trans (p.packed x b)
    apply Prod.ext
    · funext i
      exact congrArg Prod.snd (Sum.inl.inj (key (.inl i)))
    · funext j
      exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (key (.inr j)))).2
  encode_decode s := by
    apply Subtype.ext
    funext i
    change p.ids.encode (p.atBlock (p.unpack s) (p.blocks.decode i))=s.val i
    rw [restore,read,p.blocks.encode_decode,p.ids.encode_decode]

def legal (x : p.Picks) : Prop :=
  ∀ i j,p.fits (i,x.1 i) ⟨j,x.2 j⟩=true

theorem legal_iff (x : p.Picks) :
    p.legal x ↔ CliqueTransversals.compatible p.host p.owner (p.pack x) := by
  constructor
  · intro h i j ne
    change p.link (p.ids.decode _) (p.ids.decode _)=true
    simp only [pack,p.ids.decode_encode]
    have diff : p.blocks.decode i ≠ p.blocks.decode j := by
      intro eq
      exact ne (by simpa only [p.blocks.encode_decode] using congrArg p.blocks.encode eq)
    revert diff
    unfold legal at h
    cases p.blocks.decode i <;> cases p.blocks.decode j <;>
      simp [atBlock,link,h]
  · intro h i j
    have diff : p.blocks.encode (.inl i) ≠ p.blocks.encode (.inr j) := by
      intro eq
      cases p.blocks.encode_injective eq
    have rule := h _ _ diff
    change p.link (p.read (p.pack x) (.inl i)) (p.read (p.pack x) (.inr j))=true at rule
    rw [packed,packed] at rule
    exact rule

def output : SubsetDuality.Instance := ⟨GraphComplements.complement p.host,p.n+p.m⟩

def witnesses : WitnessEquiv {x // p.legal x}
    (Solutions (SubsetDuality.problem .independent) p.output) :=
  (p.sections.restrict _ _ p.legal_iff).trans
    (CliqueTransversals.independentWitnesses p.host p.owner p.within)
end Plan
end SubsetChoices
