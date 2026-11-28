import NPFormal.SubsetSwitch
import NPFormal.SubsetILPBounds
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.SubsetPolarity
open SubsetDuality SubsetRows SubsetKernels VertexSubsets

inductive Encoding where
  | payload
  | unit
  | identity
  deriving DecidableEq, BEq, Inhabited

def gap (kind : Kind) (p : Instance) : Int :=
  if isCover kind then (p.graph.n : Int)-p.bound else p.bound

def prefixSize (kind : Kind) (p : Instance) (encoding : Encoding) : Nat :=
  if encoding=.identity then 0 else
  if impossible kind p || extreme kind p then 0 else
  if keepCard kind p then
    if (conflicts kind p).length=0 ∧ (encoding=.payload ∨ gap kind p=1) then
      if isCover kind then p.graph.n else 0
    else p.bound.toNat
  else if isCover kind then 0 else
    if (conflicts kind p).length=0 then 0 else p.graph.n

def base (kind : Kind) (p : Instance) : BinaryILP.Instance := SubsetILP.output kind p true

def rowMask (kind : Kind) (p : Instance) (encoding : Encoding) : Fin p.graph.n → Bool :=
  fun i => decide (i.val<prefixSize kind p encoding)

def mask (kind : Kind) (p : Instance) (encoding : Encoding) : Fin (base kind p).n → Bool :=
  fun i => decide (i.val<prefixSize kind p encoding)

def output (kind : Kind) (p : Instance) (encoding : Encoding) : BinaryILP.Instance :=
  BooleanSwitch.prefixOutput (base kind p) (prefixSize kind p encoding)

def reduction (kind : Kind) (encoding : Encoding) : ParsimoniousReduction (problem kind) BinaryILP.problem where
  map p := output kind p encoding
  witnesses p := ((SubsetILP.reduction kind true).witnesses p).trans
    (BooleanSwitch.witnesses (base kind p) (mask kind p encoding))

theorem count_eq (kind : Kind) (p : Instance) (encoding : Encoding)
    [BEq (Solutions BinaryILP.problem (output kind p encoding))]
    [LawfulBEq (Solutions BinaryILP.problem (output kind p encoding))]
    (original : Enumeration (Solutions (problem kind) p))
    (transformed : Enumeration (Solutions BinaryILP.problem (output kind p encoding))) :
    original.values.length=transformed.values.length := by
  let e : WitnessEquiv (Solutions (problem kind) p) (Solutions BinaryILP.problem (output kind p encoding)) :=
    (reduction kind encoding).witnesses p
  exact witness_count_eq e original transformed

theorem dimensions (kind : Kind) (p : Instance) (encoding : Encoding) :
    (output kind p encoding).n=(base kind p).n ∧
    (output kind p encoding).rows.length=(base kind p).rows.length ∧
    BinaryILP.nonzeros (output kind p encoding)=BinaryILP.nonzeros (base kind p) :=
  BooleanSwitch.dimensions (base kind p) (mask kind p encoding)

theorem prefix_identity (kind : Kind) (p : Instance) : prefixSize kind p .identity=0 := by
  simp [prefixSize]

theorem prefix_resolved (kind : Kind) (p : Instance) (resolved : (impossible kind p || extreme kind p)=true)
    (encoding : Encoding) : prefixSize kind p encoding=0 := by
  simp [prefixSize,resolved]

theorem rowMask_card (kind : Kind) (p : Instance) (encoding : Encoding) :
    card (rowMask kind p encoding)=min (prefixSize kind p encoding) p.graph.n := by
  have same : rowMask kind p encoding=FiniteSelections.ofSize p.graph.n (prefixSize kind p encoding) := by
    funext i
    exact (FiniteSelections.ofSize_value p.graph.n (prefixSize kind p encoding) i).symm
  rw [same]
  exact FiniteSelections.ofSize_card_min _ _

theorem base_packed (kind : Kind) (p : Instance) :
    BinaryILP.pack (base kind p).n (base kind p).rows=base kind p := by
  change BooleanSwitch.Packed (base kind p)
  unfold base SubsetILP.output
  simp only [Bool.true_eq,ite_true]
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem zero_prefix_output (kind : Kind) (p : Instance) (encoding : Encoding)
    (zero : prefixSize kind p encoding=0) : output kind p encoding=base kind p := by
  unfold output BooleanSwitch.prefixOutput
  rw [zero]
  have same : (fun i : Fin (base kind p).n => decide (i.val<0))=(fun _ => false) := by
    funext i
    simp
  rw [same,BooleanSwitch.zero_output]
  exact base_packed kind p

theorem identity_output (kind : Kind) (p : Instance) : output kind p .identity=base kind p :=
  zero_prefix_output kind p .identity (prefix_identity kind p)

end NPFormal.SubsetPolarity
