import PortSplice
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortCodec
open GuardedClauses GuardedUniqueness HamiltonianMatrix PermutationMatrix PortSplice PortTraversal

abbrev Arc {n : Nat} (adjacent : Fin n → Fin n → Bool) := fun u v => adjacent u v=true
abbrev RootedTour {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool) :=
  {p : Permutation n // Rooted large p.val ∧ Traversal adjacent p.val}

structure Skeleton {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool) where
  inside : List (Fin n)
  via : Fin n → Option (Fin n)
  uniqueBase : (zero n large :: inside).Nodup
  edges : Chain (link (Arc adjacent) via) (zero n large) (zero n large) inside
  separate : ∀ a ∈ zero n large :: inside,∀ b,via a=some b → b ∉ zero n large :: inside
  uniqueDetours : ∀ a ∈ zero n large :: inside,∀ b ∈ zero n large :: inside,
    ∀ c,via a=some c → via b=some c → a=b
  complete : ∀ x,x ∈ zero n large :: inside ∨ ∃ v ∈ zero n large :: inside,via v=some x

def Skeleton.word {n : Nat} {large : 2≤n} {adjacent : Fin n → Fin n → Bool}
    (s : Skeleton large adjacent) : List (Fin n) :=
  insert s.via (zero n large :: s.inside)

theorem Skeleton.word_length {n : Nat} {large : 2≤n} {adjacent : Fin n → Fin n → Bool}
    (s : Skeleton large adjacent) : s.word.length=n :=
  order_length s.word (nodup_insert s.via _ s.uniqueBase s.separate s.uniqueDetours)
    (fun x => (mem_insert s.via _ x).mpr (s.complete x))

def Skeleton.build {n : Nat} {large : 2≤n} {adjacent : Fin n → Fin n → Bool}
    (s : Skeleton large adjacent) : RootedTour large adjacent :=
  PortSplice.compile large adjacent s.via s.inside s.uniqueBase s.edges s.separate s.uniqueDetours s.complete

theorem Skeleton.read {n : Nat} {large : 2≤n} {adjacent : Fin n → Fin n → Bool}
    (s : Skeleton large adjacent) (i : Fin n) : s.build.val.val i=s.word[i.val]'(by rw [s.word_length]; exact i.isLt) :=
  rfl

def Skeleton.consecutive {n : Nat} {large : 2≤n} {adjacent : Fin n → Fin n → Bool}
    (s : Skeleton large adjacent) (u v : Fin n) : Prop :=
  ∃ (i : Fin n),
    s.word[i.val]'(by rw [s.word_length]; exact i.isLt)=u ∧
    s.word[(next i).val]'(by rw [s.word_length]; exact (next i).isLt)=v

theorem Skeleton.successor {n : Nat} {large : 2≤n} {adjacent : Fin n → Fin n → Bool}
    (s : Skeleton large adjacent) (enough : 3≤n) {u v : Fin n} (step : s.consecutive u v) :
    (fromTraversal enough adjacent s.build.val s.build.property.2).nextOf u=v := by
  obtain ⟨i,first,second⟩ := step
  rw [← s.read i] at first
  rw [← first,next_in_traversal,s.read]
  exact second

abbrev ExactBits {n r m : Nat} {width : Fin r → Nat} {adjacent : Fin n → Fin n → Bool}
    (layout : Layout (Arc adjacent) r m width) :=
  {bits : Fin r → Bool // ∀ c,ExactlyOne (layout.lit bits c)}

abbrev SatisfyingBits {n r m : Nat} {width : Fin r → Nat} {adjacent : Fin n → Fin n → Bool}
    (layout : Layout (Arc adjacent) r m width) :=
  {bits : Fin r → Bool // ∀ c,∃ q,layout.lit bits c q=true}

noncomputable def decodeExact {n r m : Nat} {width : Fin r → Nat} (large : 3≤n)
    {adjacent : Fin n → Fin n → Bool} (layout : Layout (Arc adjacent) r m width)
    (mandatory : ∀ j (i : Fin (width j)),
      let row := (layout.rows j).row
      PortChain.omittedBypass (Arc adjacent) (row.positive i) (row.leftPort i) (row.rightPort i))
    (p : RootedTour (by omega : 2≤n) adjacent) : ExactBits layout :=
  ⟨layout.assignment (fromTraversal large adjacent p.val p.property.2),
    layout.exact_clauses (fromTraversal large adjacent p.val p.property.2) mandatory⟩

theorem Skeleton.assignment_eq {n r m : Nat} {width : Fin r → Nat} (large : 3≤n)
    {adjacent : Fin n → Fin n → Bool} (layout : Layout (Arc adjacent) r m width)
    (bits : Fin r → Bool) (s : Skeleton (by omega : 2≤n) adjacent)
    (entrances : ∀ j,
      let row := layout.rows j
      s.consecutive row.before (if bits j then row.row.guardAt 0 else row.right)) :
    layout.assignment (fromTraversal large adjacent s.build.val s.build.property.2)=bits := by
  classical
  funext j
  let l := layout.rows j
  change l.direction _=bits j
  unfold GuardedRows.Layout.direction
  let t := fromTraversal large adjacent s.build.val s.build.property.2
  have arrow : t.nextOf l.before=(if bits j then l.row.guardAt 0 else l.right) :=
    s.successor large (entrances j)
  change @ite Bool (t.nextOf l.before=l.row.guardAt 0) (Classical.propDecidable _) true false=bits j
  cases value : bits j
  · simp only [value,Bool.false_eq_true,ite_false] at arrow
    have other : t.nextOf l.before≠l.row.guardAt 0 := fun h => l.endpoints.apart (h.symm.trans arrow)
    simp [other]
  · simp only [value,ite_true] at arrow
    simp [arrow]

/-- Sufficiency takes an ordered skeleton certificate for each satisfying
assignment. The reverse, injectivity, and the two inverse laws are shared. -/
noncomputable def exact {n r m : Nat} {width : Fin r → Nat} (large : 3≤n)
    {adjacent : Fin n → Fin n → Bool} (layout : Layout (Arc adjacent) r m width) (covers : Coverage layout)
    (mandatory : ∀ j (i : Fin (width j)),
      let row := (layout.rows j).row
      PortChain.omittedBypass (Arc adjacent) (row.positive i) (row.leftPort i) (row.rightPort i))
    (skeleton : ExactBits layout → Skeleton (by omega : 2≤n) adjacent)
    (entrances : ∀ (bits : ExactBits layout) j,
      let row := layout.rows j
      (skeleton bits).consecutive row.before (if bits.val j then row.row.guardAt 0 else row.right)) :
    WitnessEquiv (ExactBits layout) (RootedTour (by omega : 2≤n) adjacent) where
  encode bits := (skeleton bits).build
  decode := decodeExact large layout mandatory
  decode_encode bits := Subtype.ext ((skeleton bits).assignment_eq large layout bits.val (entrances bits))
  encode_decode p := by
    let b := decodeExact large layout mandatory p
    let q := (skeleton b).build
    have restored := (skeleton b).assignment_eq large layout b.val (entrances b)
    have root := q.property.1.trans p.property.1.symm
    exact Subtype.ext (exact_traversal_injective large adjacent layout covers mandatory q.val p.val
      q.property.2 p.property.2 root restored)

theorem decision {n r m : Nat} {width : Fin r → Nat} (large : 3≤n)
    {adjacent : Fin n → Fin n → Bool} (layout : Layout (Arc adjacent) r m width)
    (skeleton : SatisfyingBits layout → Skeleton (by omega : 2≤n) adjacent) :
    Nonempty (SatisfyingBits layout) ↔ Nonempty (RootedTour (by omega : 2≤n) adjacent) := by
  constructor
  · rintro ⟨bits⟩
    exact ⟨(skeleton bits).build⟩
  · rintro ⟨p⟩
    let t := fromTraversal large adjacent p.val p.property.2
    exact ⟨⟨layout.assignment t,layout.optional_clauses t⟩⟩

end NPFormal.PortCodec
