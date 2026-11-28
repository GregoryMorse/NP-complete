import NPFormal.FiniteRegions
import NPFormal.FinitePairCounts
import NPFormal.CSP.StarTupleBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

namespace NPFormal.OrCubeBounds
open FiniteRegions

/-- Each list occurrence is a distinct clause vertex. A fixed coordinate is
represented by one edge to the inconsistent variable value. -/
abbrev Cube (d : Nat) := Fin d → Option Bool

def holds {d : Nat} (r : Cube d) (w : Fin d → Bool) : Bool :=
  (List.finRange d).all (fun j => r j==none || r j==some (w j))

theorem holds_iff {d : Nat} (r : Cube d) (w : Fin d → Bool) :
    holds r w=true ↔ ∀ j,r j=none ∨ r j=some (w j) := by
  simp [holds,List.all_eq_true]

def one {d : Nat} (i : Fin d) : Fin d → Bool := fun j => j==i

def two {d : Nat} (i j : Fin d) : Fin d → Bool := fun k => k==i || k==j

def Uniform {d : Nat} (rows : List (Cube d)) (count : Nat) : Prop :=
  ∀ w : Fin d → Bool, card rows (fun r => holds r w)=if (List.finRange d).any w then count else 0

def excludesZero {d : Nat} (rows : List (Cube d)) : Prop :=
  ∀ r∈rows,holds r (fun _ => false)=false

theorem uniform_noZero {d count : Nat} (rows : List (Cube d)) (spec : Uniform rows count) : excludesZero rows := by
  intro r seen
  apply zero_at rows _ _ r seen
  simpa using spec (fun _ => false)

theorem singleton_forces {d : Nat} (r : Cube d) (i : Fin d)
    (noZero : holds r (fun _ => false)=false) (yes : holds r (one i)=true) : r i=some true := by
  have good := (holds_iff r _).mp yes
  rcases good i with no | positive
  · have invalid : holds r (fun _ => false)=true := (holds_iff r _).mpr (by
      intro j
      by_cases same : j=i
      · exact Or.inl (same.symm ▸ no)
      · simpa [one,beq_eq_false_iff_ne.mpr same] using good j)
    rw [noZero] at invalid
    contradiction
  · simpa [one] using positive

theorem singleton_distinct {d : Nat} (r : Cube d) (a b : Fin d)
    (noZero : holds r (fun _ => false)=false) (first : holds r (one a)=true)
    (second : holds r (one b)=true) : a=b := by
  by_cases equal : a=b
  · exact equal
  · have required := singleton_forces r a noZero first
    have opposite := (holds_iff r _).mp second a
    simp [one,equal,required] at opposite

theorem extends_pair {d : Nat} (r : Cube d) (i j : Fin d) (different : i≠j)
    (first : holds r (one i)=true) : holds r (two i j)=true ↔ r j≠some false := by
  have good := (holds_iff r _).mp first
  have notBack := Ne.symm different
  constructor
  · intro both
    have next := (holds_iff r _).mp both j
    simp only [two,beq_self_eq_true,Bool.or_true] at next
    rcases next with free | fixed
    · simp [free]
    · simp [fixed]
  · intro openJ
    apply (holds_iff r _).mpr
    intro k
    by_cases same : k=j
    · subst k
      have free := good j
      unfold one at free
      rw [show (j==i)=false from beq_eq_false_iff_ne.mpr notBack] at free
      rcases free with none | fixed
      · exact Or.inl none
      · exact (openJ fixed).elim
    · have bit : (k==j)=false := beq_eq_false_iff_ne.mpr same
      simpa only [two,bit,Bool.or_false,one] using good k

theorem card_le {A : Type} (xs : List A) (f g : A → Bool)
    (h : ∀ x∈xs,f x=true → g x=true) : card xs f≤card xs g := by
  rw [card_mass,card_mass]
  apply mass_le
  intro x member
  cases hf : f x with
  | false => simp [indicator,hf]
  | true => simp [indicator,hf,h x member hf]

theorem card_swap {A B : Type} (xs : List A) (ys : List B) (p : A → B → Bool) :
    mass xs (fun x => card ys (p x))=mass ys (fun y => card xs (fun x => p x y)) := by
  have wide := mass_swap xs ys (fun x y => indicator (p x y))
  simpa only [← card_mass] using wide

theorem card_partition {A : Type} (xs : List A) (p q : A → Bool) :
    card xs (fun x => p x && q x)+card xs (fun x => p x && !q x)=card xs p := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases hp : p x <;> cases hq : q x <;> simp [card,hp,hq] at * <;> omega

theorem singleton_fibre {d count : Nat} (rows : List (Cube d)) (uniform : Uniform rows count) (i : Fin d) :
    card rows (fun r => holds r (one i))=count := by
  have existsTrue : (List.finRange d).any (one i)=true :=
    List.any_eq_true.mpr ⟨i,List.mem_finRange i,by simp [one]⟩
  rw [uniform,existsTrue,ite_eq_left rfl]

theorem double_fibre {d count : Nat} (rows : List (Cube d)) (uniform : Uniform rows count) (i j : Fin d) :
    card rows (fun r => holds r (two i j))=count := by
  have existsTrue : (List.finRange d).any (two i j)=true :=
    List.any_eq_true.mpr ⟨i,List.mem_finRange i,by simp [two]⟩
  rw [uniform,existsTrue,ite_eq_left rfl]

def lost {d : Nat} (i j : Fin d) (r : Cube d) : Bool :=
  (holds r (one i) || holds r (one j)) && !holds r (two i j)

theorem pair_loss {d count : Nat} (rows : List (Cube d)) (uniform : Uniform rows count)
    (i j : Fin d) (different : i≠j) : count≤card rows (lost i j) := by
  let p := fun r => holds r (one i)
  let q := fun r => holds r (one j)
  let s := fun r => holds r (two i j)
  have bad : card rows (fun r => p r && q r)=0 := by
    unfold card
    have empty : rows.filter (fun r => p r && q r)=[] := List.filter_eq_nil_iff.mpr (by
      intro r member both
      exact different (singleton_distinct r i j (uniform_noZero rows uniform r member)
        ((Bool.and_eq_true _ _).mp both).1 ((Bool.and_eq_true _ _).mp both).2))
    rw [empty] <;> rfl
  have combined := pair_union rows p q
  have si : card rows p=count := singleton_fibre rows uniform i
  have sj : card rows q=count := singleton_fibre rows uniform j
  have di : card rows s=count := double_fibre rows uniform i j
  have partition := card_partition rows (fun r => p r || q r) s
  have stays := card_le rows (fun r => (p r || q r) && s r) s (fun _ _ yes =>
    ((Bool.and_eq_true _ _).mp yes).2)
  change card rows (fun r => (p r || q r) && s r)+card rows (lost i j)=_ at partition
  omega

theorem two_symm {d : Nat} (i j : Fin d) : two i j=two j i := by
  funext k
  exact Bool.or_comm _ _

theorem lost_at {d : Nat} (r : Cube d) (i j : Fin d) (different : i≠j) (gone : lost i j r=true) :
    (holds r (one i)=true ∧ r j=some false) ∨ (holds r (one j)=true ∧ r i=some false) := by
  have parts := (Bool.and_eq_true _ _).mp gone
  have noPair : holds r (two i j)≠true := fun good => by simp [good] at parts
  rcases (Bool.or_eq_true _ _).mp parts.1 with yes | yes
  · exact Or.inl ⟨yes,by
      by_cases hit : r j=some false
      · exact hit
      · exact (noPair ((extends_pair r i j different yes).mpr hit)).elim⟩
  · exact Or.inr ⟨yes,by
      by_cases hit : r i=some false
      · exact hit
      · exact (noPair (two_symm j i ▸ (extends_pair r j i (Ne.symm different) yes).mpr hit)).elim⟩

def positivePins {d : Nat} (r : Cube d) : Nat := card (List.finRange d) (fun j => r j==some true)
def negativePins {d : Nat} (r : Cube d) : Nat := card (List.finRange d) (fun j => r j==some false)
def pins {d : Nat} (r : Cube d) : Nat := positivePins r+negativePins r

theorem losses_le_negative {d : Nat} (r : Cube d) (noZero : holds r (fun _ => false)=false) :
    card (PermutationMatrix.pairs d) (fun p => lost p.1 p.2 r)≤negativePins r := by
  classical
  let pairs := (PermutationMatrix.pairs d).filter (fun p => lost p.1 p.2 r)
  have facts (p : Fin d × Fin d) (seen : p∈pairs) :
      p.1.val<p.2.val ∧ ((holds r (one p.1)=true ∧ r p.2=some false) ∨
        (holds r (one p.2)=true ∧ r p.1=some false)) := by
    obtain ⟨sorted,removed⟩ := List.mem_filter.mp seen
    have lt := (PermutationMatrix.mem_pairs d p.1 p.2).mp sorted
    exact ⟨lt,lost_at r _ _ (fun same => (Nat.ne_of_lt lt) (congrArg Fin.val same)) removed⟩
  by_cases chooses : ∃ i,holds r (one i)=true
  · obtain ⟨i,chosen⟩ := chooses
    let other := fun p : Fin d × Fin d => if p.1=i then p.2 else p.1
    have side (p : Fin d × Fin d) (seen : p∈pairs) :
        (p.1=i ∧ p.2=other p ∧ i.val<(other p).val) ∨
        (p.2=i ∧ p.1=other p ∧ (other p).val<i.val) := by
      obtain ⟨order,known⟩ := facts p seen
      rcases known with left | right
      · have same := singleton_distinct r p.1 i noZero left.1 chosen
        exact Or.inl ⟨same,by simp [other,same],by simpa only [other,same,ite_true] using order⟩
      · have same := singleton_distinct r p.2 i noZero right.1 chosen
        have different : p.1≠i := fun eq => (Nat.ne_of_lt order) (congrArg Fin.val (eq.trans same.symm))
        exact Or.inr ⟨same,by simp [other,different],by simpa only [other,same,ite_eq_right different] using order⟩
    have negative (p : Fin d × Fin d) (seen : p∈pairs) : r (other p)=some false := by
      rcases (facts p seen).2 with l | q
      · have same := singleton_distinct r p.1 i noZero l.1 chosen
        simpa [other,same] using l.2
      · have same := singleton_distinct r p.2 i noZero q.1 chosen
        have different : p.1≠i := fun eq =>
          (Nat.ne_of_lt (facts p seen).1) (congrArg Fin.val (eq.trans same.symm))
        simpa [other,different] using q.2
    have unique : (pairs.map other).Nodup := by
      have ranks : ((FirstTrueStar.strictPairs d).values.map Subtype.val)=PermutationMatrix.pairs d := by
        simp [FirstTrueStar.strictPairs,List.map_pmap,List.attach_map_subtype_val]
      have sorted : (PermutationMatrix.pairs d).Nodup := ranks ▸
        (FirstTrueStar.strictPairs d).nodup.map Subtype.val (fun _ _ diff same => diff (Subtype.ext same))
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem (l:=pairs) ?_ (sorted.filter _)
      intro p q seenP seenQ distinct same
      apply distinct
      rcases side p seenP with l | r <;> rcases side q seenQ with a | b
      · exact Prod.ext (l.1.trans a.1.symm) (l.2.1.trans (same.trans a.2.1.symm))
      · have h := congrArg Fin.val same
        omega
      · have h := congrArg Fin.val same
        omega
      · exact Prod.ext (r.2.1.trans (same.trans b.2.1.symm)) (r.1.trans b.1.symm)
    have enough := unique.length_le_of_subset (l₂:=(List.finRange d).filter (fun j => r j==some false)) (by
      intro j occurred
      obtain ⟨p,member,rfl⟩ := List.mem_map.mp occurred
      exact List.mem_filter.mpr ⟨List.mem_finRange _,beq_iff_eq.mpr (negative p member)⟩)
    simpa only [List.length_map,pairs,card,negativePins] using enough
  · have empty : pairs=[] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro p seen
      rcases (facts p seen).2 with l | q
      · exact chooses ⟨p.1,l.1⟩
      · exact chooses ⟨p.2,q.1⟩)
    change pairs.length≤negativePins r
    simp [empty]

theorem singletons_le_one {d : Nat} (r : Cube d) (noZero : holds r (fun _ => false)=false) :
    card (List.finRange d) (fun i => holds r (one i))≤1 := by
  let selected := (List.finRange d).filter (fun i => holds r (one i))
  change selected.length≤1
  cases h : selected with
  | nil => simp
  | cons i rest =>
    have present : i∈selected := h.symm ▸ List.mem_cons_self
    have chosen : holds r (one i)=true := (List.mem_filter.mp present).2
    have unique := (List.nodup_finRange d).filter (fun i => holds r (one i))
    change selected.Nodup at unique
    have upper := unique.length_le_of_subset (l₂:=[i]) (by
      intro j seen
      exact List.mem_singleton.mpr (singleton_distinct r j i noZero (List.mem_filter.mp seen).2 chosen))
    simpa only [h,List.length_singleton] using upper

theorem singleton_lower {d count : Nat} (rows : List (Cube d)) (noZero : excludesZero rows)
    (cover : ∀ i,count≤card rows (fun r => holds r (one i))) :
    count*d≤rows.length ∧ count*d≤mass rows positivePins := by
  have base : count*d≤mass rows (fun r => card (List.finRange d) (fun i => holds r (one i))) := by
    rw [← card_swap]
    have sum := mass_le (List.finRange d) (fun _ => count) _ (fun i _ => cover i)
    simpa only [mass_const,List.length_finRange] using sum
  have countRows := mass_le_const rows _ 1 (fun r seen => singletons_le_one r (noZero r seen))
  have countPos := mass_le rows _ positivePins (fun r seen => card_le _ _ _ (fun i _ yes =>
    beq_iff_eq.mpr (singleton_forces r i (noZero r seen) yes)))
  rw [Nat.one_mul] at countRows
  exact ⟨Nat.le_trans base countRows,Nat.le_trans base countPos⟩

theorem decision_lower {d : Nat} (rows : List (Cube d)) (noZero : excludesZero rows)
    (cover : ∀ i,∃ r∈rows,holds r (one i)=true) : d≤rows.length ∧ d≤mass rows pins := by
  have ⟨vertices,positive⟩ := singleton_lower (count:=1) rows noZero (by
    intro i
    obtain ⟨r,seen,yes⟩ := cover i
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨seen,yes⟩))
  rw [Nat.one_mul] at vertices positive
  exact ⟨vertices,Nat.le_trans positive (mass_le rows _ _ (fun r _ => Nat.le_add_right (positivePins r) (negativePins r)))⟩

theorem uniform_lower {d count : Nat} (rows : List (Cube d)) (uniform : Uniform rows count) :
    count*d≤rows.length ∧ count*(d+(PermutationMatrix.pairs d).length)≤mass rows pins := by
  have noZero := uniform_noZero rows uniform
  obtain ⟨countRows,countPos⟩ := singleton_lower rows noZero (fun i =>
    Nat.le_of_eq (singleton_fibre rows uniform i).symm)
  have countNeg : count*(PermutationMatrix.pairs d).length≤mass rows negativePins := by
    rw [← mass_const]
    refine Nat.le_trans (mass_le _ _ (fun p => card rows (lost p.1 p.2)) ?_) ?_
    · intro p seen
      have lt := (PermutationMatrix.mem_pairs d p.1 p.2).mp seen
      exact pair_loss rows uniform p.1 p.2 (fun eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq))
    · rw [card_swap]
      exact mass_le rows _ _ (fun r seen => losses_le_negative r (noZero r seen))
  refine ⟨countRows,?_⟩
  change count*(d+(PermutationMatrix.pairs d).length)≤mass rows (fun r => positivePins r+negativePins r)
  rw [mass_add,Nat.mul_add]
  exact Nat.add_le_add countPos countNeg

end NPFormal.OrCubeBounds
