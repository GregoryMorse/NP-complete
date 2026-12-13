import BankReferences
import BankTags

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace PositiveBank
open NPFormal.ExactOnePositiveMinimum
open NPFormal.ExactOnePositiveIndex (slots negativeLabels)
variable {n r q : Nat} {owner : Fin r → Fin n}

def promote : Slot n r q → Slot n r (q+1)
  | .retained i => .retained i
  | .complement j => .complement j
  | .reference k => .reference k.castSucc

def grow (row : Row n r q) : Row n r (q+1) :=
  ⟨promote row.first,promote row.second,promote row.third⟩

/-- Adding an unmentioned reference works for any independent guard bank. -/
theorem extend (bs : Bank n r q) (ok : Implements bs owner) :
    Implements (bs.map grow) owner ∧ Strict (bs.map grow) owner := by
  have lift_aux (x : Data n) (a : Data q) (h : Accepts bs owner x a) (b : Bool) :
      Accepts (bs.map grow) owner x (push a b) := by
    intro row mem
    obtain ⟨t,inBs,rfl⟩ := List.mem_map.mp mem
    have same (v : Slot n r q) : lift owner (push a b) x (promote v) = lift owner a x v := by
      cases v <;> simp [lift,promote,push]
    simp only [holds,grow,same]
    exact h t inBs
  constructor
  · constructor
    · intro x
      obtain ⟨a,h⟩ := ok.total x
      exact ⟨_,lift_aux x a h false⟩
    · intro w sat j
      apply ok.correct (w ∘ promote) _ j
      intro row mem
      exact sat (grow row) (List.mem_map.mpr ⟨row,mem,rfl⟩)
  · intro x
    obtain ⟨a,h⟩ := ok.total x
    refine ⟨_,_,lift_aux x a h false,lift_aux x a h true,?_⟩
    intro eq
    have diff := congrFun eq (Fin.last q)
    simp [push] at diff

theorem attained (owner : Fin r → Fin n) :
    ∃ bs : Bank n r (helpers r), bs.length = PositiveBank.guards r ∧ Implements bs owner ∧
      Strict (bs.map grow) owner := by
  suffices ∃ bs : Bank n r (helpers r), bs.length = PositiveBank.guards r ∧ Implements bs owner by
    obtain ⟨bs,len,ok⟩ := this
    exact ⟨bs,len,ok,(extend bs ok).2⟩
  cases r with
  | zero =>
    exact ⟨[],rfl,⟨fun _ => ⟨fun _ => false,fun _ h => nomatch h⟩,
      fun _ _ i => Fin.elim0 i⟩⟩
  | succ k =>
    exact ⟨NPFormal.ExactOnePositiveMinimum.guards owner,guards_size owner,
      ⟨fun x => ⟨_,guards_lift owner x⟩,guards_collapse owner⟩⟩

/-- Any choice of phases is allowed. Each label still negated after that
choice has its own output wire. The guard tape can use arbitrary positive
triples, including repeated positions and input-dependent auxiliaries. -/
theorem lower (s : Signed.Instance) (f : Data s.val.n)
    (bs : Bank s.val.n (negativeLabels (recode s.val f)).length q)
    (ok : Implements bs (slots (recode s.val f)).owner)
    (d : Bool) (many : d = true → Strict bs (slots (recode s.val f)).owner) :
    let k := (mixed s.val).length
    let j := (negativeLabels (recode s.val f)).length
    k + helpers k + d.toNat ≤ j + q ∧ PositiveBank.guards k ≤ bs.length := by
  have order := least_labels s.val f
  dsimp only
  unfold helpers PositiveBank.guards
  by_cases z : (mixed s.val).length = 0
  · cases d
    · simp [z]
    · have h := free_ref (many rfl)
      simp [z]
      omega
  · have pos : 0 < (negativeLabels (recode s.val f)).length := by omega
    have width := refs ok pos
    have price := row_bound ok pos (unique_owners _)
    cases d
    · simp [z]
      omega
    · have extra := strict_refs ok pos (many rfl)
      simp [z]
      omega

theorem optimal (s : Signed.Instance) (f : Data s.val.n)
    (bs : Bank s.val.n (negativeLabels (recode s.val f)).length q)
    (ok : Implements bs (slots (recode s.val f)).owner) :
    let bound := s.val.n + (negativeLabels (recode s.val f)).length + q
    let rows := s.val.tape.length + bs.length
    (compact.map s).val.n ≤ bound ∧ (compact.map s).val.tape.length ≤ rows ∧
    (Strict bs (slots (recode s.val f)).owner →
      (divided.map s).val.n ≤ bound ∧ (divided.map s).val.tape.length ≤ rows) := by
  have base := lower s f bs ok false (by simp)
  have ex := Prod.mk.inj (size s)
  have tagCost := Prod.mk.inj (tagged_size s)
  dsimp only at *
  refine ⟨by omega,by omega,fun two => ?_⟩
  have extra := lower s f bs ok true (fun _ => two)
  simp only [Bool.toNat_true] at extra
  omega

end PositiveBank
