import BankCapacity

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000

namespace PositiveBank
open NPFormal.ExactOnePositiveMinimum
open NPFormal.ExactOneTerminals (triple)
variable {n r q : Nat} {bs : Bank n r q} {owner : Fin r → Fin n}

/- When q ≤ 2 the row only sees the data bit, its complement, and
two reference bits on the constant inputs. Code these roles by Fin 4. -/
def role : Slot n r q → Fin 4
  | .retained _ => 0
  | .complement _ => 1
  | .reference i => if i.val = 0 then 2 else 3

def bit (x u v : Bool) : Fin 4 → Bool
  | 0 => x
  | 1 => !x
  | 2 => u
  | 3 => v

def test (i j k : Fin 4) (x u v : Bool) :=
  triple (bit x u v i) (bit x u v j) (bit x u v k)

def trap (i j k : Fin 4) := triple (decide (2 ≤ i.val)) (decide (2 ≤ j.val)) (decide (2 ≤ k.val))

def single (i j k : Fin 4) (x : Bool) : Bool :=
  decide (∀ a b c d : Bool, test i j k x a b = true → test i j k x c d = true → a = c ∧ b = d)

/-- A row that rejects the decoy cannot accept both constant inputs
with just one reference. With two, some constant input has at most
one extension even before checking the other rows. -/
theorem local_bound : ∀ i j k : Fin 4, trap i j k = false →
    (∀ a b : Bool, test i j k false a a = true → test i j k true b b = true → False) ∧
    (single i j k false = true ∨ single i j k true = true) := by decide +kernel

def fst (a : Data q) := if h : 0 < q then a ⟨0,h⟩ else false
def snd (a : Data q) := if h : 1 < q then a ⟨1,h⟩ else fst a

theorem read (small : q ≤ 2) (v : Slot n r q) (a : Data q) (x : Bool) :
    bit x (fst a) (snd a) (role v) = lift owner a (fun _ => x) v := by
  cases v with
  | retained | complement => rfl
  | reference i =>
    have hi := i.isLt
    by_cases h : i.val = 0
    · have eq : i = ⟨0,by omega⟩ := Fin.ext h
      simp [lift,role,h,bit,fst,show 0 < q by omega,eq]
    · have eq : i = ⟨1,by omega⟩ := Fin.ext (by change i.val = 1; omega)
      simp [lift,role,h,bit,snd,show 1 < q by omega,eq]

theorem observe (small : q ≤ 2) (row : Row n r q) (x : Bool)
    (a : Data q) (sat : Accepts bs owner (fun _ => x) a) (mem : row ∈ bs) :
    test (role row.first) (role row.second) (role row.third) x (fst a) (snd a) = true := by
  simp only [test,read (owner:=owner) small]
  exact sat row mem

theorem trap_eq (row : Row n r q) :
    trap (role row.first) (role row.second) (role row.third) = holds row decoy := by
  have eq (v : Slot n r q) : decide (2 ≤ (role v).val) = decoy v := by
    cases v with
    | retained | complement => rfl
    | reference i => simp only [role]; split <;> rfl
  simp only [trap,eq,holds]

theorem refs (ok : Implements bs owner) (pos : 0 < r) : 2 ≤ q := by
  obtain ⟨row,mem,fail⟩ := obstruction ok pos
  obtain ⟨a,lo⟩ := ok.total (fun _ => false)
  obtain ⟨b,hi⟩ := ok.total (fun _ => true)
  by_cases nsmall : 2 ≤ q
  · exact nsmall
  have left := observe (by omega) row false a lo mem
  have right := observe (by omega) row true b hi mem
  have same (u : Data q) : snd u = fst u := by simp [snd,show ¬1<q by omega]
  rw [same] at left right
  exact False.elim ((local_bound _ _ _ ((trap_eq row).trans fail)).1 _ _ left right)

theorem strict_refs (ok : Implements bs owner) (pos : 0 < r) (two : Strict bs owner) :
    3 ≤ q := by
  obtain ⟨row,mem,fail⟩ := obstruction ok pos
  by_cases big : 3 ≤ q
  · exact big
  have small : q ≤ 2 := by omega
  have no (x : Bool) (alone : single (role row.first) (role row.second) (role row.third) x = true) :
      False := by
    obtain ⟨a,b,ha,hb,diff⟩ := two (fun _ => x)
    unfold single at alone
    obtain ⟨left,right⟩ := of_decide_eq_true alone _ _ _ _
      (observe small row x a ha mem) (observe small row x b hb mem)
    apply diff
    funext i
    have hi := i.isLt
    by_cases h : i.val = 0
    · have eq : i = ⟨0,by omega⟩ := Fin.ext h
      simpa [eq,fst,show 0<q by omega] using left
    · have eq : i = ⟨1,by omega⟩ := Fin.ext (by change i.val = 1; omega)
      simpa [eq,snd,show 1<q by omega] using right
  exact False.elim (((local_bound _ _ _ ((trap_eq row).trans fail)).2).elim (no false) (no true))

theorem free_ref (two : Strict bs owner) : 1 ≤ q := by
  obtain ⟨a,b,_,_,diff⟩ := two (fun _ => false)
  by_cases big : 1 ≤ q
  · exact big
  · exact False.elim (diff (funext fun i => by have := i.isLt; omega))

end PositiveBank
