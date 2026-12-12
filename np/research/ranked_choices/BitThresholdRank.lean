import NPFormal.VertexSubsets
import NPFormal.Numeric.BooleanBranches
import NPFormal.GraphMap.BlockRanks
import NPFormal.CountedProjection
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BitThresholdRank
open VertexSubsets (card)

def tail : Nat → Nat → Nat
  | 0,k => if k=0 then 1 else 0
  | n+1,k => tail n k+tail n (k-1)

theorem card_head {n : Nat} (b : Bool) (w : Fin n → Bool) :
    card (Fin.cases b w)=b.toNat+card w := by
  unfold card FiniteRegions.card
  rw [List.finRange_succ]
  cases b <;> simp [List.filter_cons,List.filter_map,Function.comp_def,Nat.add_comm]

abbrev Words (n k : Nat) := {w : Fin n → Bool // k≤card w}

def split {n k : Nat} : WitnessEquiv (Words (n+1) k) (Sum (Words n k) (Words n (k-1))) :=
  let e := (BooleanBranches.prepend n).symm
  (e.restrict _ (fun t => if t.1 then k-1≤card t.2 else k≤card t.2) (fun w => by
    change (k≤card w) ↔ if w 0 then k-1≤card (fun i => w i.succ) else k≤card (fun i => w i.succ)
    have eq : Fin.cases (w 0) (fun i => w i.succ)=w := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have mass := card_head (w 0) (fun i => w i.succ)
    rw [eq] at mass
    cases h : w 0
    · rw [h] at mass
      change card w=0+card (fun i => w i.succ) at mass
      simp only [Bool.false_eq_true,ite_false]
      omega
    · rw [h] at mass
      change card w=1+card (fun i => w i.succ) at mass
      simp only [ite_true]
      omega)).trans {
      encode w := if h : w.val.1 then .inr ⟨w.val.2,by simpa [h] using w.property⟩
        else .inl ⟨w.val.2,by simpa [h] using w.property⟩
      decode w := match w with
        | .inl a => ⟨(false,a.val),a.property⟩
        | .inr a => ⟨(true,a.val),a.property⟩
      decode_encode w := by rcases w with ⟨⟨b,w⟩,ok⟩; cases b <;> rfl
      encode_decode w := by cases w <;> rfl }

def sumEquiv {A B C D : Type} (a : WitnessEquiv A B) (b : WitnessEquiv C D) :
    WitnessEquiv (Sum A C) (Sum B D) where
  encode := Sum.map a.encode b.encode
  decode := Sum.map a.decode b.decode
  decode_encode s := by cases s <;> simp [a.decode_encode,b.decode_encode]
  encode_decode s := by cases s <;> simp [a.encode_decode,b.encode_decode]

theorem card_empty (w : Fin 0 → Bool) : card w=0 := by
  simp [card,FiniteRegions.card]

def zeroRank (k : Nat) : WitnessEquiv (Words 0 k) (Fin (tail 0 k)) where
  encode w := ⟨0,by
    have valid := w.property
    rw [card_empty] at valid
    simp [tail,show k=0 by omega]⟩
  decode i := ⟨Fin.elim0,by
    rw [card_empty]
    by_cases zero : k=0
    · omega
    · have live := i.isLt
      simp [tail,zero] at live⟩
  decode_encode w := Subtype.ext (funext fun i => Fin.elim0 i)
  encode_decode i := Fin.ext (by
    have fits : i.val<1 := by exact Nat.lt_of_lt_of_le i.isLt (by unfold tail; split <;> decide)
    change 0=i.val
    omega)

def rank : (n k : Nat) → WitnessEquiv (Words n k) (Fin (tail n k))
  | 0,k => zeroRank k
  | n+1,k => split.trans ((sumEquiv (rank n k) (rank n (k-1))).trans (BlockRanks.finSum _ _))

theorem tail_count (n k : Nat) : CountCubes.count (fun w : Fin n → Bool => decide (k≤card w))=tail n k := by
  let words : Enumeration (Words n k) := (FiniteModels.filterEnumeration (CanonicalColumns.columns n)
    (fun w => decide (k≤card w))).map ((WitnessEquiv.refl _).restrict _ _
      (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))
  have size := witness_count_eq (rank n k) words (finEnumeration (tail n k))
  simpa only [words,Enumeration.map,List.length_map,FiniteModels.filterEnumeration_length,
    CountCubes.count,finEnumeration,List.length_finRange] using size

end NPFormal.BitThresholdRank
