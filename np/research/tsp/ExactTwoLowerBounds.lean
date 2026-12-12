import ExactTwoRows
import BoundedFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactTwoLowerBounds
open GadgetSubstitution FiniteRegions

abbrev Word (n : Nat) := Fin n → Bool
abbrev Row (n : Nat) := List (Signed (Fin n))

def tally {n : Nat} (w : Word n) : Nat := card (List.finRange n) w
def holds {n : Nat} (w : Word n) (r : Row n) : Bool := r.any (fun l => l.eval w)
def exact {n : Nat} (f : Formula (Fin n)) : Prop := ∀ w,evaluate .cnf f w=true ↔ tally w=2

def overwrite {n : Nat} (w : Word n) (i : Fin n) (on : Bool) : Word n :=
  fun j => if j=i then on else w j

theorem overwrite_count {n : Nat} (w : Word n) (xs : List (Fin n)) (unique : xs.Nodup) (i : Fin n)
    (hit : i∈xs) (on : Bool) : card xs (overwrite w i on)+indicator (w i)=card xs w+indicator on := by
  induction xs with
  | nil => cases hit
  | cons a rest ih =>
    rcases List.mem_cons.mp hit with same | tail
    · subst a
      have apart := (List.nodup_cons.mp unique).1
      have stays : rest.filter (overwrite w i on)=rest.filter w := by
        apply List.filter_congr
        intro j mem
        have ne : j≠i := fun h => apart (h ▸ mem)
        exact ite_eq_right ne
      cases old : w i <;> cases on <;> simp [card,indicator,overwrite,old,stays] <;> omega
    · have ne : a≠i := by
        intro eq
        exact (List.nodup_cons.mp unique).1 (eq.symm ▸ tail)
      have unchanged : overwrite w i on a=w a := ite_eq_right ne
      have h := ih (List.nodup_cons.mp unique).2 tail
      unfold card at h ⊢
      cases head : w a <;> simp [List.filter_cons,unchanged,head] <;> omega

theorem false_row {n : Nat} (f : Formula (Fin n)) (ok : exact f) (w : Word n) (wrong : tally w≠2) :
    ∃ r∈f, holds w r=false := by
  have rejects : evaluate .cnf f w=false := Bool.eq_false_iff.mpr (fun h => wrong ((ok w).mp h))
  obtain ⟨r,member,off⟩ := List.all_eq_false.mp rejects
  exact ⟨r,member,Bool.eq_false_iff.mpr (by simpa [holds,rowTruth,List.any_map] using off)⟩

theorem accepts_row {n : Nat} {f : Formula (Fin n)} (ok : exact f) (w : Word n) (live : tally w=2)
    (r : Row n) (member : r∈f) : holds w r=true := by
  simpa [holds,rowTruth,List.any_map] using List.all_eq_true.mp ((ok w).mpr live) r member

theorem rejected_boundary_literal {n : Nat} {f : Formula (Fin n)} (ok : exact f)
    {r : Row n} (member : r∈f) {w : Word n} (rejects : holds w r=false)
    (i : Fin n) (count : tally w=if w i then 3 else 1) :
    (⟨i,!(w i)⟩ : Signed (Fin n))∈r := by
  let shifted := overwrite w i (!(w i))
  have balance := overwrite_count w (List.finRange n) (List.nodup_finRange _) i (List.mem_finRange i) (!(w i))
  change tally shifted+indicator (w i)=tally w+indicator (!(w i)) at balance
  have accepts : tally shifted=2 := by cases b : w i <;> simp [b,indicator] at balance count <;> omega
  obtain ⟨lit,seen,on⟩ := List.any_eq_true.mp (accepts_row ok shifted accepts r member)
  have off : lit.eval w=false := Bool.eq_false_iff.mpr (List.any_eq_false.mp rejects lit seen)
  have atI : lit.var=i := by
    by_cases ne : lit.var=i
    · exact ne
    · have equal : lit.eval shifted=lit.eval w := by simp [shifted,overwrite,ne,Signed.eval]
      rw [equal,off] at on
      cases on
  cases lit with
  | mk v polarity =>
    change v=i at atI
    subst v
    cases b : w i <;> cases polarity <;> simp [Signed.eval,b] at off ⊢ <;> exact seen

theorem same_tally {n : Nat} {a b : Word n} (le : ∀ i,a i=true → b i=true) (eq : tally a=tally b) : a=b := by
  funext i
  cases x : a i
  case true => exact (le i x).symm
  case false =>
    cases y : b i
    · rfl
    · have grow := BoundedFrontier.card_grows (List.finRange n) a b (fun j _ => le j) i
        (List.mem_finRange i) x y
      exact False.elim (Nat.ne_of_lt grow eq)

theorem singleton_keeps {n : Nat} {f : Formula (Fin n)} (ok : exact f) {r : Row n} (member : r∈f)
    {a b : Word n} (one : tally a=1) (rejects : holds a r=false) (other : holds b r=false) :
    ∀ i,b i=true → a i=true := by
  intro i on
  cases atA : a i
  · have lit := rejected_boundary_literal ok member rejects i (by simp [atA,one])
    have off := List.any_eq_false.mp other _ lit
    simp [Signed.eval,atA,on] at off
  · rfl

theorem triple_keeps {n : Nat} {f : Formula (Fin n)} (ok : exact f) {r : Row n} (member : r∈f)
    {a b : Word n} (three : tally a=3) (rejects : holds a r=false) (other : holds b r=false) :
    ∀ i,a i=true → b i=true := by
  intro i on
  have lit := rejected_boundary_literal ok member rejects i (by simp [on,three])
  have off := List.any_eq_false.mp other _ lit
  cases atB : b i
  · simp [Signed.eval,on,atB] at off
  · rfl

theorem isolated_width {n : Nat} {f : Formula (Fin n)} (ok : exact f) {r : Row n} (member : r∈f)
    {w : Word n} (rejects : holds w r=false) (k : Nat) (count : tally w=k) (unwanted : k=1 ∨ k=3) :
    (if k=1 then n-1 else 3)≤r.length := by
  rcases unwanted with rfl | rfl
  · let vars := (List.finRange n).filter (fun i => !(w i))
    have unique : vars.Nodup := (List.nodup_finRange n).filter _
    have bounded := unique.length_le_of_subset (l₂:=r.map Signed.var) (by
      intro i mem
      have off : w i=false := by simpa using (List.mem_filter.mp mem).2
      have lit := rejected_boundary_literal ok member rejects i (by simp [off,count])
      exact List.mem_map.mpr ⟨_,lit,rfl⟩)
    have partition := card_complement (List.finRange n) w
    change vars.length+tally w=(List.finRange n).length at partition
    rw [count,List.length_finRange] at partition
    simp only [List.length_map] at bounded
    simp only [ite_true]
    omega
  · let vars := (List.finRange n).filter w
    have unique : vars.Nodup := (List.nodup_finRange n).filter _
    have bounded := unique.length_le_of_subset (l₂:=r.map Signed.var) (by
      intro i mem
      have on := (List.mem_filter.mp mem).2
      have lit := rejected_boundary_literal ok member rejects i (by simp [on,count])
      exact List.mem_map.mpr ⟨_,lit,rfl⟩)
    change vars.length=3 at count
    simp only [List.length_map] at bounded
    change 3≤r.length
    omega

theorem tally_count (n k : Nat) :
    CountCubes.count (fun w : Word n => decide (tally w=k))=SmallOnes.binomial n k := by
  have asWeight (w : Word n) : tally w=PartitionCore.weight (fun _ => 1) w :=
    card_mass (List.finRange n) w
  simp only [asWeight,SmallOnes.count_binomial]

def bucket {n : Nat} (k : Nat) (r : Row n) : Bool :=
  (CanonicalColumns.columns n).values.any (fun w => decide (tally w=k) && !(holds w r))

theorem bucket_iff {n : Nat} (k : Nat) (r : Row n) :
    bucket k r=true ↔ ∃ w,tally w=k ∧ holds w r=false := by
  unfold bucket
  rw [List.any_eq_true]
  refine ⟨?_,?_⟩
  · rintro ⟨w,_,h⟩
    obtain ⟨count,off⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨w,of_decide_eq_true count,by cases hw : holds w r <;> simp_all⟩
  · rintro ⟨w,eq,off⟩
    exact ⟨w,(CanonicalColumns.columns n).complete w,by simp [eq,off]⟩

theorem bucket_disjoint {n : Nat} {f : Formula (Fin n)} (ok : exact f) (r : Row n) (seen : r∈f) :
    ¬(bucket 1 r=true ∧ bucket 3 r=true) := by
  rintro ⟨small,large⟩
  obtain ⟨a,one,noA⟩ := (bucket_iff 1 r).mp small
  obtain ⟨b,three,noB⟩ := (bucket_iff 3 r).mp large
  have subset := triple_keeps ok seen three noB noA
  have sizes : tally b≤tally a :=
    BoundedFrontier.card_mono (List.finRange n) b a (fun i _ => subset i)
  omega

theorem bucket_size {n : Nat} (f : Formula (Fin n)) (ok : exact f) (k : Nat) (unwanted : k=1 ∨ k=3) :
    SmallOnes.binomial n k≤(f.filter (bucket k)).length := by
  classical
  let valid := FiniteModels.filterEnumeration (CanonicalColumns.columns n) (fun w => decide (tally w=k))
  have count (w : {w : Word n // decide (tally w=k)=true}) : tally w.val=k :=
    of_decide_eq_true w.property
  have existsRow (w : {w : Word n // decide (tally w=k)=true}) : ∃ r∈f, holds w.val r=false :=
    false_row f ok w.val (fun h => by have eq := count w; rcases unwanted with h' | h' <;> omega)
  let chooseRow := fun w => Classical.choose (existsRow w)
  have picked (w : {w : Word n // decide (tally w=k)=true}) :
      chooseRow w∈f ∧ holds w.val (chooseRow w)=false := Classical.choose_spec (existsRow w)
  have unique : (valid.values.map chooseRow).Nodup := by
    apply valid.nodup.map
    intro a b different same
    have offA := (picked a).2
    have offB : holds b.val (chooseRow a)=false := same.symm ▸ (picked b).2
    apply different
    apply Subtype.ext
    rcases unwanted with one | three
    · exact (same_tally (singleton_keeps ok (picked a).1 ((count a).trans one) offA offB)
        ((count b).trans (count a).symm)).symm
    · exact same_tally (triple_keeps ok (picked a).1 ((count a).trans three) offA offB)
        ((count a).trans (count b).symm)
  have bound := unique.length_le_of_subset (l₂:=f.filter (bucket k)) (by
    intro r member
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp member
    exact List.mem_filter.mpr ⟨(picked w).1,(bucket_iff k _).mpr ⟨w.val,count w,(picked w).2⟩⟩)
  rw [List.length_map] at bound
  have size : valid.values.length=SmallOnes.binomial n k :=
    (FiniteModels.filterEnumeration_length _ _).trans (tally_count n k)
  exact size ▸ bound

theorem bucket_mass {n : Nat} (f : Formula (Fin n)) (ok : exact f) (k : Nat) (unwanted : k=1 ∨ k=3) :
    (if k=1 then n-1 else 3)*SmallOnes.binomial n k≤mass (f.filter (bucket k)) List.length := by
  let width := if k=1 then n-1 else 3
  have lower := mass_le (f.filter (bucket k)) (fun _ => width) List.length (by
    intro r member
    obtain ⟨found,kind⟩ := List.mem_filter.mp member
    obtain ⟨w,count,off⟩ := (bucket_iff k r).mp kind
    exact isolated_width ok found off k count unwanted)
  rw [mass_const] at lower
  exact Nat.le_trans (Nat.mul_le_mul_left width (bucket_size f ok k unwanted)) lower

theorem disjoint_mass {A : Type} (ls : List A) (p q : A → Bool) (f : A → Nat)
    (disjoint : ∀ a∈ls,¬(p a=true ∧ q a=true)) :
    mass (ls.filter p) f+mass (ls.filter q) f≤mass ls f := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    have tail := ih (fun x mem => disjoint x (List.mem_cons_of_mem _ mem))
    cases hp : p a <;> cases hq : q a
    · simp [mass,hp,hq] at tail ⊢
      omega
    · simp [mass,hp,hq] at tail ⊢
      omega
    · simp [mass,hp,hq] at tail ⊢
      omega
    · exact False.elim (disjoint a (List.mem_cons_self ..) ⟨hp,hq⟩)

theorem one_binomial (n : Nat) : SmallOnes.binomial n 1=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SmallOnes.binomial,SmallOnes.binomial_zero,ih]

theorem lower_bounds {n : Nat} (f : Formula (Fin n)) (ok : exact f) :
    n+SmallOnes.binomial n 3≤f.length ∧
      n*(n-1)+3*SmallOnes.binomial n 3≤(f.map List.length).sum := by
  have a := bucket_size f ok 1 (Or.inl rfl)
  have b := bucket_size f ok 3 (Or.inr rfl)
  have aCost := bucket_mass f ok 1 (Or.inl rfl)
  have bCost := bucket_mass f ok 3 (Or.inr rfl)
  have cards := disjoint_mass f (bucket 1) (bucket 3) (fun _ => 1) (bucket_disjoint ok)
  simp only [mass_const,Nat.one_mul] at cards
  have costs := disjoint_mass f (bucket 1) (bucket 3) List.length (bucket_disjoint ok)
  simp only [mass] at aCost bCost costs
  simp only [one_binomial] at a
  simp only [one_binomial,ite_true,Nat.mul_comm (n-1)] at aCost
  simp only [show ¬(3 : Nat)=1 by decide,ite_false] at bCost
  omega

def positivePorts (n : Nat) : List (Signed (Fin n)) :=
  (List.finRange n).map (fun i => ⟨i,true⟩)

theorem direct_exact (n : Nat) : exact (ExactTwoRows.raw (positivePorts n)) := by
  intro w
  rw [ExactTwoRows.raw_valid]
  simp [positivePorts,card,tally,List.filter_map,Function.comp_def,Signed.eval]

theorem direct_minimum {n : Nat} (live : 2≤n) (f : Formula (Fin n)) (ok : exact f) :
    let standard := ExactTwoRows.raw (positivePorts n)
    standard.length≤f.length ∧ (standard.map List.length).sum≤(f.map List.length).sum := by
  have large : 2≤(positivePorts n).length := by simpa [positivePorts] using live
  have costs := ExactTwoRows.raw_parameters (positivePorts n) large
  have bounds := lower_bounds f ok
  dsimp only
  rw [costs.1,costs.2]
  simpa [positivePorts] using bounds

theorem binomial_positive {n k : Nat} (fits : k≤n) : 0<SmallOnes.binomial n k := by
  induction n generalizing k with
  | zero =>
    have eq : k=0 := by omega
    subst k
    decide
  | succ n ih =>
    cases k with
    | zero => simp [SmallOnes.binomial_zero]
    | succ k =>
      have tail := ih (k:=k) (by omega)
      simp only [SmallOnes.binomial]
      omega

theorem width_lower {n : Nat} (f : Formula (Fin n)) (ok : exact f) (k : Nat) (included : k≤n)
    (unwanted : k=1 ∨ k=3) : (if k=1 then n-1 else 3)≤ClauseCosts.width f := by
  have count := bucket_size f ok k unwanted
  have live := Nat.lt_of_lt_of_le (binomial_positive included) count
  obtain ⟨r,rest,found⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos live)
  have mem : r∈f.filter (bucket k) := found.symm ▸ List.mem_cons_self ..
  obtain ⟨found,off⟩ := List.mem_filter.mp mem
  obtain ⟨w,count,failed⟩ := (bucket_iff k r).mp off
  exact Nat.le_trans (isolated_width ok found failed k count unwanted)
    ((ClauseCosts.width_le f _).mp (Nat.le_refl _) r found)

theorem direct_width_minimum {n : Nat} (live : 2≤n) (f : Formula (Fin n)) (ok : exact f) :
    ClauseCosts.width (ExactTwoRows.raw (positivePorts n))≤ClauseCosts.width f := by
  apply (ClauseCosts.width_le _ _).mpr
  have length : (positivePorts n).length=n := by simp [positivePorts]
  have large : 2≤(positivePorts n).length := by rw [length]; exact live
  rw [ExactTwoRows.raw,ite_eq_right (Nat.not_lt.mpr large)]
  intro r found
  rcases List.mem_append.mp found with omission | triple
  · rw [ExactTwoRows.omission_width _ _ omission,length]
    exact width_lower f ok 1 (by omega) (Or.inl rfl)
  · obtain ⟨r',mem,rfl⟩ := List.mem_map.mp triple
    have width := ExactTwoRows.combination_width (positivePorts n) 3 r' mem
    rw [List.length_map,width]
    have large : 3≤n := by
      by_cases good : 3≤n
      · exact good
      have eq : n=2 := by omega
      subst n
      have size := ExactTwoRows.combinations_count (positivePorts 2) 3
      change (ExactTwoRows.combinations 3 (positivePorts 2)).length=0 at size
      have pos := List.length_pos_of_mem mem
      omega
    exact width_lower f ok 3 large (Or.inr rfl)

theorem exact_count {n : Nat} (f : Formula (Fin n)) (ok : exact f) :
    EncodingBounds.modelCount n (PalomarBridge.formula (FiniteCNF.formula n f))=SmallOnes.binomial n 2 := by
  let e := FiniteModels.filterEnumeration (CanonicalColumns.columns n) (fun w => decide (tally w=2))
  let codec := (WitnessEquiv.refl (Word n)).restrict (fun w => decide (tally w=2)=true)
    (fun w => evaluate .cnf f w=true) (fun w => by
      change decide (tally w=2)=true ↔ _
      exact (Iff.of_eq decide_eq_true_eq).trans (ok w).symm)
  have size := OrdinaryCNF.count_of_equiv _ (codec.trans (FiniteCNF.formulaWitnesses n f)) e
  change EncodingBounds.modelCount n (PalomarBridge.formula (FiniteCNF.formula n f))=e.values.length at size
  exact size.trans ((FiniteModels.filterEnumeration_length _ _).trans (tally_count n 2))

theorem no_strict_division {n : Nat} (live : 2≤n) (f : Formula (Fin n)) (ok : exact f) (q : Nat)
    (positive : 0<q) (factor : EncodingBounds.modelCount n (PalomarBridge.formula (FiniteCNF.formula n f))=
      SmallOnes.binomial n 2*q) : q=1 := by
  have source := binomial_positive live
  rw [exact_count f ok] at factor
  by_cases same : q=1
  · exact same
  · have bigger : SmallOnes.binomial n 2*1<SmallOnes.binomial n 2*q :=
      Nat.mul_lt_mul_of_pos_left (by omega) source
    rw [Nat.mul_one,← factor] at bigger
    exact False.elim (Nat.lt_irrefl _ bigger)

end NPFormal.ExactTwoLowerBounds
