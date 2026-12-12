import CliquePartitionWords
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MatchingPartitions
open CliquePartitionWords

def adjacent {n : Nat} (i j : Fin (2*n)) : Bool :=
  decide (i.val/2=j.val/2 ∧ i≠j)

def graph (n : Nat) : SymmetricGraphs.Instance where
  n := 2*n
  adjacent := adjacent
  symmetric i j := Bool.eq_iff_iff.mpr (by simp only [adjacent,eq_comm,ne_comm])

def target (n : Nat) : CliquePartitionWords.Instance := ⟨graph n,(2*n : Nat)⟩

abbrev ValidWord (n : Nat) := {w : Word (2*n) // Growth w ∧ Compatible (graph n) w}

def first (n : Nat) : Fin (2*(n+1)) := ⟨0,by omega⟩
def second (n : Nat) : Fin (2*(n+1)) := ⟨1,by omega⟩
def shift (n : Nat) (i : Fin (2*n)) : Fin (2*(n+1)) := ⟨i.val+2,by have := i.isLt; omega⟩

theorem position_cases {n : Nat} (i : Fin (2*(n+1))) :
    i=first n ∨ i=second n ∨ ∃ j,i=shift n j := by
  by_cases zero : i.val=0
  · exact .inl (Fin.ext zero)
  · by_cases one : i.val=1
    · exact .inr (.inl (Fin.ext one))
    · refine .inr (.inr ⟨⟨i.val-2,by have := i.isLt; omega⟩,?_⟩)
      exact Fin.ext (by change i.val=i.val-2+2; omega)

theorem front_edge (n : Nat) : (graph (n+1)).adjacent (first n) (second n)=true := by
  have different : first n≠second n := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have share : (first n).val/2=(second n).val/2 := by change 0/2=1/2; decide
  exact decide_eq_true ⟨share,different⟩

theorem no_first (n : Nat) (i : Fin (2*n)) : (graph (n+1)).adjacent (first n) (shift n i)=false := by
  apply decide_eq_false
  intro h
  have share := h.1
  change 0/2=(i.val+2)/2 at share
  omega

theorem no_second (n : Nat) (i : Fin (2*n)) : (graph (n+1)).adjacent (second n) (shift n i)=false := by
  apply decide_eq_false
  intro h
  have share := h.1
  change 1/2=(i.val+2)/2 at share
  omega

theorem shifted_edge (n : Nat) (i j : Fin (2*n)) :
    (graph (n+1)).adjacent (shift n i) (shift n j)=(graph n).adjacent i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [graph,adjacent,decide_eq_true_eq]
  have agree : ((shift n i).val/2=(shift n j).val/2) ↔ i.val/2=j.val/2 := by
    change (i.val+2)/2=(j.val+2)/2 ↔ _
    omega
  have ne : shift n i≠shift n j ↔ i≠j := by
    constructor
    · intro h eq
      exact h (congrArg (shift n) eq)
    · intro h eq
      apply h
      apply Fin.ext
      have same := congrArg Fin.val eq
      change i.val+2=j.val+2 at same
      omega
  rw [agree,ne]

def increment (split : Bool) : Nat := if split then 1 else 0
def width (split : Bool) : Nat := 1+increment split

theorem increment_lt (b : Bool) : increment b<width b := by unfold width; omega
theorem width_pos (b : Bool) : 0<width b := by unfold width; omega

def prepend {n : Nat} (split : Bool) (tail : Word (2*n)) (i : Fin (2*(n+1))) : Nat :=
  if head : i.val<2 then
    if i.val=0 then 0 else increment split
  else tail ⟨i.val-2,by have := i.isLt; omega⟩+width split

@[simp] theorem prepend_first {n : Nat} (b : Bool) (w : Word (2*n)) :
    prepend b w (first n)=0 := rfl

@[simp] theorem prepend_second {n : Nat} (b : Bool) (w : Word (2*n)) :
    prepend b w (second n)=increment b := rfl

@[simp] theorem prepend_shift {n : Nat} (b : Bool) (w : Word (2*n)) (i : Fin (2*n)) :
    prepend b w (shift n i)=w i+width b := by
  unfold prepend
  change (if h : i.val+2<2 then _ else _) = _
  rw [dite_eq_right (by omega : ¬ i.val+2<2)]
  exact congrArg (fun j => w j+width b) (Fin.ext (by change i.val+2-2=i.val; omega))

private theorem width_order (b : Bool) (c : Nat) (below : c<width b) :
    c=0 ∨ c=increment b ∧ 0<c := by
  cases b <;> simp [width,increment] at * <;> omega

theorem prepend_growth {n : Nat} (b : Bool) (w : Word (2*n)) (valid : Growth w) :
    Growth (prepend b w) := by
  intro i c low
  rcases position_cases i with rfl | rfl | ⟨j,rfl⟩
  · simp only [prepend_first] at low
    omega
  · have below : c<increment b := by simpa only [prepend_second] using low
    have zero : c=0 := by cases b <;> simp [increment] at below <;> omega
    exact ⟨first n,by change 0<1; decide,by rw [prepend_first,zero]⟩
  · rw [prepend_shift] at low
    by_cases earlier : c<width b
    · rcases width_order b c earlier with zero | ⟨one,_⟩
      · exact ⟨first n,by change 0<j.val+2; omega,by rw [prepend_first,zero]⟩
      · exact ⟨second n,by change 1<j.val+2; omega,by rw [prepend_second,one]⟩
    · obtain ⟨k,prior,same⟩ := valid j (c-width b) (by omega)
      exact ⟨shift n k,by change k.val+2<j.val+2; omega,by rw [prepend_shift,same]; omega⟩

theorem prepend_compatible {n : Nat} (b : Bool) (w : Word (2*n)) (valid : Compatible (graph n) w) :
    Compatible (graph (n+1)) (prepend b w) := by
  intro i j order same
  rcases position_cases i with rfl | rfl | ⟨a,rfl⟩
  · rcases position_cases j with rfl | rfl | ⟨c,rfl⟩
    · exact (Nat.lt_irrefl _ order).elim
    · exact front_edge n
    · simp only [prepend_first,prepend_shift] at same
      have := width_pos b
      omega
  · rcases position_cases j with rfl | rfl | ⟨c,rfl⟩
    · change 1<0 at order
      omega
    · exact (Nat.lt_irrefl _ order).elim
    · simp only [prepend_second,prepend_shift] at same
      have := increment_lt b
      omega
  · rcases position_cases j with rfl | rfl | ⟨c,rfl⟩
    · change a.val+2<0 at order
      omega
    · change a.val+2<1 at order
      omega
    · change a.val+2<c.val+2 at order
      simp only [prepend_shift] at same
      exact (shifted_edge n a c).trans (valid a c (by omega) (by omega))

def split {n : Nat} (w : ValidWord (n+1)) : Bool :=
  decide (w.val (first n)≠w.val (second n))

theorem head_zero {n : Nat} (w : ValidWord (n+1)) : w.val (first n)=0 :=
  Nat.eq_zero_of_le_zero (growth_label _ w.property.1 _)

theorem second_read {n : Nat} (w : ValidWord (n+1)) :
    w.val (second n)=increment (split w) := by
  have atMost : w.val (second n)≤1 := growth_label _ w.property.1 _
  unfold split
  rw [head_zero]
  by_cases zero : w.val (second n)=0
  · simp [zero,increment]
  · have one : w.val (second n)=1 := by omega
    rw [one]
    rfl

theorem tail_lower {n : Nat} (w : ValidWord (n+1)) (j : Fin (2*n)) :
    width (split w)≤w.val (shift n j) := by
  apply Nat.le_of_not_gt
  intro low
  rcases width_order _ _ low with zero | ⟨one,_⟩
  · have same := (head_zero w).trans zero.symm
    have bad := w.property.2 (first n) (shift n j) (by change 0<j.val+2; omega) same
    rw [no_first] at bad
    contradiction
  · have same := (second_read w).trans one.symm
    have bad := w.property.2 (second n) (shift n j) (by change 1<j.val+2; omega) same
    rw [no_second] at bad
    contradiction

def removeHead {n : Nat} (w : ValidWord (n+1)) : ValidWord n := by
  refine ⟨fun i => w.val (shift n i)-width (split w),?_,?_⟩
  · intro j c low
    change c<w.val (shift n j)-width (split w) at low
    have enough : c+width (split w)<w.val (shift n j) := by omega
    obtain ⟨i,early,same⟩ := w.property.1 (shift n j) _ enough
    rcases position_cases i with rfl | rfl | ⟨k,rfl⟩
    · have h := head_zero w
      have pos := width_pos (split w)
      omega
    · have h := second_read w
      have pos := increment_lt (split w)
      omega
    · refine ⟨k,by change k.val+2<j.val+2 at early; omega,?_⟩
      change w.val (shift n k)-width (split w)=c
      omega
  · intro i j prior same
    change w.val (shift n i)-width (split w)=w.val (shift n j)-width (split w) at same
    have eq : w.val (shift n i)=w.val (shift n j) := by
      have a := tail_lower w i
      have b := tail_lower w j
      omega
    have found := w.property.2 (shift n i) (shift n j) (by change i.val+2<j.val+2; omega) eq
    exact (shifted_edge n i j).symm.trans found

def addHead {n : Nat} (b : Bool) (w : ValidWord n) : ValidWord (n+1) :=
  ⟨prepend b w.val,prepend_growth b _ w.property.1,prepend_compatible b _ w.property.2⟩

theorem split_addHead {n : Nat} (b : Bool) (w : ValidWord n) : split (addHead b w)=b := by
  change decide (prepend b w.val (first n)≠prepend b w.val (second n))=b
  rw [prepend_first,prepend_second]
  cases b <;> rfl

def pairCodec (n : Nat) : WitnessEquiv (Bool × ValidWord n) (ValidWord (n+1)) where
  encode p := addHead p.1 p.2
  decode w := (split w,removeHead w)
  decode_encode p := by
    apply Prod.ext (split_addHead p.1 p.2)
    apply Subtype.ext
    funext j
    change prepend p.1 p.2.val (shift n j)-width (split (addHead p.1 p.2))=p.2.val j
    rw [prepend_shift,split_addHead,Nat.add_sub_cancel]
  encode_decode w := by
    apply Subtype.ext
    funext i
    change prepend (split w) (removeHead w).val i=w.val i
    rcases position_cases i with rfl | rfl | ⟨j,rfl⟩
    · rw [prepend_first,head_zero]
    · rw [prepend_second,second_read]
    · rw [prepend_shift]
      exact Nat.sub_add_cancel (tail_lower w j)

def bitsHead (n : Nat) : WitnessEquiv (Fin (n+1) → Bool) (Bool × (Fin n → Bool)) where
  encode w := (w 0,fun j => w j.succ)
  decode p := Fin.cases p.1 p.2
  decode_encode w := by funext j; exact Fin.cases rfl (fun _ => rfl) j
  encode_decode p := rfl

def words : (n : Nat) → WitnessEquiv (Fin n → Bool) (ValidWord n)
  | 0 => {
    encode _ := ⟨Fin.elim0,fun i => Fin.elim0 i,fun a => Fin.elim0 a⟩
    decode _ := Fin.elim0
    decode_encode _ := funext fun i => Fin.elim0 i
    encode_decode _ := Subtype.ext (funext fun i => Fin.elim0 i) }
  | n+1 => (bitsHead n).trans (((WitnessEquiv.refl Bool).product (words n)).trans (pairCodec n))

def witnesses (n : Nat) : WitnessEquiv (Fin n → Bool) (Solutions problem (target n)) :=
  (words n).trans ((WitnessEquiv.refl _).restrict _ _ (fun w => by
    constructor
    · intro good
      change 0≤((2*n : Nat) : Int) ∧ Bounded w (2*n) ∧ _
      exact ⟨Int.natCast_nonneg _,fun i => Nat.lt_of_le_of_lt (growth_label w good.1 i) i.isLt,good⟩
    · exact fun good => good.2.2))

end NPFormal.MatchingPartitions
