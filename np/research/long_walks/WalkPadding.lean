import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkPadding

abbrev Word (n : Nat) := Fin n → Fin (n+1)
abbrev Walk (n : Nat) := Σ len : Nat, Fin len → Fin n

def Present {n : Nat} (w : Word n) (i : Fin n) : Prop := w i ≠ Fin.last n

instance {n : Nat} (w : Word n) (i : Fin n) : Decidable (Present w i) :=
  inferInstanceAs (Decidable (w i ≠ Fin.last n))

def NoGap {n : Nat} (w : Word n) : Prop :=
  ∀ i j, j.val=i.val+1 → ¬Present w i → ¬Present w j

theorem absent_mono {n : Nat} (w : Word n) (nogap : NoGap w) (i j : Fin n)
    (before : i.val≤j.val) (absent : ¬Present w i) : ¬Present w j := by
  have forward : ∀ (d : Nat), ∀ (k : Fin n), k.val=i.val+d → ¬Present w k := by
    intro d
    induction d with
    | zero =>
      intro k atStart
      have same : k=i := Fin.ext (by simpa using atStart)
      rwa [same]
    | succ d ih =>
      intro k offset
      let prev : Fin n := ⟨i.val+d,by have := k.isLt; omega⟩
      exact nogap prev k (by change k.val=i.val+d+1; omega) (ih prev rfl)
  exact forward (j.val-i.val) j (by omega)

def cutoff {n : Nat} (w : Word n) : Nat := (List.ofFn w).findIdx (fun v => v == Fin.last n)

theorem cutoff_le {n : Nat} (w : Word n) : cutoff w≤n := by
  simpa only [cutoff,List.length_ofFn] using
    (List.findIdx_le_length (xs:=List.ofFn w) (p:=fun v => v == Fin.last n))

theorem present_before {n : Nat} (w : Word n) (i : Fin n) (early : i.val<cutoff w) : Present w i := by
  have misses := List.not_of_lt_findIdx (xs:=List.ofFn w) (p:=fun v => v == Fin.last n) early
  simpa [Present] using misses

theorem absent_at {n : Nat} (w : Word n) (live : cutoff w<n) : ¬Present w ⟨cutoff w,live⟩ := by
  have fit : cutoff w<(List.ofFn w).length := by simpa using live
  have found : ((List.ofFn w)[cutoff w]'fit == Fin.last n)=true :=
    List.findIdx_getElem (xs:=List.ofFn w) (p:=fun v => v == Fin.last n) (w:=fit)
  have datum : (List.ofFn w)[cutoff w]'fit=w ⟨cutoff w,live⟩ := List.getElem_ofFn fit
  exact fun present => present (datum.symm.trans (eq_of_beq found))

theorem present_iff {n : Nat} (w : Word n) (nogap : NoGap w) (i : Fin n) : Present w i ↔ i.val<cutoff w := by
  refine ⟨?_,present_before w i⟩
  intro actual
  by_cases h : i.val<cutoff w
  · exact h
  · have fit : cutoff w<n := by have := i.isLt; omega
    exact False.elim (absent_mono w nogap ⟨cutoff w,fit⟩ i (Nat.le_of_not_gt h) (absent_at w fit) actual)

theorem cutoff_unique {n : Nat} (w : Word n) (nogap : NoGap w) (k : Nat) (fits : k≤n)
    (same : ∀ i : Fin n, Present w i ↔ i.val<k) : cutoff w=k := by
  have bound := cutoff_le w
  have agreement (i : Fin n) : i.val<cutoff w ↔ i.val<k := (present_iff w nogap i).symm.trans (same i)
  by_cases first : cutoff w<k
  · exact False.elim (Nat.lt_irrefl _ ((agreement ⟨cutoff w,by omega⟩).mpr first))
  by_cases second : k<cutoff w
  · exact False.elim (Nat.lt_irrefl _ ((agreement ⟨k,by omega⟩).mp second))
  omega

def pad {n : Nat} (w : Walk n) : Word n := fun i =>
  if h : i.val<w.1 then (w.2 ⟨i.val,h⟩).castSucc else Fin.last n

theorem pad_present {n : Nat} (w : Walk n) (i : Fin n) : Present (pad w) i ↔ i.val<w.1 := by
  by_cases h : i.val<w.1
  · have diff : (w.2 ⟨i.val,h⟩).castSucc≠Fin.last n := by
      intro eq
      have bound := (w.2 ⟨i.val,h⟩).isLt
      have same := congrArg Fin.val eq
      simp only [Fin.val_castSucc,Fin.val_last] at same
      omega
    simp [Present,pad,h,diff]
  · simp [Present,pad,h]

theorem pad_nogap {n : Nat} (w : Walk n) : NoGap (pad w) := by
  intro i j next absent
  rw [pad_present] at absent ⊢
  omega

theorem present_lt {n : Nat} (w : Word n) (i : Fin n) (live : Present w i) : (w i).val<n := by
  have bound := (w i).isLt
  by_cases small : (w i).val<n
  · exact small
  · exact False.elim (live (Fin.ext (by simp only [Fin.val_last]; omega)))

def get {n : Nat} (w : Word n) (i : Fin n) (live : Present w i) : Fin n := (w i).castLT (present_lt w i live)

theorem get_value {n : Nat} (w : Word n) (i : Fin n) (live : Present w i) : (get w i live).castSucc=w i := rfl

def trim {n : Nat} (w : Word n) : Walk n :=
  ⟨cutoff w,fun i =>
    let j := i.castLE (cutoff_le w)
    get w j (present_before w j i.isLt)⟩

theorem word_heq {n a b : Nat} (size : a=b) (left : Fin a → Fin n) (right : Fin b → Fin n)
    (same : ∀ i j,i.val=j.val → left i=right j) : HEq left right := by
  subst b
  exact heq_of_eq (funext fun i => same i i rfl)

theorem trim_pad {n : Nat} (w : Walk n) (fits : w.1≤n) : trim (pad w)=w := by
  obtain ⟨len,word⟩ := w
  have size := cutoff_unique (pad ⟨len,word⟩) (pad_nogap ⟨len,word⟩) len fits (pad_present ⟨len,word⟩)
  apply Sigma.ext size
  apply word_heq size
  intro i j eq
  have before : i.val<len := by rw [eq]; exact j.isLt
  have index : (⟨i.val,before⟩ : Fin len)=j := Fin.ext eq
  apply Fin.ext
  change ((pad ⟨len,word⟩) (i.castLE (cutoff_le _))).val=(word j).val
  simp [pad,before,index]

theorem pad_trim {n : Nat} (w : Word n) (nogap : NoGap w) : pad (trim w)=w := by
  funext i
  by_cases h : i.val<cutoff w
  · have same : (⟨i.val,h⟩ : Fin (cutoff w)).castLE (cutoff_le w)=i := rfl
    simp only [pad,trim,dite_eq_left h,same,get_value]
  · have missing := fun live => h ((present_iff w nogap i).mp live)
    have eq : w i=Fin.last n := Classical.byContradiction missing
    simp [pad,trim,h,eq]

def codec (n lower : Nat) (fits : lower≤n) :
    WitnessEquiv {w : Walk n // lower≤w.1 ∧ w.1≤n}
      {w : Word n // NoGap w ∧ ∀ i : Fin n,i.val<lower → Present w i} where
  encode w := ⟨pad w.val,pad_nogap w.val,fun i before => (pad_present w.val i).mpr (by have := w.property.1; omega)⟩
  decode w := ⟨trim w.val,by
    change lower≤cutoff w.val
    by_cases h : cutoff w.val<lower
    · have p : cutoff w.val<n := by omega
      exact False.elim (absent_at w.val p (w.property.2 ⟨cutoff w.val,p⟩ h))
    · omega,cutoff_le w.val⟩
  decode_encode w := Subtype.ext (trim_pad w.val w.property.2)
  encode_decode w := Subtype.ext (pad_trim w.val w.property.1)

def Terminal {n : Nat} (w : Word n) (i : Fin n) : Prop :=
  Present w i ∧ ∀ j : Fin n,j.val=i.val+1 → ¬Present w j

theorem terminal_iff {n : Nat} (w : Word n) (noGap : NoGap w) (i : Fin n) :
    Terminal w i ↔ i.val+1=cutoff w := by
  rw [Terminal,present_iff w noGap]
  constructor
  · rintro ⟨here,after⟩
    by_cases before : i.val+1<cutoff w
    · have valid := cutoff_le w
      exact False.elim (after ⟨i.val+1,by omega⟩ rfl (present_before w _ before))
    · omega
  · intro h
    exact ⟨by omega,fun j succ live => by have := (present_iff w noGap j).mp live; omega⟩

end NPFormal.WalkPadding
