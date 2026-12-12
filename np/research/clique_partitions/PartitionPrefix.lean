import PartitionDomains
import NPFormal.PrivateLayout
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PartitionPrefix
open CliquePartitionWords PartitionDomains

def prefixMaximum {n : Nat} (w : Word n) : Nat → Nat
  | 0 => 0
  | i+1 => max (prefixMaximum w i) (if h : i<n then w ⟨i,h⟩ else 0)

theorem some_maximum {n : Nat} (w : Word n) (i : Nat)
    (positive : 0<prefixMaximum w i) :
    ∃ j : Fin n,j.val<i ∧ w j=prefixMaximum w i := by
  induction i with
  | zero => simp [prefixMaximum] at positive
  | succ i ih =>
    rw [prefixMaximum] at positive ⊢
    by_cases inRange : i<n
    · rw [dite_eq_left inRange] at positive ⊢
      by_cases last : prefixMaximum w i≤w ⟨i,inRange⟩
      · exact ⟨⟨i,inRange⟩,Nat.lt_succ_self _,(Nat.max_eq_right last).symm⟩
      · rw [Nat.max_eq_left (Nat.le_of_not_ge last)] at positive ⊢
        obtain ⟨j,before,eq⟩ := ih positive
        exact ⟨j,by omega,eq⟩
    · rw [dite_eq_right inRange,Nat.max_zero] at positive ⊢
      obtain ⟨j,before,eq⟩ := ih positive
      exact ⟨j,by omega,eq⟩

theorem earlier_le {n : Nat} (w : Word n) (j : Fin n) (i : Nat) (prior : j.val<i) :
    w j≤prefixMaximum w i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [prefixMaximum]
    by_cases last : j.val=i
    · have fit : i<n := last ▸ j.isLt
      rw [dite_eq_left fit]
      have eq : (⟨i,fit⟩ : Fin n)=j := Fin.ext last.symm
      rw [eq]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

def PrefixChecks {n : Nat} (w : Word n) : Prop :=
  ∀ i : Fin n,0<i.val → w i≤prefixMaximum w i.val+1

theorem valid_growth {n : Nat} (w : Word n) (first : ∀ i : Fin n,i.val=0 → w i=0) :
    PrefixChecks w↔Growth w := by
  rw [growth_stepwise]
  constructor
  · intro good i
    by_cases zero : w i=0
    · exact .inl zero
    · right
      have idx : 0<i.val := by
        exact Nat.pos_of_ne_zero (fun h => zero (first i h))
      have bound := good i idx
      by_cases prev : prefixMaximum w i.val=0
      · exact ⟨⟨0,Nat.lt_trans idx i.isLt⟩,idx,by omega⟩
      · obtain ⟨j,early,eq⟩ := some_maximum w i.val (by omega)
        exact ⟨j,early,by omega⟩
  · intro step i _
    rcases step i with z | ⟨j,prior,le⟩
    · omega
    · have seen := earlier_le w j i.val prior
      omega

abbrev fields {n : Nat} (k : Nat) (i : Fin n) : Nat := bits (labels k i)

-- PrivateLayout allocates the last block first. Reversing the row index gives
-- the ascending vertex order of the Python tape, with little-endian rows.
def total (n k : Nat) : Nat := PrivateBlocks.sum n (fun i => fields k i.rev)

def rowIndex {n : Nat} (k : Nat) (i : Fin n) (j : Fin (fields k i)) : Fin (total n k) :=
  PrivateLayout.privateIndex n (fun a => fields k a.rev) i.rev (Fin.cast (by simp) j)

def readRow {n : Nat} (k : Nat) (a : Fin (total n k) → Bool) (i : Fin n) :
    Fin (fields k i) → Bool :=
  fun j => a (rowIndex k i j)

def flatten {n : Nat} (k : Nat) (r : ∀ i : Fin n, Fin (fields k i) → Bool) :
    Fin (total n k) → Bool :=
  (PrivateLayout.privateAssignments n (fun i => fields k i.rev)).encode (fun i => r i.rev)

theorem field_cast {n : Nat} {d : Fin n → Nat} (r : ∀ i,Fin (d i) → Bool)
    {i j : Fin n} (same : i=j) (b : Fin (d i)) :
    r j (Fin.cast (congrArg d same) b)=r i b := by
  subst j
  rfl

theorem read_flatten {n : Nat} (k : Nat) (r : ∀ i : Fin n, Fin (fields k i) → Bool) (i : Fin n) :
    readRow k (flatten k r) i=r i := by
  funext j
  rw [readRow,flatten,rowIndex,PrivateLayout.private_read]
  exact field_cast r (Fin.rev_rev i).symm j

theorem flatten_read {n : Nat} (k : Nat) (a : Fin (total n k) → Bool) :
    flatten k (readRow k a) = a := by
  let e := PrivateLayout.privateAssignments n (fun i => fields k i.rev)
  have recover : (fun i : Fin n => readRow k a i.rev)=e.decode a := by
    funext i j
    have read := PrivateLayout.private_read n (fun a => fields k a.rev)
      (e.decode a) i.rev.rev (Fin.cast (by simp) j)
    change (e.encode (e.decode a)) (rowIndex k i.rev j)=_ at read
    exact (congrFun (e.encode_decode a) (rowIndex k i.rev j)).symm.trans
      (read.trans (field_cast (e.decode a) (Fin.rev_rev i).symm j))
  exact (congrArg e.encode recover).trans (e.encode_decode a)

def rawWord {n : Nat} (k : Nat) (a : Fin (total n k) → Bool) : Word n :=
  fun i => BitCodes.encode (fields k i) (readRow k a i)

def RawValid (p : CliquePartitionWords.Instance) (k : Nat)
    (a : Fin (total p.graph.n k) → Bool) : Prop :=
  (∀ i,rawWord k a i<labels k i) ∧ PrefixChecks (rawWord k a) ∧ Compatible p.graph (rawWord k a)

def encodeInput (p : CliquePartitionWords.Instance) (k : Nat)
    (u : Solutions problem p) : Fin (total p.graph.n k) → Bool :=
  flatten k (fun i => TemplateBridge.world (fields k i) (u.val i))

theorem decoded_input (p : CliquePartitionWords.Instance) (k : Nat) (u : Solutions problem p)
    (clamp : k=min p.graph.n p.bound.toNat) :
    rawWord k (encodeInput p k u)=u.val := by
  have hk := (cap_iff u.val u.property.2.2.1 p.bound.toNat).mpr u.property.2.1
  rw [←clamp] at hk
  funext i
  have fitsWord := Nat.lt_of_lt_of_le (in_domain u.property.2.2.1 hk i) (fits (labels k i))
  simp only [rawWord,encodeInput,read_flatten,BitCodes.encode_world _ _ fitsWord]

def rawCodec (p : CliquePartitionWords.Instance) (k : Nat) (nonnegative : 0≤p.bound)
    (clamp : k=min p.graph.n p.bound.toNat) :
    WitnessEquiv (Solutions problem p) {a // RawValid p k a} where
  encode u := ⟨encodeInput p k u,by
    have hk := (cap_iff u.val u.property.2.2.1 p.bound.toNat).mpr u.property.2.1
    rw [←clamp] at hk
    rw [RawValid,decoded_input p k u clamp]
    exact ⟨in_domain u.property.2.2.1 hk, (valid_growth u.val (fun i h => by
      have bound := growth_label u.val u.property.2.2.1 i
      omega)).mpr u.property.2.2.1,u.property.2.2.2⟩⟩
  decode a := ⟨rawWord k a.val,nonnegative,by
    intro i
    exact Nat.lt_of_lt_of_le (Nat.lt_min.mp (a.property.1 i)).2
      (clamp ▸ Nat.min_le_right _ _),(valid_growth _ (fun i h => by
        have zero := (Nat.lt_min.mp (a.property.1 i)).1
        omega)).mp a.property.2.1,a.property.2.2⟩
  decode_encode u := Subtype.ext (decoded_input p k u clamp)
  encode_decode a := by
    apply Subtype.ext
    change flatten k (fun i => TemplateBridge.world (fields k i) (rawWord k a.val i))=a.val
    simp only [rawWord,BitCodes.decode_encode,flatten_read]

end NPFormal.PartitionPrefix
