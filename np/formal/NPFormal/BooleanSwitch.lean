import NPFormal.ILPCosts
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.BooleanSwitch
open IntegerSums BinaryILP

def flip {A : Type} (mask w : A → Bool) : A → Bool :=
  fun i => if mask i then !(w i) else w i

theorem flip_flip {A : Type} (mask w : A → Bool) : flip mask (flip mask w)=w := by
  funext i
  cases value : mask i <;> simp [flip,value]

def switchedCoefficient {A : Type} (a : A → Int) (mask : A → Bool) : A → Int :=
  fun i => if mask i then -a i else a i

theorem term {A : Type} (a : A → Int) (mask w : A → Bool) (i : A) :
    a i*bit (flip mask w i)=switchedCoefficient a mask i*bit (w i)+a i*bit (mask i) := by
  cases m : mask i <;> cases v : w i <;> simp [flip,switchedCoefficient,bit,m,v] <;> omega

theorem dot_affine {A : Type} (xs : List A) (a : A → Int) (mask w : A → Bool) :
    dot xs a (flip mask w)=dot xs (switchedCoefficient a mask) w+dot xs a mask := by
  exact (total_congr xs _ _ (fun i _ => term a mask w i)).trans (total_add xs _ _)

def switchedRow {n : Nat} (r : Row n) (mask : Fin n → Bool) : Row n :=
  ⟨switchedCoefficient r.coefficient mask,r.rhs-r.lhs mask⟩

theorem row_semantics {n : Nat} (r : Row n) (mask w : Fin n → Bool) :
    (switchedRow r mask).lhs w≤(switchedRow r mask).rhs ↔ r.lhs (flip mask w)≤r.rhs := by
  have affine := (dot_affine (List.finRange n) r.coefficient mask w).symm
  change (switchedRow r mask).lhs w+r.lhs mask=r.lhs (flip mask w) at affine
  change (switchedRow r mask).lhs w≤r.rhs-r.lhs mask ↔ _
  omega

def output (p : Instance) (mask : Fin p.n → Bool) : Instance :=
  pack p.n (p.rows.map (fun r => switchedRow r mask))

def prefixOutput (p : Instance) (size : Nat) : Instance :=
  output p (fun i => decide (i.val<size))

def Packed (p : Instance) : Prop := pack p.n p.rows=p

theorem output_semantics (p : Instance) (mask w : Fin p.n → Bool) :
    accepts (output p mask) w ↔ accepts p (flip mask w) := by
  change ((p.rows.map (fun r => switchedRow r mask)).all (fun r => decide (r.lhs w≤r.rhs))=true) ↔
    p.rows.all (fun r => decide (r.lhs (flip mask w)≤r.rhs))=true
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro accepted r member
    exact (row_semantics r mask w).mp (accepted _ (List.mem_map.mpr ⟨r,member,rfl⟩))
  · intro accepted r member
    obtain ⟨original,inRows,same⟩ := List.mem_map.mp member
    subst r
    exact (row_semantics original mask w).mpr (accepted original inRows)

def witnesses (p : Instance) (mask : Fin p.n → Bool) :
    WitnessEquiv (Solutions problem p) (Solutions problem (output p mask)) where
  encode w := ⟨flip mask w.val,by
    apply (output_semantics p mask (flip mask w.val)).mpr
    have correct : accepts p w.val := w.property
    exact Eq.mpr (congrArg (accepts p) (flip_flip mask w.val)) correct⟩
  decode w := ⟨flip mask w.val,(output_semantics p mask w.val).mp w.property⟩
  decode_encode w := Subtype.ext (flip_flip mask w.val)
  encode_decode w := Subtype.ext (flip_flip mask w.val)

theorem coefficient_nonzero {A : Type} (a : A → Int) (mask : A → Bool) (i : A) :
    switchedCoefficient a mask i≠0 ↔ a i≠0 := by
  cases value : mask i <;> simp [switchedCoefficient,value]

theorem row_nonzeros {n : Nat} (r : Row n) (mask : Fin n → Bool) :
    rowNonzeros (switchedRow r mask)=rowNonzeros r := by
  have same : (fun i => decide ((switchedRow r mask).coefficient i≠0))=
      (fun i => decide (r.coefficient i≠0)) := by
    funext i
    cases value : mask i <;> simp [switchedRow,switchedCoefficient,value]
  unfold rowNonzeros
  rw [same]

theorem dimensions (p : Instance) (mask : Fin p.n → Bool) :
    (output p mask).n=p.n ∧ (output p mask).rows.length=p.rows.length ∧
      nonzeros (output p mask)=nonzeros p := by
  refine ⟨rfl,by simp [output,pack],?_⟩
  change ((p.rows.map (fun r => switchedRow r mask)).map rowNonzeros).sum=
    (p.rows.map rowNonzeros).sum
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun r _ => row_nonzeros r mask))

theorem cost_dominance (p : Instance) (a b : Fin p.n → Bool)
    (coefficientBound : (output p a).coefficientBits≤(output p b).coefficientBits)
    (rhsBound : (output p a).rhsBits≤(output p b).rhsBits) :
    ILPCosts.Below (output p a) (output p b) := by
  have first := dimensions p a
  have second := dimensions p b
  have nBound : (output p a).n≤(output p b).n := by omega
  have mBound : (output p a).rows.length≤(output p b).rows.length := by omega
  have nzBound : nonzeros (output p a)≤nonzeros (output p b) := by omega
  refine ⟨nBound,mBound,nzBound,coefficientBound,rhsBound,?_⟩
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul nBound mBound) coefficientBound)
    (Nat.mul_le_mul mBound rhsBound)

theorem zero_row {n : Nat} (r : Row n) : switchedRow r (fun _ => false)=r := by
  have coefficients : switchedCoefficient r.coefficient (fun _ => false)=r.coefficient := by
    funext i
    simp [switchedCoefficient]
  have zero : r.lhs (fun _ => false)=0 :=
    IntegerSums.total_zero _ _ (fun _ _ => by simp [IntegerSums.bit])
  change (⟨switchedCoefficient r.coefficient (fun _ => false),r.rhs-r.lhs (fun _ => false)⟩ : Row n)=r
  rw [coefficients,zero,Int.sub_zero]

theorem zero_pack (n : Nat) (rows : List (Row n)) :
    output (pack n rows) (fun _ => false)=pack n rows := by
  change pack n (rows.map (fun r => switchedRow r (fun _ => false)))=pack n rows
  have same : rows.map (fun r => switchedRow r (fun _ => false))=rows := by
    calc
      _=rows.map id := List.map_congr_left (fun r _ => zero_row r)
      _=rows := List.map_id rows
  rw [same]

theorem zero_output (p : Instance) : output p (fun _ => false)=pack p.n p.rows := by
  change pack p.n (p.rows.map (fun r => switchedRow r (fun _ => false)))=pack p.n p.rows
  have same : p.rows.map (fun r => switchedRow r (fun _ => false))=p.rows := by
    calc
      _=p.rows.map id := List.map_congr_left (fun r _ => zero_row r)
      _=p.rows := List.map_id p.rows
  rw [same]

theorem empty_pack (rows : List (Row 0)) (mask : Fin 0 → Bool) :
    output (pack 0 rows) mask=pack 0 rows := by
  have same : mask=(fun _ => false) := by funext i; exact Fin.elim0 i
  rw [same]
  exact zero_pack 0 rows

theorem prefix_empty (rows : List (Row 0)) (size : Nat) : prefixOutput (pack 0 rows) size=pack 0 rows :=
  empty_pack rows (fun i => decide (i.val<size))

end NPFormal.BooleanSwitch

