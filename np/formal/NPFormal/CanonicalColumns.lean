import NPFormal.GadgetSubstitution
set_option linter.unusedSimpArgs false

namespace NPFormal.CanonicalColumns
open GadgetSubstitution

def appendBit (n : Nat) : WitnessEquiv (Bool × (Fin n → Bool)) (Fin (n+1) → Bool) where
  encode w := Fin.lastCases w.1 w.2
  decode a := (a (Fin.last n),fun i => a i.castSucc)
  decode_encode w := by apply Prod.ext <;> simp
  encode_decode a := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def mapEnumeration {A B : Type} (e : WitnessEquiv A B) (ea : Enumeration A) : Enumeration B :=
  ea.map e

/-- All Boolean columns, in increasing little-endian numeric order. -/
def columns : (n : Nat) → Enumeration (Fin n → Bool)
  | 0 => ⟨[Fin.elim0],by simp,fun a => by simp; funext i; exact Fin.elim0 i⟩
  | n+1 => mapEnumeration (appendBit n) (BooleanGadgets.boolEnumeration.product (columns n))

theorem columns_length (n : Nat) : (columns n).values.length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [columns,mapEnumeration,Enumeration.map,List.length_map,Enumeration.product_length,ih]
    simp [BooleanGadgets.boolEnumeration,Nat.pow_succ,Nat.mul_comm]

instance columnDecidableEq (n : Nat) : DecidableEq (Fin n → Bool) := fun f g =>
  if h : ∀ i, f i = g i then isTrue (funext h) else isFalse (fun e => h (fun i => congrFun e i))

/-- Choose the last selected witness as the phase pivot, as in the Python
min(column,complement) convention. -/
def normalize {n : Nat} (a : Fin (n+1) → Bool) : Fin n → Bool :=
  fun i => Bool.xor (a i.castSucc) (a (Fin.last n))

def columnValue {n : Nat} (a : Fin n → Bool) : Fin (n+1) → Bool := Fin.lastCases false a

theorem column_phase {n : Nat} (a : Fin (n+1) → Bool) (r : Fin (n+1)) :
    Bool.xor (columnValue (normalize a) r) (a (Fin.last n)) = a r := by
  refine Fin.lastCases ?_ (fun i => ?_) r
  · simp [columnValue]
  · cases h0 : a (Fin.last n) <;> cases h1 : a i.castSucc <;> simp [columnValue,normalize,h0,h1]

def represented {n b : Nat} (boundary : Fin (n+1) → Fin b → Bool) (col : Fin n → Bool) : Bool :=
  (List.finRange b).any (fun i => normalize (fun r => boundary r i) == col)

def missing {n b : Nat} (boundary : Fin (n+1) → Fin b → Bool) : List (Fin n → Bool) :=
  (columns n).values.filter (fun col => !(represented boundary col))

def representedColumns {n b : Nat} (boundary : Fin (n+1) → Fin b → Bool) : List (Fin n → Bool) :=
  (columns n).values.filter (represented boundary)

theorem filter_partition_length {A : Type} (p : A → Bool) (xs : List A) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases hp : p a <;> simp [hp] at * <;> omega

/-- The number of new helper classes is exactly all complement pairs minus
the distinct classes already supplied by retained ports. -/
theorem missing_count {n b : Nat} (boundary : Fin (n+1) → Fin b → Bool) :
    (missing boundary).length = 2^n - (representedColumns boundary).length := by
  have h := filter_partition_length (represented boundary) (columns n).values
  rw [columns_length] at h
  change ((columns n).values.filter (fun col => !represented boundary col)).length = _
  unfold representedColumns
  omega

abbrev TargetVars {n b : Nat} (boundary : Fin (n+1) → Fin b → Bool) :=
  Sum (Fin b) (Fin (missing boundary).length)

def canonical {n b : Nat} (boundary : Fin (n+1) → Fin b → Bool) (r : Fin (n+1)) :
    TargetVars boundary → Bool
  | .inl i => boundary r i
  | .inr i => columnValue ((missing boundary).get i) r

theorem normalized_literal_covers {n b : Nat} (boundary : Fin (n+1) → Fin b → Bool)
    (col : Fin n → Bool) :
    ∃ l : Signed (TargetVars boundary), ∀ r, l.eval (canonical boundary r) = columnValue col r := by
  by_cases h : represented boundary col = true
  · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
    have he : normalize (fun r => boundary r i) = col := by simpa using hi
    refine ⟨⟨.inl i,!(boundary (Fin.last n) i)⟩,?_⟩
    intro r
    have hp := column_phase (fun r => boundary r i) r
    rw [he] at hp
    cases hs : boundary (Fin.last n) i <;> cases hv : boundary r i <;>
      cases hc : columnValue col r <;> simp [hs,hv,hc] at hp <;>
      simp [Signed.eval,canonical,hs,hv,hc] <;> contradiction
  · have hm : col ∈ missing boundary := List.mem_filter.mpr ⟨(columns n).complete col,by simpa using h⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    refine ⟨⟨.inr i,true⟩,fun r => ?_⟩
    change columnValue ((missing boundary).get i) r = columnValue col r
    rw [hi]

theorem literal_covers {n b : Nat} (boundary : Fin (n+1) → Fin b → Bool)
    (col : Fin (n+1) → Bool) :
    ∃ l : Signed (TargetVars boundary), ∀ r, l.eval (canonical boundary r) = col r := by
  obtain ⟨l,hl⟩ := normalized_literal_covers boundary (normalize col)
  refine ⟨if col (Fin.last n) then l.neg else l,?_⟩
  intro r
  have hp := column_phase col r
  cases hc : col (Fin.last n)
  · simpa [hc,hl r] using hp
  · simpa [hc,eval_neg,hl r] using hp

/-- Every finite chosen-witness matrix can be compressed into the canonical
missing-column domain while fixing every boundary port for all assignments. -/
theorem canonical_substitution {n b : Nat} {H : Type}
    (boundary : Fin (n+1) → Fin b → Bool) (privateRows : Fin (n+1) → H → Bool) :
    ∃ rename : Sum (Fin b) H → Signed (TargetVars boundary),
      (∀ i, rename (.inl i) = ⟨.inl i,true⟩) ∧
      ∀ r v, (rename v).eval (canonical boundary r) = Sum.elim (boundary r) (privateRows r) v := by
  classical
  have coverage : ∀ h, ∃ l : Signed (TargetVars boundary),
      ∀ r, l.eval (canonical boundary r) = privateRows r h := fun h => literal_covers boundary (fun r => privateRows r h)
  let rename : Sum (Fin b) H → Signed (TargetVars boundary) :=
    Sum.elim (fun i => ⟨.inl i,true⟩) (fun h => Classical.choose (coverage h))
  refine ⟨rename,fun _ => rfl,?_⟩
  intro r v
  cases v with
  | inl i => rfl
  | inr h => exact Classical.choose_spec (coverage h) r

def Realizes {V : Type} {b : Nat} (kind : Kind) (rows : Formula (Sum (Fin b) V))
    (relation : (Fin b → Bool) → Prop) : Prop :=
  ∀ x, relation x ↔ ∃ a, (fun i => a (.inl i)) = x ∧ evaluate kind rows a = true

theorem canonical_gadget {n b : Nat} {H : Type} (kind : Kind)
    (boundary : Fin (n+1) → Fin b → Bool) (privateRows : Fin (n+1) → H → Bool)
    (rows : Formula (Sum (Fin b) H)) (relation : (Fin b → Bool) → Prop)
    (sound : ∀ a, evaluate kind rows a = true → relation (fun i => a (.inl i)))
    (completeRows : ∀ x, relation x → ∃ r, boundary r = x)
    (selectedValid : ∀ r, evaluate kind rows (Sum.elim (boundary r) (privateRows r)) = true) :
    ∃ target : Formula (TargetVars boundary),
      target.length = rows.length ∧ target.map List.length = rows.map List.length ∧
      Realizes kind target relation := by
  obtain ⟨rename,fixed,matrix⟩ := canonical_substitution boundary privateRows
  refine ⟨substitute rename rows,(substitution_sizes rename rows).1,
    (substitution_sizes rename rows).2,?_⟩
  apply matrix_identification kind rows rename (fun a i => a (.inl i))
    (fun a i => a (.inl i)) relation boundary
    (fun r => Sum.elim (boundary r) (privateRows r)) (canonical boundary)
    sound completeRows selectedValid matrix (fun _ => rfl)
  intro a
  funext i
  change (rename (.inl i)).eval a = a (.inl i)
  rw [fixed]
  rfl

/-- A checked lower bound in this finite canonical domain is a lower bound
over every finite original helper count. Only decision semantics are used. -/
theorem all_helper_lower_bound {n b : Nat} (kind : Kind)
    (boundary : Fin (n+1) → Fin b → Bool) (relation : (Fin b → Bool) → Prop)
    (positive : ∀ r, relation (boundary r))
    (completeRows : ∀ x, relation x → ∃ r, boundary r = x) (minimum : Nat)
    (lower : ∀ target : Formula (TargetVars boundary),
      Realizes kind target relation → minimum ≤ target.length) :
    ∀ (H : Type) (rows : Formula (Sum (Fin b) H)),
      Realizes kind rows relation → minimum ≤ rows.length := by
  classical
  intro H rows hr
  have choices : ∀ r, ∃ a : Sum (Fin b) H → Bool,
      (fun i => a (.inl i)) = boundary r ∧ evaluate kind rows a = true :=
    fun r => (hr (boundary r)).mp (positive r)
  let chosen r := Classical.choose (choices r)
  have chosenPort r i : chosen r (.inl i) = boundary r i :=
    congrFun (Classical.choose_spec (choices r)).1 i
  have selected r : evaluate kind rows (Sum.elim (boundary r) (fun h => chosen r (.inr h))) = true := by
    have eq : Sum.elim (boundary r) (fun h => chosen r (.inr h)) = chosen r := by
      funext v
      cases v with
      | inl i => exact (chosenPort r i).symm
      | inr h => rfl
    rw [eq]
    exact (Classical.choose_spec (choices r)).2
  obtain ⟨target,hs,_,ht⟩ := canonical_gadget kind boundary (fun r h => chosen r (.inr h)) rows relation
    (fun a ha => (hr (fun i => a (.inl i))).mpr ⟨a,rfl,ha⟩) completeRows selected
  have hm := lower target ht
  rwa [hs] at hm

def RealizesOn {V : Type} {b : Nat} (kind : Kind) (rows : Formula (Sum (Fin b) V))
    (relation domain : (Fin b → Bool) → Prop) : Prop :=
  ∀ x, domain x → (relation x ↔ ∃ a, (fun i => a (.inl i)) = x ∧ evaluate kind rows a = true)

theorem canonical_gadget_on {n b : Nat} {H : Type} (kind : Kind)
    (boundary : Fin (n+1) → Fin b → Bool) (privateRows : Fin (n+1) → H → Bool)
    (rows : Formula (Sum (Fin b) H)) (relation domain : (Fin b → Bool) → Prop)
    (sound : ∀ a, domain (fun i => a (.inl i)) → evaluate kind rows a = true → relation (fun i => a (.inl i)))
    (completeRows : ∀ x, domain x → relation x → ∃ r, boundary r = x)
    (selectedValid : ∀ r, evaluate kind rows (Sum.elim (boundary r) (privateRows r)) = true) :
    ∃ target : Formula (TargetVars boundary),
      target.length = rows.length ∧ target.map List.length = rows.map List.length ∧
      (∀ r, evaluate kind target (canonical boundary r) = true) ∧
      RealizesOn kind target relation domain := by
  obtain ⟨rename,fixed,matrix⟩ := canonical_substitution boundary privateRows
  refine ⟨substitute rename rows,(substitution_sizes rename rows).1,
    (substitution_sizes rename rows).2,?_,?_⟩
  · intro r
    rw [evaluate_substitute]
    have hm : pullback rename (canonical boundary r) = Sum.elim (boundary r) (privateRows r) :=
      funext (matrix r)
    rw [hm]
    exact selectedValid r
  · apply matrix_identification_on kind rows rename (fun a i => a (.inl i))
      (fun a i => a (.inl i)) relation domain boundary
      (fun r => Sum.elim (boundary r) (privateRows r)) (canonical boundary)
      sound completeRows selectedValid matrix (fun _ => rfl)
    intro a
    funext i
    change (rename (.inl i)).eval a = a (.inl i)
    rw [fixed]
    rfl

/-- Domain restrictions such as an explicitly anchored reference are retained
ports. Fixed-port substitution preserves them on every target assignment. -/
theorem all_helper_lower_bound_on {n b : Nat} (kind : Kind)
    (boundary : Fin (n+1) → Fin b → Bool) (relation domain : (Fin b → Bool) → Prop)
    (positive : ∀ r, domain (boundary r) ∧ relation (boundary r))
    (completeRows : ∀ x, domain x → relation x → ∃ r, boundary r = x)
    (shape : List Nat → Prop) (minimum : Nat)
    (lower : ∀ target : Formula (TargetVars boundary),
      shape (target.map List.length) →
      (∀ r, evaluate kind target (canonical boundary r) = true) →
      RealizesOn kind target relation domain → minimum ≤ target.length) :
    ∀ (H : Type) (rows : Formula (Sum (Fin b) H)),
      shape (rows.map List.length) → RealizesOn kind rows relation domain → minimum ≤ rows.length := by
  classical
  intro H rows hshape hr
  have choices : ∀ r, ∃ a : Sum (Fin b) H → Bool,
      (fun i => a (.inl i)) = boundary r ∧ evaluate kind rows a = true :=
    fun r => (hr (boundary r) (positive r).1).mp (positive r).2
  let chosen r := Classical.choose (choices r)
  have selected r : evaluate kind rows (Sum.elim (boundary r) (fun h => chosen r (.inr h))) = true := by
    have eq : Sum.elim (boundary r) (fun h => chosen r (.inr h)) = chosen r := by
      funext v
      cases v with
      | inl i => exact (congrFun (Classical.choose_spec (choices r)).1 i).symm
      | inr h => rfl
    rw [eq]
    exact (Classical.choose_spec (choices r)).2
  obtain ⟨target,hs,hwidth,hchosen,ht⟩ := canonical_gadget_on kind boundary (fun r h => chosen r (.inr h)) rows relation domain
    (fun a hd ha => (hr (fun i => a (.inl i)) hd).mpr ⟨a,rfl,ha⟩) completeRows selected
  have hm := lower target (hwidth ▸ hshape) hchosen ht
  rwa [hs] at hm

end NPFormal.CanonicalColumns
