import NPFormal.PrivateBlocks
import NPFormal.GadgetSubstitution
set_option linter.unusedSimpArgs false

namespace NPFormal.PrivateLayout
open GadgetSubstitution

/-- Source coordinates precede a contiguous private interval. Empty intervals
    need no default value and introduce no extra assignment. -/
def join (p q : Nat) (A : Type) :
    WitnessEquiv ((Fin p → A) × (Fin q → A)) (Fin (p+q) → A) where
  encode w := Fin.addCases w.1 w.2
  decode a := (fun i => a (Fin.castAdd q i),fun i => a (Fin.natAdd p i))
  decode_encode w := by apply Prod.ext <;> funext i <;> simp
  encode_decode a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- Recursively allocate the last block first inside the private interval.
    This is a structural coordinate map, not enumeration of assignments. -/
def privateAssignments : (m : Nat) → (h : Fin m → Nat) →
    WitnessEquiv (∀ i, Fin (h i) → Bool) (Fin (PrivateBlocks.sum m h) → Bool)
  | 0,_ => {
      encode _ := fun i => Fin.elim0 i
      decode _ := fun i => Fin.elim0 i
      decode_encode a := by funext i; exact Fin.elim0 i
      encode_decode a := by funext i; exact Fin.elim0 i }
  | m+1,h => (PrivateBlocks.append m (fun i => Fin (h i) → Bool)).symm.trans
      (((WitnessEquiv.refl _).product
        (privateAssignments m (fun i => h i.castSucc))).trans
          (join (h (Fin.last m)) (PrivateBlocks.sum m (fun i => h i.castSucc)) Bool))

def assignment (n m : Nat) (h : Fin m → Nat) :
    WitnessEquiv ((Fin n → Bool) × (∀ i, Fin (h i) → Bool))
      (Fin (n+PrivateBlocks.sum m h) → Bool) :=
  ((WitnessEquiv.refl _).product (privateAssignments m h)).trans
    (join n (PrivateBlocks.sum m h) Bool)

/-- The actual ID of a private coordinate. Blocks are disjoint and zero-sized
    blocks contribute no coordinates. -/
def privateIndex : (m : Nat) → (h : Fin m → Nat) →
    (i : Fin m) → Fin (h i) → Fin (PrivateBlocks.sum m h)
  | 0,_ => fun i => Fin.elim0 i
  | m+1,h => Fin.lastCases (motive := fun i =>
      Fin (h i) → Fin (h (Fin.last m)+PrivateBlocks.sum m (fun k => h k.castSucc)))
      (fun j => Fin.castAdd (PrivateBlocks.sum m (fun i => h i.castSucc)) j)
      (fun i j => Fin.natAdd (h (Fin.last m))
        (privateIndex m (fun k => h k.castSucc) i j))

theorem private_read (m : Nat) (h : Fin m → Nat)
    (ys : ∀ i, Fin (h i) → Bool) (i : Fin m) (j : Fin (h i)) :
    (privateAssignments m h).encode ys (privateIndex m h i j) = ys i j := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i j
    · intro j
      rw [privateIndex,Fin.lastCases_last]
      simp [privateAssignments,privateIndex,WitnessEquiv.trans,WitnessEquiv.symm,
        WitnessEquiv.product,WitnessEquiv.refl,PrivateBlocks.append,join]
    · intro j
      rw [privateIndex,Fin.lastCases_castSucc]
      simpa [privateAssignments,privateIndex,WitnessEquiv.trans,WitnessEquiv.symm,
        WitnessEquiv.product,WitnessEquiv.refl,PrivateBlocks.append,join] using
          ih (fun k => h k.castSucc) (fun k => ys k.castSucc) k j

theorem private_index_injective (m : Nat) (h : Fin m → Nat)
    (i j : Fin m) (u : Fin (h i)) (v : Fin (h j))
    (same : privateIndex m h i u = privateIndex m h j v) : i=j ∧ u.val=v.val := by
  have block := congrArg ((privateAssignments m h).encode (fun k _ => k == i)) same
  simp only [private_read,beq_self_eq_true] at block
  have coord := congrArg ((privateAssignments m h).encode (fun _ t => t.val == u.val)) same
  simp only [private_read,beq_self_eq_true] at coord
  have ij : j=i := eq_of_beq block.symm
  have uv : v.val=u.val := eq_of_beq coord.symm
  exact ⟨ij.symm,uv.symm⟩

theorem source_read (n m : Nat) (h : Fin m → Nat)
    (x : Fin n → Bool) (ys : ∀ i, Fin (h i) → Bool) (i : Fin n) :
    (assignment n m h).encode (x,ys) (Fin.castAdd (PrivateBlocks.sum m h) i) = x i := by
  simp [assignment,WitnessEquiv.trans,WitnessEquiv.product,WitnessEquiv.refl,join]

theorem helper_read (n m : Nat) (h : Fin m → Nat)
    (x : Fin n → Bool) (ys : ∀ i, Fin (h i) → Bool) (i : Fin m) (j : Fin (h i)) :
    (assignment n m h).encode (x,ys) (Fin.natAdd n (privateIndex m h i j)) = ys i j := by
  simpa [assignment,WitnessEquiv.trans,WitnessEquiv.product,WitnessEquiv.refl,join] using
    private_read m h ys i j

def rename (n m : Nat) (h : Fin m → Nat) (i : Fin m) :
    Sum (Fin n) (Fin (h i)) → Signed (Fin (n+PrivateBlocks.sum m h)) :=
  Sum.elim (fun v => ⟨Fin.castAdd _ v,true⟩)
    (fun v => ⟨Fin.natAdd n (privateIndex m h i v),true⟩)

def emit (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin n) (Fin (h i)))) :
    Formula (Fin (n+PrivateBlocks.sum m h)) :=
  (List.finRange m).flatMap (fun i => substitute (rename n m h i) (rows i))

theorem pullback_assignment (n m : Nat) (h : Fin m → Nat)
    (x : Fin n → Bool) (ys : ∀ i, Fin (h i) → Bool) (i : Fin m) :
    pullback (rename n m h i) ((assignment n m h).encode (x,ys)) = Sum.elim x (ys i) := by
  funext v
  cases v with
  | inl v => exact source_read n m h x ys v
  | inr v => exact helper_read n m h x ys i v

/-- A flattened ordinary CNF checks exactly the independently allocated
    blocks. Its predicate contains no hidden source-validity test. -/
theorem emit_semantics (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin n) (Fin (h i))))
    (x : Fin n → Bool) (ys : ∀ i, Fin (h i) → Bool) :
    evaluate .cnf (emit n m h rows) ((assignment n m h).encode (x,ys)) = true ↔
      ∀ i, evaluate .cnf (rows i) (Sum.elim x (ys i)) = true := by
  have blocks : evaluate .cnf (emit n m h rows) ((assignment n m h).encode (x,ys)) =
      (List.finRange m).all (fun i => evaluate .cnf (rows i) (Sum.elim x (ys i))) := by
    simp only [emit,evaluate,List.all_flatMap]
    apply congrArg (fun f => (List.finRange m).all f)
    funext i
    change evaluate .cnf (substitute (rename n m h i) (rows i))
      ((assignment n m h).encode (x,ys)) = evaluate .cnf (rows i) (Sum.elim x (ys i))
    rw [evaluate_substitute,pullback_assignment]
  rw [blocks]
  simp only [List.all_eq_true,List.mem_finRange,forall_const]

theorem finRange_sum (m : Nat) (f : Fin m → Nat) :
    ((List.finRange m).map f).sum = PrivateBlocks.sum m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.finRange_succ_last,List.map_append,List.map_map,List.map_cons,
      List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,
      Function.comp_def,ih,PrivateBlocks.sum]
    exact Nat.add_comm _ _

theorem emit_clauses (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin n) (Fin (h i)))) :
    (emit n m h rows).length = PrivateBlocks.sum m (fun i => (rows i).length) := by
  simp only [emit,List.length_flatMap,substitute,List.length_map]
  exact finRange_sum m _

theorem emit_occurrences (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin n) (Fin (h i)))) :
    ((emit n m h rows).map List.length).sum =
      PrivateBlocks.sum m (fun i => ((rows i).map List.length).sum) := by
  simp only [emit,List.map_flatMap,substitute,List.map_map,
    Function.comp_def,List.length_map]
  have flatten : ∀ xs : List (Fin m),
      (xs.flatMap (fun i => (rows i).map List.length)).sum =
        (xs.map (fun i => ((rows i).map List.length).sum)).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]
  rw [flatten]
  exact finRange_sum m _

theorem emit_width (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin n) (Fin (h i)))) (k : Nat)
    (width : ∀ i, ∀ row ∈ rows i, row.length≤k) :
    ∀ row ∈ emit n m h rows, row.length≤k := by
  intro row member
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp member
  exact substitution_width _ _ k (width i) row hi

def Models (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin n) (Fin (h i)))) :=
  {a : Fin (n+PrivateBlocks.sum m h) → Bool // evaluate .cnf (emit n m h rows) a=true}

/-- Signed source wiring may identify ports. Raw slot counts are preserved;
    deleting duplicates or sharing private coordinates is a different class. -/
def wire {p n h : Nat} (ports : Fin p → Signed (Fin n)) :
    Sum (Fin p) (Fin h) → Signed (Sum (Fin n) (Fin h)) :=
  Sum.elim (fun v => ⟨.inl (ports v).var,(ports v).positive⟩) (fun v => ⟨.inr v,true⟩)

theorem wire_pullback {p n h : Nat} (ports : Fin p → Signed (Fin n))
    (x : Fin n → Bool) (y : Fin h → Bool) :
    pullback (wire ports) (Sum.elim x y) = Sum.elim (fun i => (ports i).eval x) y := by
  funext v
  cases v <;> rfl

theorem wire_semantics {p n h : Nat} (ports : Fin p → Signed (Fin n))
    (rows : Formula (Sum (Fin p) (Fin h))) (x : Fin n → Bool) (y : Fin h → Bool) :
    evaluate .cnf (substitute (wire ports) rows) (Sum.elim x y) =
      evaluate .cnf rows (Sum.elim (fun i => (ports i).eval x) y) := by
  rw [evaluate_substitute,wire_pullback]

def modelsEquiv (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin n) (Fin (h i)))) :
    WitnessEquiv (Models n m h rows)
      (PrivateBlocks.Target (fun _ : Fin n → Bool => True)
        (fun x i y => evaluate .cnf (rows i) (Sum.elim x y)=true)) :=
  ((assignment n m h).restrict _ _ (fun w => by
    simpa only [true_and] using (emit_semantics n m h rows w.1 w.2).symm)).symm

/-- Local fiber certificates are transported into ordinary flattened target
    witnesses. The target is only the emitted CNF, including unused bits. -/
def uniform (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin n) (Fin (h i))))
    (source : (Fin n → Bool) → Prop) (q : Fin m → Nat) (positive : ∀ i, 0<q i)
    (sound : ∀ x (ys : ∀ i, Fin (h i) → Bool),
      (∀ i, evaluate .cnf (rows i) (Sum.elim x (ys i))=true) → source x)
    (fibers : ∀ x : {x // source x}, ∀ i,
      WitnessEquiv {y : Fin (h i) → Bool // evaluate .cnf (rows i) (Sum.elim x.val y)=true}
        (Fin (q i))) :
    WitnessEquiv (Models n m h rows) ({x // source x} × Fin (PrivateBlocks.product m q)) :=
  (modelsEquiv n m h rows).trans
    (PrivateBlocks.glueUniform source (fun _ => True) _ q positive
      (fun x ys _ valid => sound x ys valid) (fun _ => True.intro) fibers)

theorem decision (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin n) (Fin (h i))))
    (source : (Fin n → Bool) → Prop)
    (sound : ∀ x (ys : ∀ i, Fin (h i) → Bool),
      (∀ i, evaluate .cnf (rows i) (Sum.elim x (ys i))=true) → source x)
    (complete : ∀ x : {x // source x}, ∀ i,
      Nonempty {y : Fin (h i) → Bool // evaluate .cnf (rows i) (Sum.elim x.val y)=true}) :
    Nonempty (Models n m h rows) ↔ Nonempty {x // source x} := by
  have localDecision := PrivateBlocks.decision source (fun _ => True)
    (fun x i y => evaluate .cnf (rows i) (Sum.elim x y)=true)
    (fun x ys _ valid => sound x ys valid) (fun _ => True.intro) complete
  constructor
  · rintro ⟨w⟩
    exact localDecision.mp ⟨(modelsEquiv n m h rows).encode w⟩
  · intro existsSource
    obtain ⟨w⟩ := localDecision.mpr existsSource
    exact ⟨(modelsEquiv n m h rows).decode w⟩

end NPFormal.PrivateLayout
