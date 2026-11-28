import NPFormal.FullAdderCell
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.FunctionalBlocks
open GadgetSubstitution

structure Block (n h : Nat) where
  rows : Formula (Fin (n+h))
  values : (Fin n → Bool) → (Fin h → Bool)
  correct : ∀ x y, evaluate .cnf rows ((PrivateLayout.join n h Bool).encode (x,y)) = true ↔
    y = values x

def read {n h : Nat} (w : Fin (n+h) → Bool) : Fin n → Bool :=
  ((PrivateLayout.join n h Bool).decode w).1

def extend {n h : Nat} (b : Block n h) (w : Fin n → Bool) : Fin (n+h) → Bool :=
  (PrivateLayout.join n h Bool).encode (w,b.values w)

theorem read_extend {n h : Nat} (b : Block n h) (w : Fin n → Bool) :
    read (extend b w) = w :=
  congrArg Prod.fst ((PrivateLayout.join n h Bool).decode_encode (w,b.values w))

theorem extend_satisfies {n h : Nat} (b : Block n h) (w : Fin n → Bool) :
    evaluate .cnf b.rows (extend b w) = true := (b.correct w _).mpr rfl

theorem extend_read {n h : Nat} (b : Block n h) (w : Fin (n+h) → Bool)
    (accepted : evaluate .cnf b.rows w = true) : extend b (read w) = w := by
  let split := (PrivateLayout.join n h Bool).decode w
  have joined : (PrivateLayout.join n h Bool).encode split = w :=
    (PrivateLayout.join n h Bool).encode_decode w
  have good : evaluate .cnf b.rows ((PrivateLayout.join n h Bool).encode split) = true := by
    rw [joined]
    exact accepted
  have helpers := (b.correct split.1 split.2).mp good
  calc
    extend b (read w) = (PrivateLayout.join n h Bool).encode split := by
      apply congrArg (PrivateLayout.join n h Bool).encode
      exact Prod.ext rfl helpers.symm
    _ = w := joined

def lift (n h : Nat) (v : Fin n) : Signed (Fin (n+h)) := ⟨Fin.castAdd h v,true⟩

def frame {n h : Nat} (b : Block n h) (old : Formula (Fin n)) : Formula (Fin (n+h)) :=
  substitute (lift n h) old ++ b.rows

theorem frame_semantics {n h : Nat} (b : Block n h) (old : Formula (Fin n))
    (w : Fin (n+h) → Bool) : evaluate .cnf (frame b old) w = true ↔
      evaluate .cnf old (read w) = true ∧ evaluate .cnf b.rows w = true := by
  have same : pullback (lift n h) w = read w := rfl
  simp only [frame,evaluate,List.all_append,Bool.and_eq_true]
  change evaluate .cnf (substitute (lift n h) old) w = true ∧ _ ↔ _
  rw [evaluate_substitute,same]
  rfl

def witnesses {n h : Nat} (b : Block n h) (old : Formula (Fin n)) :
    WitnessEquiv {w : Fin n → Bool // evaluate .cnf old w = true}
      {w : Fin (n+h) → Bool // evaluate .cnf (frame b old) w = true} where
  encode w := ⟨extend b w.val,(frame_semantics b old _).mpr
    ⟨by rw [read_extend];exact w.property,extend_satisfies b w.val⟩⟩
  decode w := ⟨read w.val,((frame_semantics b old w.val).mp w.property).1⟩
  decode_encode w := Subtype.ext (read_extend b w.val)
  encode_decode w := Subtype.ext (extend_read b w.val
    ((frame_semantics b old w.val).mp w.property).2)

def ordinaryWitnesses {n h : Nat} (b : Block n h) (old : Formula (Fin n)) :
    WitnessEquiv (Solutions satProblem (FiniteCNF.formula n old))
      (Solutions satProblem (FiniteCNF.formula (n+h) (frame b old))) :=
  (FiniteCNF.formulaWitnesses n old).symm.trans
    ((witnesses b old).trans (FiniteCNF.formulaWitnesses (n+h) (frame b old)))

def strictWitnesses {n h : Nat} (b : Block n h) (old : Formula (Fin n)) :
    WitnessEquiv ((Solutions satProblem (FiniteCNF.formula n old)) × Bool)
      (Solutions satProblem (FiniteCNF.formula ((n+h)+1) (CNFFreeBit.rows (frame b old)))) :=
  (((FiniteCNF.formulaWitnesses n old).symm.trans (witnesses b old)).product
    (WitnessEquiv.refl Bool)).trans
      ((CNFFreeBit.modelEquiv (frame b old)).symm.trans
        (FiniteCNF.formulaWitnesses ((n+h)+1) (CNFFreeBit.rows (frame b old))))

theorem count_eq {n h : Nat} (b : Block n h) (old : Formula (Fin n)) :
    EncodingBounds.modelCount (FiniteCNF.formula (n+h) (frame b old)).n
      (PalomarBridge.formula (FiniteCNF.formula (n+h) (frame b old))) =
    EncodingBounds.modelCount (FiniteCNF.formula n old).n
      (PalomarBridge.formula (FiniteCNF.formula n old)) := by
  have equal := OrdinaryCNF.count_of_equiv _ (ordinaryWitnesses b old)
    (OrdinaryCNF.enumeration (FiniteCNF.formula n old))
  simpa only [OrdinaryCNF.enumeration_length] using equal

theorem strict_count_eq {n h : Nat} (b : Block n h) (old : Formula (Fin n)) :
    EncodingBounds.modelCount (FiniteCNF.formula ((n+h)+1) (CNFFreeBit.rows (frame b old))).n
      (PalomarBridge.formula (FiniteCNF.formula ((n+h)+1) (CNFFreeBit.rows (frame b old)))) =
    EncodingBounds.modelCount (FiniteCNF.formula n old).n
      (PalomarBridge.formula (FiniteCNF.formula n old))*2 := by
  have equal := OrdinaryCNF.count_of_equiv _ (strictWitnesses b old)
    ((OrdinaryCNF.enumeration (FiniteCNF.formula n old)).product BooleanGadgets.boolEnumeration)
  simpa only [Enumeration.product_length,OrdinaryCNF.enumeration_length,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil] using equal

theorem parameters {n h : Nat} (b : Block n h) (old : Formula (Fin n)) :
    (frame b old).length = old.length+b.rows.length ∧
    ((frame b old).map List.length).sum = (old.map List.length).sum+(b.rows.map List.length).sum := by
  have size := substitution_sizes (lift n h) old
  simp [frame,List.length_append,List.map_append,List.sum_append,size.1,size.2]

theorem width {n h : Nat} (b : Block n h) (old : Formula (Fin n)) (k : Nat)
    (oldWidth : ∀ row ∈ old, row.length ≤ k) (newWidth : ∀ row ∈ b.rows, row.length ≤ k) :
    ∀ row ∈ frame b old, row.length ≤ k := by
  intro row member
  rcases List.mem_append.mp member with first | second
  · exact substitution_width (lift n h) old k oldWidth row first
  · exact newWidth row second

def fullAdder {n : Nat} (a b c : Signed (Fin n)) : Block n 3 where
  rows := FullAdderCell.rows a b c
  values w := FullAdderCell.values (a.eval w) (b.eval w) (c.eval w)
  correct := FullAdderCell.semantics a b c

def empty (n : Nat) : Block n 0 where
  rows := []
  values _ i := Fin.elim0 i
  correct _ y := by
    constructor
    · intro _;funext i;exact Fin.elim0 i
    · intro _;rfl

def conjunctionWitnesses {n : Nat} (first second : Formula (Fin n)) :
    WitnessEquiv {a : {w : Fin n → Bool // evaluate .cnf first w = true} //
        evaluate .cnf second a.val = true}
      {w : Fin n → Bool // evaluate .cnf (first++second) w = true} where
  encode a := ⟨a.val.val,by
    simpa only [evaluate,List.all_append,Bool.and_eq_true] using And.intro a.val.property a.property⟩
  decode w := by
    have both : evaluate .cnf first w.val=true ∧ evaluate .cnf second w.val=true := by
      simpa only [evaluate,List.all_append,Bool.and_eq_true] using w.property
    exact ⟨⟨w.val,both.1⟩,both.2⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def taggedWitnesses {A : Type} {n : Nat} (rows : Formula (Fin n))
    (e : WitnessEquiv A {w : Fin n → Bool // evaluate .cnf rows w = true}) :
    WitnessEquiv (A × Bool) (Solutions satProblem (FiniteCNF.formula (n+1) (CNFFreeBit.rows rows))) :=
  (e.product (WitnessEquiv.refl Bool)).trans
    ((CNFFreeBit.modelEquiv rows).symm.trans (FiniteCNF.formulaWitnesses (n+1) (CNFFreeBit.rows rows)))

theorem tagged_count {A : Type} {n : Nat} (rows : Formula (Fin n))
    (e : WitnessEquiv A {w : Fin n → Bool // evaluate .cnf rows w = true}) (sources : Enumeration A) :
    EncodingBounds.modelCount (FiniteCNF.formula (n+1) (CNFFreeBit.rows rows)).n
      (PalomarBridge.formula (FiniteCNF.formula (n+1) (CNFFreeBit.rows rows))) = sources.values.length*2 := by
  have equal := OrdinaryCNF.count_of_equiv _ (taggedWitnesses rows e)
    (sources.product BooleanGadgets.boolEnumeration)
  simpa only [Enumeration.product_length,BooleanGadgets.boolEnumeration,
    List.length_cons,List.length_nil] using equal

/- Absolute source/target dimensions avoid casts from reassociating a sum of
   heterogeneous block sizes. Blocks may inspect every preceding coordinate. -/
inductive Program : Nat → Nat → Type where
  | nil (n : Nat) : Program n n
  | snoc {n m h : Nat} (prior : Program n m) (block : Block m h) : Program n (m+h)

namespace Program

def rows {n N : Nat} : Program n N → Formula (Fin N)
  | .nil _ => []
  | .snoc prior block => frame block (rows prior)

def concat {n m N : Nat} (p : Program n m) : Program m N → Program n N
  | .nil _ => p
  | .snoc prior block => .snoc (concat p prior) block

def witnesses {n N : Nat} : (p : Program n N) →
    WitnessEquiv (Fin n → Bool) {w : Fin N → Bool // evaluate .cnf (rows p) w = true}
  | .nil _ => {
      encode w := ⟨w,rfl⟩
      decode w := w.val
      decode_encode _ := rfl
      encode_decode _ := rfl }
  | .snoc prior block => (witnesses prior).trans (FunctionalBlocks.witnesses block (rows prior))

def ordinaryWitnesses {n N : Nat} (p : Program n N) :
    WitnessEquiv (Fin n → Bool) (Solutions satProblem (FiniteCNF.formula N (rows p))) :=
  (witnesses p).trans (FiniteCNF.formulaWitnesses N (rows p))

def eval {n N : Nat} : Program n N → (Fin n → Bool) → (Fin N → Bool)
  | .nil _,w => w
  | .snoc prior block,w => extend block (eval prior w)

theorem encode_eval {n N : Nat} (p : Program n N) (w : Fin n → Bool) :
    ((witnesses p).encode w).val = eval p w := by
  induction p with
  | nil => rfl
  | snoc prior block ih =>
    change extend block (((witnesses prior).encode w).val) = extend block (eval prior w)
    rw [ih]

theorem concat_eval {n m N : Nat} (p : Program n m) (q : Program m N) (w : Fin n → Bool) :
    eval (concat p q) w = eval q (eval p w) := by
  induction q with
  | nil => rfl
  | snoc prior block ih =>
    change extend block (eval (concat p prior) w) = extend block (eval prior (eval p w))
    rw [ih]

def framedRows {n N : Nat} : Program n N → Formula (Fin n) → Formula (Fin N)
  | .nil _,old => old
  | .snoc prior block,old => frame block (framedRows prior old)

def framedWitnesses {n N : Nat} : (p : Program n N) → (old : Formula (Fin n)) →
    WitnessEquiv {w : Fin n → Bool // evaluate .cnf old w = true}
      {w : Fin N → Bool // evaluate .cnf (framedRows p old) w = true}
  | .nil _,_ => WitnessEquiv.refl _
  | .snoc prior block,old => (framedWitnesses prior old).trans
      (FunctionalBlocks.witnesses block (framedRows prior old))

def ordinaryFramedWitnesses {n N : Nat} (p : Program n N) (old : Formula (Fin n)) :
    WitnessEquiv (Solutions satProblem (FiniteCNF.formula n old))
      (Solutions satProblem (FiniteCNF.formula N (framedRows p old))) :=
  (FiniteCNF.formulaWitnesses n old).symm.trans
    ((framedWitnesses p old).trans (FiniteCNF.formulaWitnesses N (framedRows p old)))

theorem concat_rows {n m N : Nat} (p : Program n m) (q : Program m N) :
    rows (concat p q) = framedRows q (rows p) := by
  induction q with
  | nil => rfl
  | snoc prior block ih => simp only [concat,rows,framedRows,ih]

theorem concat_framed {n m N : Nat} (p : Program n m) (q : Program m N) (old : Formula (Fin n)) :
    framedRows (concat p q) old = framedRows q (framedRows p old) := by
  induction q with
  | nil => rfl
  | snoc prior block ih => simp only [concat,framedRows,ih]

theorem framed_encode_eval {n N : Nat} (p : Program n N) (old : Formula (Fin n))
    (w : {w : Fin n → Bool // evaluate .cnf old w = true}) :
    ((framedWitnesses p old).encode w).val = eval p w.val := by
  induction p with
  | nil => rfl
  | snoc prior block ih =>
    change extend block (((framedWitnesses prior old).encode w).val) = extend block (eval prior w.val)
    rw [ih]

theorem framed_count_eq {n N : Nat} (p : Program n N) (old : Formula (Fin n)) :
    EncodingBounds.modelCount (FiniteCNF.formula N (framedRows p old)).n
      (PalomarBridge.formula (FiniteCNF.formula N (framedRows p old))) =
    EncodingBounds.modelCount (FiniteCNF.formula n old).n
      (PalomarBridge.formula (FiniteCNF.formula n old)) := by
  have equal := OrdinaryCNF.count_of_equiv _ (ordinaryFramedWitnesses p old)
    (OrdinaryCNF.enumeration (FiniteCNF.formula n old))
  simpa only [OrdinaryCNF.enumeration_length] using equal

def assertedWitnesses {n N : Nat} (p : Program n N) (extra : Formula (Fin N)) :
    WitnessEquiv {w : Fin n → Bool // evaluate .cnf extra (eval p w) = true}
      {w : Fin N → Bool // evaluate .cnf (rows p++extra) w = true} :=
  ((witnesses p).restrict _ _ (fun w => by rw [encode_eval])).trans
    (conjunctionWitnesses (rows p) extra)

def ordinaryAssertedWitnesses {n N : Nat} (p : Program n N) (extra : Formula (Fin N)) :
    WitnessEquiv {w : Fin n → Bool // evaluate .cnf extra (eval p w) = true}
      (Solutions satProblem (FiniteCNF.formula N (rows p++extra))) :=
  (assertedWitnesses p extra).trans (FiniteCNF.formulaWitnesses N (rows p++extra))

theorem asserted_count_eq {n N : Nat} (p : Program n N) (extra : Formula (Fin N)) :
    EncodingBounds.modelCount (FiniteCNF.formula N (rows p++extra)).n
      (PalomarBridge.formula (FiniteCNF.formula N (rows p++extra))) =
    ((CanonicalColumns.columns n).values.filter (fun w => evaluate .cnf extra (eval p w))).length := by
  have equal := OrdinaryCNF.count_of_equiv _ (ordinaryAssertedWitnesses p extra)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (fun w => evaluate .cnf extra (eval p w)))
  simpa only [FiniteModels.filterEnumeration_length] using equal

theorem count_eq {n N : Nat} (p : Program n N) :
    EncodingBounds.modelCount (FiniteCNF.formula N (rows p)).n
      (PalomarBridge.formula (FiniteCNF.formula N (rows p))) = 2^n := by
  have equal := OrdinaryCNF.count_of_equiv _ (ordinaryWitnesses p) (CanonicalColumns.columns n)
  simpa only [CanonicalColumns.columns_length] using equal

def clauseCost {n N : Nat} : Program n N → Nat
  | .nil _ => 0
  | .snoc prior block => clauseCost prior+block.rows.length

def helperCost {n N : Nat} : Program n N → Nat
  | .nil _ => 0
  | @Program.snoc _ _ h prior _ => helperCost prior+h

theorem dimensions {n N : Nat} (p : Program n N) : N=n+helperCost p := by
  induction p with
  | nil => simp [helperCost]
  | snoc prior block ih => simp only [helperCost];omega

theorem concat_helpers {n m N : Nat} (p : Program n m) (q : Program m N) :
    helperCost (concat p q)=helperCost p+helperCost q := by
  induction q with
  | nil => rfl
  | snoc prior block ih => simp [concat,helperCost,ih,Nat.add_assoc]

def occurrenceCost {n N : Nat} : Program n N → Nat
  | .nil _ => 0
  | .snoc prior block => occurrenceCost prior+(block.rows.map List.length).sum

theorem concat_cost {n m N : Nat} (p : Program n m) (q : Program m N) :
    clauseCost (concat p q)=clauseCost p+clauseCost q ∧
    occurrenceCost (concat p q)=occurrenceCost p+occurrenceCost q := by
  induction q with
  | nil => exact ⟨rfl,rfl⟩
  | snoc prior block ih => simp [concat,clauseCost,occurrenceCost,ih.1,ih.2,Nat.add_assoc]

theorem parameters {n N : Nat} (p : Program n N) :
    (rows p).length=clauseCost p ∧ ((rows p).map List.length).sum=occurrenceCost p := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | snoc prior block ih =>
    have costs := FunctionalBlocks.parameters block (rows prior)
    simpa only [rows,clauseCost,occurrenceCost,ih.1,ih.2] using costs

theorem framed_parameters {n N : Nat} (p : Program n N) (old : Formula (Fin n)) :
    (framedRows p old).length=old.length+clauseCost p ∧
    ((framedRows p old).map List.length).sum=(old.map List.length).sum+occurrenceCost p := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | snoc prior block ih =>
    have costs := FunctionalBlocks.parameters block (framedRows prior old)
    simpa only [framedRows,clauseCost,occurrenceCost,ih.1,ih.2,Nat.add_assoc] using costs

theorem source_le_target {n N : Nat} (p : Program n N) : n ≤ N := by
  induction p with
  | nil => exact Nat.le_refl n
  | snoc prior block ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

def sourceIndex {n N : Nat} (p : Program n N) (i : Fin n) : Fin N :=
  ⟨i.val,Nat.lt_of_lt_of_le i.isLt (source_le_target p)⟩

theorem source_preserved {n N : Nat} (p : Program n N) (w : Fin n → Bool) (i : Fin n) :
    eval p w (sourceIndex p i) = w i := by
  induction p with
  | nil => rfl
  | snoc prior block ih =>
    change extend block (eval prior w) (Fin.castAdd _ (sourceIndex prior i)) = w i
    exact (congrFun (read_extend block (eval prior w)) (sourceIndex prior i)).trans ih

def liftLiteral {n N : Nat} (p : Program n N) (l : Signed (Fin n)) : Signed (Fin N) :=
  ⟨sourceIndex p l.var,l.positive⟩

@[simp] theorem liftLiteral_eval {n N : Nat} (p : Program n N) (l : Signed (Fin n)) (w : Fin n → Bool) :
    (liftLiteral p l).eval (eval p w)=l.eval w := by
  cases l with
  | mk i sign => simp [liftLiteral,Signed.eval,source_preserved]

def Bounded {n N : Nat} : Program n N → Nat → Prop
  | .nil _,_ => True
  | .snoc prior block,k => Bounded prior k ∧ ∀ row ∈ block.rows, row.length ≤ k

theorem concat_bounded {n m N : Nat} (p : Program n m) (q : Program m N) (k : Nat)
    (first : Bounded p k) (second : Bounded q k) : Bounded (concat p q) k := by
  induction q with
  | nil => exact first
  | snoc prior block ih => exact ⟨ih second.1,second.2⟩

theorem width {n N : Nat} (p : Program n N) (k : Nat) (bounded : Bounded p k) :
    ∀ row ∈ rows p, row.length ≤ k := by
  induction p with
  | nil => intro row member;simp [rows] at member
  | snoc prior block ih =>
    exact FunctionalBlocks.width block (rows prior) k (ih bounded.1) bounded.2

theorem framed_width {n N : Nat} (p : Program n N) (old : Formula (Fin n)) (k : Nat)
    (oldWidth : ∀ row ∈ old, row.length ≤ k) (bounded : Bounded p k) :
    ∀ row ∈ framedRows p old, row.length ≤ k := by
  induction p with
  | nil => exact oldWidth
  | snoc prior block ih =>
    exact FunctionalBlocks.width block (framedRows prior old) k (ih bounded.1) bounded.2

theorem asserted_parameters {n N : Nat} (p : Program n N) (extra : Formula (Fin N)) :
    (rows p++extra).length=clauseCost p+extra.length ∧
    ((rows p++extra).map List.length).sum=occurrenceCost p+(extra.map List.length).sum := by
  simp [List.map_append,List.sum_append,(parameters p).1,(parameters p).2]

end Program

def signedInput {n h : Nat} (l : Signed (Fin n)) : Signed (Fin (n+h)) :=
  ⟨Fin.castAdd h l.var,l.positive⟩

def helper (n h : Nat) (i : Fin h) : Signed (Fin (n+h)) := ⟨Fin.natAdd n i,true⟩

@[simp] theorem signedInput_eval {n h : Nat} (l : Signed (Fin n))
    (x : Fin n → Bool) (y : Fin h → Bool) :
    (signedInput l).eval ((PrivateLayout.join n h Bool).encode (x,y)) = l.eval x := by
  cases l with
  | mk v sign => cases sign <;> simp [signedInput,Signed.eval,PrivateLayout.join]

@[simp] theorem helper_eval {n h : Nat} (i : Fin h) (x : Fin n → Bool) (y : Fin h → Bool) :
    (helper n h i).eval ((PrivateLayout.join n h Bool).encode (x,y)) = y i := by
  simp [helper,Signed.eval,PrivateLayout.join]

@[simp] theorem signedInput_extend {n h : Nat} (b : Block n h) (l : Signed (Fin n)) (w : Fin n → Bool) :
    (signedInput l).eval (extend b w)=l.eval w := signedInput_eval l w (b.values w)

@[simp] theorem helper_extend {n h : Nat} (b : Block n h) (i : Fin h) (w : Fin n → Bool) :
    (helper n h i).eval (extend b w)=b.values w i := helper_eval i w (b.values w)

end NPFormal.FunctionalBlocks
