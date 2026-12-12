import PositiveNaeDense

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PositiveNaeWitnesses
open TripleBridge PositiveNaeAnchor PositiveNaeRows PositiveNaeDense
open ExactOnePositiveWires (Slots)

def signedKind (normalized : Bool) : Kind := if normalized then .normalizedNae else .nae
def positiveKind (normalized : Bool) : Kind := if normalized then .normalizedPositiveNae else .positiveNae

theorem signed_inexact (b : Bool) : (signedKind b).exact = false := by cases b <;> rfl
theorem positive_inexact (b : Bool) : (positiveKind b).exact = false := by cases b <;> rfl
theorem positive_kind (b : Bool) : (positiveKind b).positive = true := by cases b <;> rfl
theorem signed_mode (b : Bool) : (signedKind b).normalized = b := by cases b <;> rfl
theorem positive_mode (b : Bool) : (positiveKind b).normalized = b := by cases b <;> rfl

abbrev tapeAccepts {n : Nat} (w : Fin n → Bool) (ts : List (Triple n)) : Bool :=
  ts.all (TripleBridge.holds false w)

def Covered {n r : Nat} (slots : Slots n r) (rows : List (Triple n)) : Prop :=
  ∀ t ∈ rows, ∀ l ∈ t.literals, l.positive = false → ∃ j, slots.find l.index = some j

private theorem pair_eval {n r : Nat} (a b : Fin (n+r+4)) (w : Fin (n+r+4) → Bool)
    (phase : w (reference 1) = !(w (reference 0))) :
    (rel (n:=n) (r:=r) a b).all (eval w) = (w a != w b) := by
  simp only [rel,List.all_cons,List.all_nil,Bool.and_true,eval,phase,two_rows]

private theorem sorted_eval {n r : Nat} (a b : Fin (n+r+4)) (w : Fin (n+r+4) → Bool)
    (phase : w (reference 1) = !(w (reference 0))) :
    (sortedRel (n:=n) (r:=r) a b).all (eval w) = (w a != w b) := by
  unfold sortedRel
  split
  · exact pair_eval _ _ w phase
  · rw [pair_eval _ _ w phase]
    cases ha : w a <;> cases hb : w b <;> rfl

private theorem frame_eval {n r : Nat} (hn : 0 < n) (w : Fin (n+r+4) → Bool) :
    (frame hn).all (eval w) = true ↔ Fixed (w ∘ phaseIndex hn) := by
  unfold frame
  rw [List.all_map]
  exact phase_semantics (w ∘ phaseIndex hn)

private theorem bank_eval {n r : Nat} (slots : Slots n r) (w : Fin (n+r+4) → Bool)
    (phase : w (reference 1) = !(w (reference 0))) :
    (bank slots).all (eval w) = true ↔ ∀ j, w (complement j) = !(w (original (slots.owner j))) := by
  simp only [bank,List.all_flatMap,List.all_eq_true,pair_eval _ _ w phase,List.mem_finRange]
  have localRule (a b : Bool) : (a != b) = true ↔ b = !a := by cases a <;> cases b <;> decide
  simp [localRule]

private theorem row_eval {n r : Nat} (slots : Slots n r) (hn : 0 < n) (w : Fin (n+r+4) → Bool)
    (contract : Contract slots hn w) (t : Triple n) (kept : taut t = false)
    (viable : (shape t).isUnit = false)
    (covered : ∀ l ∈ t.literals, l.positive = false → ∃ j, slots.find l.index = some j) :
    (boundedRows slots (shape t)).all (eval w) = TripleBridge.holds false (decode w) t := by
  rw [← shape_semantics t (decode w) kept]
  have corr (l : Literal n) (inShape : l ∈ (shape t).literals) :=
    dense_semantics slots hn w contract l (covered l (shape_mem _ _ inShape))
  have refs : w (reference 1) = !(w (reference 0)) := contract.1.2.1.trans (congrArg Bool.not contract.1.1.symm)
  cases h : shape t with
  | unit => simp [h,Shape.isUnit] at viable
  | binary a b =>
    rw [h] at corr
    change (sortedRel (n:=n) (r:=r) (dense slots a) (dense slots b)).all (eval w) = _
    rw [sorted_eval _ _ w refs,corr a (by simp [Shape.literals]),corr b (by simp [Shape.literals])]
    rfl
  | wide row =>
    rw [h] at corr
    have a := corr row.first (by simp [Shape.literals,Triple.literals])
    have b := corr row.second (by simp [Shape.literals,Triple.literals])
    have c := corr row.third (by simp [Shape.literals,Triple.literals])
    simp [boundedRows,eval,Shape.meaning,TripleBridge.holds,a,b,c]

theorem tape_semantics {n r : Nat} (slots : Slots n r) (hn : 0 < n) (rows : List (Triple n))
    (nontaut : ∀ t ∈ rows, taut t = false) (units : ∀ t ∈ rows, (shape t).isUnit = false)
    (covered : Covered slots rows) (w : Fin (n+r+4) → Bool) :
    tapeAccepts w (outputTape slots hn rows) = true ↔
      Contract slots hn w ∧ tapeAccepts (decode w) rows = true := by
  have parts : tapeAccepts w (outputTape slots hn rows) = true ↔
      (frame (r:=r) hn).all (eval w) = true ∧ (bank slots).all (eval w) = true ∧
      (rows.flatMap (fun t => boundedRows slots (shape t))).all (eval w) = true := by
    simp [outputTape,List.all_map,Function.comp_def,PositiveNaeAnchor.positive,eval,TripleBridge.holds,
      Literal.eval,List.all_append,Bool.and_eq_true,and_assoc]
  rw [parts,frame_eval]
  have ref (f : Fixed (w ∘ phaseIndex hn)) : w (reference 1) = !(w (reference 0)) :=
    f.2.1.trans (congrArg Bool.not f.1.symm)
  have body (h : Contract slots hn w) :
      (rows.flatMap (fun t => boundedRows slots (shape t))).all (eval w) = true ↔
        tapeAccepts (decode w) rows = true := by
    simp only [List.all_flatMap,List.all_eq_true]
    constructor
    · intro sat t mem
      exact (row_eval slots hn w h t (nontaut t mem) (units t mem) (covered t mem)).symm.trans
        (List.all_eq_true.mpr (sat t mem))
    · intro sat t mem
      exact List.all_eq_true.mp
        ((row_eval slots hn w h t (nontaut t mem) (units t mem) (covered t mem)).trans (sat t mem))
  constructor
  · rintro ⟨f,bankSat,bodySat⟩
    have all : Contract slots hn w := ⟨f,(bank_eval slots w (ref f)).mp bankSat⟩
    exact ⟨all,(body all).mp bodySat⟩
  · rintro ⟨all,sat⟩
    exact ⟨all.1,(bank_eval slots w (ref all.1)).mpr all.2,(body all).mpr sat⟩

abbrev negatives (p : Input) := ExactOnePositiveIndex.negativeLabels (clean p)
abbrev slots (p : Input) := ExactOnePositiveIndex.slots (clean p)

theorem dense_covered (p : Input) : Covered (slots p) (clean p).tape := by
  intro t mem l seen sign
  let raw : Literal p.n → GadgetSubstitution.Signed (Fin p.n) := fun v => ⟨v.index,v.positive⟩
  have m : t.literals.map raw ∈ ExactOnePositiveIndex.inputRows (clean p) :=
    List.mem_map.mpr ⟨t,mem,rfl⟩
  have v : raw l ∈ t.literals.map raw := List.mem_map.mpr ⟨l,seen,rfl⟩
  exact ExactOnePositiveIndex.covered (clean p) _ m _ v sign

def useFrame (p : Input) : Bool := decide (0 < (negatives p).length + binaries p)

theorem frame_nonempty (p : Input) (h : useFrame p = true) : 0 < p.n := by
  by_cases positive : 0 < p.n
  · exact positive
  · have no : ∀ t : Triple p.n, False := fun t => positive (Nat.zero_lt_of_lt t.first.index.isLt)
    have empty : (clean p).tape = [] := by
      cases ht : (clean p).tape with
      | nil => rfl
      | cons t ts => exact (no t).elim
    have labels : negatives p = [] := by
      have hn : p.n = 0 := by omega
      have noIndices : List.finRange p.n = [] := List.length_eq_zero_iff.mp (by simpa using hn)
      simp only [ExactOnePositiveIndex.negativeLabels,noIndices,List.filter_nil]
    have noBinaries : binaries p = 0 := by
      unfold binaries
      rw [empty]
      rfl
    simp [useFrame,labels,noBinaries] at h

abbrev live (p : Input) (hp : 0 < p.n) : Input :=
  ⟨p.n+(negatives p).length+4,outputTape (slots p) hp (clean p).tape⟩

private theorem pin_eq {n r : Nat} (hp : 0 < n) (b : Bool) (w : Fin (n+r+4) → Bool) :
    satisfied (n+r+4) w (pin (n+r+4) b) = satisfied n (decode w) (pin n b) := by
  have out : 0 < n+r+4 := by omega
  cases b <;> simp [pin,satisfied,hp,out,Literal.eval,decode,original]

theorem live_accepts (p : Input) (valid : bad p = false) (hp : 0 < p.n)
    (normalized : Bool) (w : Fin (live p hp).n → Bool) :
    accepts (positiveKind normalized) (live p hp) w = true ↔
      Contract (slots p) hp w ∧ accepts (signedKind normalized) p (decode w) = true := by
  rw [← clean_accepts _ (signed_inexact normalized) p (decode w)]
  simp only [accepts,positive_inexact,signed_inexact,positive_mode,signed_mode,pin_eq hp,Bool.and_eq_true]
  rw [tape_semantics (slots p) hp (clean p).tape (clean_nontaut p)
      (fun t m => no_unit p t m valid) (dense_covered p) w]
  exact and_assoc

def live_equiv (p : Input) (valid : bad p = false) (hp : 0 < p.n) (b : Bool) :
    WitnessEquiv {w : Fin p.n → Bool // accepts (signedKind b) p w = true}
      {w : Fin (live p hp).n → Bool // accepts (positiveKind b) (live p hp) w = true} where
  encode w := ⟨lift (slots p) hp w.val,(live_accepts p valid hp b _).mpr
    ⟨lift_contract _ _ _,by
      rw [show decode (lift (slots p) hp w.val) = w.val from funext (lift_original _ _ _)]
      exact w.property⟩⟩
  decode w := ⟨PositiveNaeDense.decode w.val,((live_accepts p valid hp b _).mp w.property).2⟩
  decode_encode w := Subtype.ext (funext fun i => lift_original _ _ _ i)
  encode_decode w := Subtype.ext (lift_decode _ _ _ ((live_accepts p valid hp b _).mp w.property).1)

abbrev contradictionInput : Input := ⟨5,full.map positive⟩

theorem contradiction_false (b : Bool) (w : Fin contradictionInput.n → Bool) :
    accepts (positiveKind b) contradictionInput w = false := by
  unfold accepts
  rw [positive_inexact]
  change ((full.map positive).all (TripleBridge.holds false w) && _) = false
  rw [List.all_map]
  change (full.all (eval w) && _) = false
  rw [clique_unsat]
  rfl

theorem copy_positive (p : Input) (valid : bad p = false) (use : useFrame p = false) (b : Bool) :
    (positiveKind b).wellFormed (clean p) = true := by
  have total : (negatives p).length + binaries p = 0 := by
    exact Nat.eq_zero_of_not_pos (of_decide_eq_false use)
  have noNeg : (negatives p).length = 0 := by omega
  have noBinary : binaries p = 0 := by omega
  unfold Kind.wellFormed
  simp only [positive_kind,positive_inexact,Bool.not_true,Bool.false_or]
  apply List.all_eq_true.mpr
  intro t mem
  have signs : t.literals.all Literal.positive = true := List.all_eq_true.mpr (fun l h => by
    cases sign : l.positive with
    | true => rfl
    | false =>
      obtain ⟨j,_⟩ := dense_covered p t mem l h sign
      exact False.elim (Nat.not_lt_zero j.val (noNeg ▸ j.isLt)))
  have distinct : Simple (t.first.index,t.second.index,t.third.index) := by
    have units := no_unit p t mem valid
    have binary := no_binary p t mem noBinary
    have ab : t.first.index ≠ t.second.index := by
      intro eq
      by_cases other : t.first.index = t.third.index
      · rw [shape,ite_eq_left eq,ite_eq_left other] at units
        exact Bool.noConfusion units
      · rw [shape,ite_eq_left eq,ite_eq_right other] at binary
        exact Bool.noConfusion binary
    have rest : ¬ (t.first.index = t.third.index ∨ t.second.index = t.third.index) := by
      intro eq
      simp [shape,ab,eq,Shape.isBinary] at binary
    exact ⟨ab,fun eq => rest (Or.inl eq),fun eq => rest (Or.inr eq)⟩
  simp only [signs,Bool.true_and]
  exact decide_eq_true distinct

theorem copy_accepts (p : Input) (b : Bool) (w : Fin p.n → Bool) :
    accepts (positiveKind b) (clean p) w = accepts (signedKind b) p w := by
  rw [← clean_accepts _ (signed_inexact _) p w]
  simp only [accepts,positive_inexact,signed_inexact,positive_mode,signed_mode]

def target (b : Bool) (p : Input) : (sourceProblem (positiveKind b)).Instance :=
  if h : bad p = false then
    if active : useFrame p = true then
      ⟨live p (frame_nonempty p active),
        output_positive _ _ _ _ (positive_kind b) (positive_inexact b)⟩
    else ⟨clean p,copy_positive p h (Bool.eq_false_iff.mpr active) b⟩
  else ⟨contradictionInput,
    positive_input_of_edges _ full_simple _ (positive_kind b) (positive_inexact b)⟩

def exact (b : Bool) : ParsimoniousReduction (sourceProblem (signedKind b)) (sourceProblem (positiveKind b)) where
  map s := target b s.val
  witnesses s := by
    change WitnessEquiv {w : Fin s.val.n → Bool // accepts (signedKind b) s.val w = true}
      {w : Fin (target b s.val).val.n → Bool // accepts (positiveKind b) (target b s.val).val w = true}
    cases status : bad s.val
    · cases active : useFrame s.val
      · rw [show (target b s.val).val = clean s.val by simp [target,status,active]]
        exact (WitnessEquiv.refl _).restrict _ _ (fun w => by
          change accepts (signedKind b) s.val w = true ↔ accepts (positiveKind b) (clean s.val) w = true
          rw [copy_accepts])
      · rw [show (target b s.val).val = live s.val (frame_nonempty s.val active) by simp [target,status,active]]
        exact live_equiv s.val status (frame_nonempty s.val active) b
    · rw [show (target b s.val).val = contradictionInput by simp [target,status]]
      have noSource (w : {w : Fin s.val.n → Bool // accepts (signedKind b) s.val w = true}) : False := by
        have h := w.property
        rw [bad_accepts _ (signed_inexact b) _ status w.val] at h
        contradiction
      have noTarget (w : {w : Fin 5 → Bool // accepts (positiveKind b) contradictionInput w = true}) : False := by
        have h := w.property
        rw [contradiction_false b w.val] at h
        contradiction
      exact ⟨fun w => (noSource w).elim,fun w => (noTarget w).elim,
        fun w => (noSource w).elim,fun w => (noTarget w).elim⟩

private theorem bounded_length {n r : Nat} (slots : Slots n r) (s : Shape n) (valid : s.isUnit = false) :
    (boundedRows slots s).length = 1 + (if s.isBinary then 1 else 0) := by
  cases s <;> simp [Shape.isUnit,Shape.isBinary,boundedRows,sortedRel] at valid ⊢
  split <;> rfl

private theorem body_length {n r : Nat} (slots : Slots n r) (rows : List (Triple n))
    (valid : ∀ t ∈ rows, (shape t).isUnit = false) :
    (rows.flatMap (fun t => boundedRows slots (shape t))).length =
    rows.length + (rows.filter (fun t => (shape t).isBinary)).length := by
  induction rows with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun q mem => valid q (List.mem_cons_of_mem _ mem))
    simp only [List.flatMap_cons,List.length_append,tail,List.length_cons,
      bounded_length slots (shape t) (valid t (by simp)),List.filter_cons]
    split <;> simp_all <;> omega

theorem live_size (p : Input) (valid : bad p = false) (hp : 0 < p.n) :
    ((live p hp).n,(live p hp).tape.length) =
      (p.n+(negatives p).length+4, 9+2*(negatives p).length+(clean p).tape.length+binaries p) := by
  have binding {n r : Nat} (slots : Slots n r) (js : List (Fin r)) :
      (js.flatMap (fun j => rel (n:=n) (r:=r) (original (slots.owner j)) (complement j))).length =
      2*js.length := by
    induction js with
    | nil => rfl
    | cons h t ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 2 + 2*t.length = 2*(t.length+1)
      omega
  have bankSize : (bank (slots p)).length = 2*(negatives p).length := by
    unfold bank
    rw [binding,List.length_finRange]
  have rowsSize := body_length (slots p) (clean p).tape (fun t mem => no_unit p t mem valid)
  change (p.n+(negatives p).length+4,(outputTape _ hp (clean p).tape).length) = _
  simp only [outputTape,List.length_map,List.length_append,bankSize,rowsSize]
  have mf : (frame (r:=(negatives p).length) hp).length = 9 := rfl
  rw [mf]
  exact congrArg (Prod.mk (p.n+(negatives p).length+4))
    (Nat.add_assoc (9+2*(negatives p).length) (clean p).tape.length (binaries p)).symm

theorem target_size (p : Input) (b : Bool) :
    ((target b p).val.n,(target b p).val.tape.length) =
    if bad p then (5,10) else if useFrame p then
      (p.n+(negatives p).length+4,9+2*(negatives p).length+(clean p).tape.length+binaries p)
    else (p.n,(clean p).tape.length) := by
  cases h : bad p
  · cases active : useFrame p
    · rw [show (target b p).val = clean p by simp [target,h,active]]
      simp [h,active]
    · rw [show (target b p).val = live p (frame_nonempty p active) by simp [target,h,active]]
      simpa [h,active] using live_size p h (frame_nonempty p active)
  · rw [show (target b p).val = contradictionInput by simp [target,h]]
    rfl

end NPFormal.PositiveNaeWitnesses
