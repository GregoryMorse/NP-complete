import PositiveNaeWitnesses

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PositiveNaePhasePairs
open TripleBridge PositiveNaeAnchor PositiveNaeRows PositiveNaeDense PositiveNaeWitnesses
open ExactOnePositiveWires (Slots)

abbrev Choices (n r : Nat) := Fin (n+r+4) → Option (Fin 4)

def originalRef {n r : Nat} (hn : 0 < n) : Choices n r :=
  fun i => if i = original ⟨0,hn⟩ then some 0 else none

def bodyRef {n r : Nat} (slots : Slots n r) (hn : 0 < n) : Choices n r := fun i =>
  (originalRef hn i).or ((slots.find ⟨0,hn⟩).bind (fun j => if i = complement j then some 1 else none))

def choosePair {n r : Nat} (choices : Choices n r) (a b : Fin (n+r+4)) : Option (Fin 4) :=
  (choices a).or (choices b)

def pair {n r : Nat} (choices : Choices n r) (a b : Fin (n+r+4)) : List (Edge (n+r+4)) :=
  match choosePair choices a b with
  | none => rel (n:=n) (r:=r) a b
  | some j => [(a,b,reference (n:=n) (r:=r) j)]

def goodChoice {n r : Nat} (choices : Choices n r) (w : Fin (n+r+4) → Bool) : Prop :=
  ∀ i j, choices i = some j → w i = w (reference j)

theorem original_good {n r : Nat} (hn : 0 < n) (w : Fin (n+r+4) → Bool)
    (phase : Fixed (w ∘ phaseIndex hn)) : goodChoice (originalRef hn) w := by
  intro i j h
  unfold originalRef at h
  split at h
  · rename_i eq
    rw [eq,← Option.some.inj h]
    exact phase.1.symm
  · contradiction

theorem body_good {n r : Nat} (slots : Slots n r) (hn : 0 < n) (w : Fin (n+r+4) → Bool)
    (contract : Contract slots hn w) : goodChoice (bodyRef slots hn) w := by
  intro i j h
  unfold bodyRef at h
  cases base : originalRef (r:=r) hn i with
  | some selected =>
    exact original_good hn w contract.1 i j (base.trans (by simpa [base] using h))
  | none =>
    cases found : slots.find ⟨0,hn⟩ with
    | none => simp [base,found] at h
    | some k =>
      simp only [base,Option.none_or,found] at h
      change (if i = complement k then some 1 else none) = some j at h
      split at h
      · rename_i equal
        rw [equal,← Option.some.inj h]
        exact (contract.2 k).trans (by rw [slots.agreement _ _ found]; exact contract.1.2.1.symm)
      · contradiction

private theorem pair_eval {n r : Nat} (choices : Choices n r) (w : Fin (n+r+4) → Bool)
    (a b : Fin (n+r+4)) (sound : goodChoice choices w)
    (opposite : w (reference 1) = !(w (reference 0))) :
    (pair choices a b).all (eval w) = (rel (n:=n) (r:=r) a b).all (eval w) := by
  have compare : (rel (n:=n) (r:=r) a b).all (eval w) = (w a != w b) := by
    simp [rel,eval,opposite,two_rows]
  unfold pair choosePair
  cases left : choices a with
  | some j =>
    simp [left,eval,compare,← sound _ _ left,tail_swap,repeat_left]
  | none =>
    cases right : choices b with
    | none => simp [left,right]
    | some j =>
      simp only [left,right,Option.none_or,List.all_cons,List.all_nil,Bool.and_true,eval,compare,← sound _ _ right]
      rw [swap,tail_swap,repeat_left]
      cases v : w a <;> cases u : w b <;> rfl

def compactBank {n r : Nat} (slots : Slots n r) (hn : 0 < n) : List (Edge (n+r+4)) :=
  (List.finRange r).flatMap (fun j => pair (originalRef hn) (original (slots.owner j)) (complement j))

def compactRow {n r : Nat} (slots : Slots n r) (hn : 0 < n) : Shape n → List (Edge (n+r+4))
  | .unit => []
  | .wide row => [(dense slots row.first,dense slots row.second,dense slots row.third)]
  | .binary a b =>
    let x := dense slots a
    let y := dense slots b
    if x.val ≤ y.val then pair (bodyRef slots hn) x y else pair (bodyRef slots hn) y x

def compactTape {n r : Nat} (slots : Slots n r) (hn : 0 < n) (rows : List (Triple n)) :
    List (Triple (n+r+4)) :=
  (frame (r:=r) hn ++ compactBank slots hn ++ rows.flatMap (fun t => compactRow slots hn (shape t))).map positive

theorem same_tape {n r : Nat} (slots : Slots n r) (hn : 0 < n) (rows : List (Triple n))
    (w : Fin (n+r+4) → Bool) : tapeAccepts w (compactTape slots hn rows) =
    tapeAccepts w (outputTape slots hn rows) := by
  simp only [compactTape,outputTape,List.all_map,List.all_append,Function.comp_def]
  have ev (e : Edge (n+r+4)) : TripleBridge.holds false w (positive e) = eval w e := rfl
  simp only [ev]
  cases phase : (frame (r:=r) hn).all (eval w)
  · rfl
  · have frameData : Fixed (w ∘ phaseIndex hn) := by
      unfold frame at phase
      rw [List.all_map] at phase
      exact (phase_semantics _).mp phase
    have opposite : w (reference 1) = !(w (reference 0)) :=
      frameData.2.1.trans (congrArg Bool.not frameData.1.symm)
    have bankEq : (compactBank slots hn).all (eval w) = (bank slots).all (eval w) := by
      simp only [compactBank,bank,List.all_flatMap,pair_eval _ w _ _ (original_good hn w frameData) opposite]
    rw [bankEq]
    cases bindings : (bank slots).all (eval w)
    · rfl
    · have contract : Contract slots hn w := ⟨frameData,fun j => by
        have row := List.all_eq_true.mp (by simpa only [bank,List.all_flatMap] using bindings) j (List.mem_finRange j)
        have pairTruth (a b : Bool) : (a != b) = true ↔ b = !a := by cases a <;> cases b <;> decide
        simpa [rel,eval,opposite,two_rows,pairTruth] using row⟩
      have rowEq (s : Shape n) :
          (compactRow slots hn s).all (eval w) = (boundedRows slots s).all (eval w) := by
        cases s with
        | unit => rfl
        | wide row => rfl
        | binary a b =>
          simp only [compactRow,boundedRows,sortedRel]
          split <;> exact pair_eval _ _ _ _ (body_good slots hn w contract) opposite
      simp only [List.all_flatMap,rowEq]

def saved {n r : Nat} (choices : Choices n r) (a b : Fin (n+r+4)) : Nat :=
  if (choosePair choices a b).isSome then 1 else 0

private theorem pair_size {n r : Nat} (choices : Choices n r) (a b : Fin (n+r+4)) :
    (pair choices a b).length + saved choices a b = (rel (n:=n) (r:=r) a b).length := by
  unfold pair saved
  cases h : choosePair choices a b <;> rfl

def savedBody {n r : Nat} (slots : Slots n r) (hn : 0 < n) : Shape n → Nat
  | .binary a b =>
    let x := dense slots a
    let y := dense slots b
    if x.val ≤ y.val then saved (bodyRef slots hn) x y else saved (bodyRef slots hn) y x
  | _ => 0

def savings {n r : Nat} (slots : Slots n r) (hn : 0 < n) (rows : List (Triple n)) : Nat :=
  ((List.finRange r).map (fun j => saved (originalRef hn) (original (slots.owner j)) (complement j))).sum +
    (rows.map (fun t => savedBody slots hn (shape t))).sum

private theorem sizes_add {α β : Type} (xs : List α) (short long : α → List β) (gap : α → Nat)
    (localProof : ∀ x, (short x).length + gap x = (long x).length) :
    (xs.flatMap short).length + (xs.map gap).sum = (xs.flatMap long).length := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    have eq := localProof h
    omega

theorem exact_savings {n r : Nat} (slots : Slots n r) (hn : 0 < n) (rows : List (Triple n)) :
    (compactTape slots hn rows).length + savings slots hn rows = (outputTape slots hn rows).length := by
  have bankEq := sizes_add (List.finRange r)
    (fun j => pair (originalRef hn) (original (slots.owner j)) (complement j))
    (fun j => rel (n:=n) (r:=r) (original (slots.owner j)) (complement j))
    (fun j => saved (originalRef hn) (original (slots.owner j)) (complement j))
    (fun j => pair_size _ _ _)
  have rowEq (s : Shape n) :
      (compactRow slots hn s).length + savedBody slots hn s = (boundedRows slots s).length := by
    cases s with
    | unit => rfl
    | wide row => rfl
    | binary a b =>
      simp only [compactRow,savedBody,boundedRows,sortedRel]
      split <;> exact pair_size _ _ _
  have bodyEq := sizes_add rows (fun t => compactRow slots hn (shape t))
    (fun t => boundedRows slots (shape t)) (fun t => savedBody slots hn (shape t)) (fun t => rowEq _)
  simp only [compactTape,outputTape,savings,compactBank,bank,List.length_map,List.length_append]
  omega

private theorem pair_inclusion {n r : Nat} (choices : Choices n r) (a b : Fin (n+r+4))
    (range : ∀ i j, choices i = some j → j = 0 ∨ j = 1) :
    pair choices a b ⊆ rel (n:=n) (r:=r) a b := by
  intro e mem
  unfold pair choosePair at mem
  cases left : choices a with
  | some i =>
    simp [left] at mem
    rcases range a i left with rfl | rfl <;> simp [rel,mem]
  | none =>
    cases right : choices b with
    | none => simpa [left,right] using mem
    | some j =>
      simp [left,right] at mem
      rcases range b j right with rfl | rfl <;> simp [rel,mem]

private theorem original_range {n r : Nat} (hn : 0 < n) (i : Fin (n+r+4)) (j : Fin 4)
    (chosen : originalRef hn i = some j) : j = 0 ∨ j = 1 := by
  unfold originalRef at chosen
  split at chosen
  · exact Or.inl (Option.some.inj chosen).symm
  · contradiction

private theorem body_range {n r : Nat} (σ : Slots n r) (hn : 0 < n) (i : Fin (n+r+4)) (j : Fin 4)
    (chosen : bodyRef σ hn i = some j) : j = 0 ∨ j = 1 := by
  unfold bodyRef at chosen
  cases al : originalRef (r:=r) hn i with
  | some z => exact original_range hn i j (al.trans (by simpa [al] using chosen))
  | none =>
    cases found : σ.find ⟨0,hn⟩ with
    | none => simp [al,found] at chosen
    | some k =>
      simp only [al,Option.none_or,found] at chosen
      change (if i = complement k then some 1 else none) = some j at chosen
      split at chosen
      · exact Or.inr (Option.some.inj chosen).symm
      · contradiction

theorem tape_inclusion {n r : Nat} (σ : Slots n r) (hn : 0 < n) (rows : List (Triple n)) :
    compactTape σ hn rows ⊆ outputTape σ hn rows := by
  intro t found
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp found
  apply List.mem_map.mpr
  refine ⟨e,?_,rfl⟩
  rcases List.mem_append.mp mem with headerAndBank | body
  · apply List.mem_append_left
    rcases List.mem_append.mp headerAndBank with header | binding
    · exact List.mem_append_left _ header
    · obtain ⟨j,h,localMem⟩ := List.mem_flatMap.mp binding
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨j,h,pair_inclusion _ _ _ (original_range hn) localMem⟩
  · obtain ⟨t,inRows,atRow⟩ := List.mem_flatMap.mp body
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨t,inRows,?_⟩
    cases sh : shape t with
    | unit => simp [sh,compactRow,boundedRows] at atRow
    | wide row => simpa [sh,compactRow,boundedRows] using atRow
    | binary a b =>
      rw [sh] at atRow
      simp only [compactRow,boundedRows,sortedRel] at atRow ⊢
      split at atRow
      · simp only [ite_eq_left ‹(dense σ a).val ≤ (dense σ b).val›]
        exact pair_inclusion _ _ _ (body_range σ hn) atRow
      · simp only [ite_eq_right ‹¬(dense σ a).val ≤ (dense σ b).val›]
        exact pair_inclusion _ _ _ (body_range σ hn) atRow

abbrev compactLive (p : Input) (hp : 0 < p.n) : Input :=
  ⟨p.n+(negatives p).length+4,compactTape (slots p) hp (clean p).tape⟩

theorem compact_wellformed (p : Input) (hp : 0 < p.n) (b : Bool) :
    (positiveKind b).wellFormed (compactLive p hp) = true := by
  have normal := output_positive (slots p) hp (clean p).tape _ (positive_kind b) (positive_inexact b)
  unfold Kind.wellFormed at normal ⊢
  simp only [positive_kind,positive_inexact,Bool.not_true,Bool.false_or] at normal ⊢
  exact List.all_eq_true.mpr (fun row mem =>
    List.all_eq_true.mp normal row (tape_inclusion _ _ _ mem))

theorem compact_accepts (p : Input) (hp : 0 < p.n) (b : Bool) (w : Fin (live p hp).n → Bool) :
    accepts (positiveKind b) (compactLive p hp) w = accepts (positiveKind b) (live p hp) w := by
  simp only [accepts,positive_inexact]
  change (tapeAccepts w (compactTape (slots p) hp (clean p).tape) && _) =
    (tapeAccepts w (outputTape (slots p) hp (clean p).tape) && _)
  rw [same_tape]

def compactTarget (p : Input) (b : Bool) : (sourceProblem (positiveKind b)).Instance :=
  if valid : bad p = false ∧ useFrame p = true then
    ⟨compactLive p (frame_nonempty p valid.2),compact_wellformed _ _ _⟩
  else target b p

def exactCompact (b : Bool) : ParsimoniousReduction
    (sourceProblem (signedKind b)) (sourceProblem (positiveKind b)) where
  map s := compactTarget s.val b
  witnesses s := by
    let p := s.val
    change WitnessEquiv {w : Fin p.n → Bool // accepts (signedKind b) p w = true}
      {w : Fin (compactTarget p b).val.n → Bool // accepts (positiveKind b) (compactTarget p b).val w = true}
    by_cases active : bad p = false ∧ useFrame p = true
    · rw [show (compactTarget p b).val = compactLive p (frame_nonempty p active.2) by simp [compactTarget,active]]
      exact (live_equiv p active.1 (frame_nonempty p active.2) b).trans
        ((WitnessEquiv.refl _).restrict _ _ (fun w => by
          change accepts (positiveKind b) (live p (frame_nonempty p active.2)) w = true ↔
            accepts (positiveKind b) (compactLive p (frame_nonempty p active.2)) w = true
          rw [compact_accepts]))
    · rw [show compactTarget p b = target b p by simp [compactTarget,active]]
      exact (exact b).witnesses s

theorem output_savings (p : Input) (b : Bool) :
    (compactTarget p b).val.n = (target b p).val.n ∧
      (compactTarget p b).val.tape.length +
      (if h : bad p = false ∧ useFrame p = true then
        savings (slots p) (frame_nonempty p h.2) (clean p).tape else 0) = (target b p).val.tape.length := by
  by_cases active : bad p = false ∧ useFrame p = true
  · rw [show (compactTarget p b).val = compactLive p (frame_nonempty p active.2) by simp [compactTarget,active]]
    rw [show (target b p).val = live p (frame_nonempty p active.2) by simp [target,active.1,active.2]]
    exact ⟨rfl,by simpa [active] using exact_savings (slots p) (frame_nonempty p active.2) (clean p).tape⟩
  · rw [show compactTarget p b = target b p by simp [compactTarget,active],dite_eq_right active]
    exact ⟨rfl,Nat.add_zero _⟩

end NPFormal.PositiveNaePhasePairs
