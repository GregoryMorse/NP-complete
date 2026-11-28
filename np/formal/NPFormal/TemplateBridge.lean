import NPFormal.CanonicalColumns
import NPFormal.CoverChecker
set_option linter.unusedSimpArgs false

namespace NPFormal.TemplateBridge
open GadgetSubstitution

def literals (n : Nat) : List (Signed (Fin n)) :=
  (List.finRange n).flatMap (fun v => [⟨v,false⟩,⟨v,true⟩])

theorem literal_mem {n : Nat} (l : Signed (Fin n)) : l ∈ literals n := by
  refine List.mem_flatMap.mpr ⟨l.var,List.mem_finRange _,?_⟩
  cases l with
  | mk v sign => cases sign <;> simp

def world (n code : Nat) : Fin n → Bool := fun i => code.testBit i.val
def rowValue {n : Nat} (kind : Kind) (row : List (Signed (Fin n))) (u : Nat) : Bool :=
  rowTruth kind (row.map (fun l => l.eval (world n u)))

def reflectionSlice {n : Nat} (kind : Kind) (selected bad : List Nat) (kill : CoverChecker.Kills)
    (poolSize : Nat) (represent : Signed (Fin n) → Signed (Fin n) → Signed (Fin n) → Nat) (a : Signed (Fin n)) : Bool :=
  (literals n).all (fun b => (literals n).all (fun c =>
    if selected.all (fun u => rowValue kind [a,b,c] u) then
      decide (represent a b c < poolSize) &&
        bad.all (fun u => rowValue kind [a,b,c] u || kill (represent a b c) u)
    else true))

def reflection {n : Nat} (kind : Kind) (selected bad : List Nat) (kill : CoverChecker.Kills)
    (poolSize : Nat) (represent : Signed (Fin n) → Signed (Fin n) → Signed (Fin n) → Nat) : Bool :=
  (literals n).all (reflectionSlice kind selected bad kill poolSize represent)

theorem triple_of_length {A : Type} (row : List A) (h : row.length = 3) :
    ∃ a b c, row = [a,b,c] := by
  cases row with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => simp at h
    | cons b xs =>
      cases xs with
      | nil => simp at h
      | cons c xs =>
        cases xs with
        | nil => exact ⟨a,b,c,rfl⟩
        | cons d xs => simp at h

/-- Every possible signed triple is checked, rather than trusting a supplied
list of allegedly complete candidates or a solver's catalogue. -/
theorem reflection_sound {n : Nat} (kind : Kind) (selected bad : List Nat)
    (kill : CoverChecker.Kills) (poolSize : Nat)
    (represent : Signed (Fin n) → Signed (Fin n) → Signed (Fin n) → Nat)
    (checked : reflection kind selected bad kill poolSize represent = true)
    (row : List (Signed (Fin n))) (arity : row.length = 3)
    (valid : ∀ u ∈ selected, rowValue kind row u = true) :
    ∃ c ∈ List.range poolSize, ∀ u ∈ bad, rowValue kind row u = false → kill c u = true := by
  obtain ⟨a,b,c,rfl⟩ := triple_of_length row arity
  have ha := List.all_eq_true.mp checked a (literal_mem a)
  have hb := List.all_eq_true.mp ha b (literal_mem b)
  have hc := List.all_eq_true.mp hb c (literal_mem c)
  have hv : selected.all (fun u => rowValue kind [a,b,c] u) = true := List.all_eq_true.mpr valid
  have hm : represent a b c < poolSize ∧
      ∀ u ∈ bad, rowValue kind [a,b,c] u || kill (represent a b c) u = true := by
    simpa [hv,List.all_eq_true] using hc
  refine ⟨represent a b c,List.mem_range.mpr hm.1,?_⟩
  intro u hu hf
  simpa [hf] using hm.2 u hu

theorem false_row {n : Nat} (kind : Kind) (rows : Formula (Fin n)) (u : Nat)
    (h : evaluate kind rows (world n u) = false) :
    ∃ row ∈ rows, rowValue kind row u = false := by
  induction rows with
  | nil => simp [evaluate] at h
  | cons row rows ih =>
    cases hv : rowValue kind row u
    · exact ⟨row,by simp,hv⟩
    · have ht : evaluate kind rows (world n u) = false := by
        change (rowValue kind row u && evaluate kind rows (world n u)) = false at h
        simpa only [hv,Bool.true_and] using h
      obtain ⟨r,hr,he⟩ := ih ht
      exact ⟨r,by simp [hr],he⟩

/-- Checked truth-table domination plus a checked cover refutation gives a
lower bound for actual signed formulas, not merely for untrusted mask data. -/
theorem lower_bound {n : Nat} (kind : Kind) (selected bad : List Nat)
    (kill : CoverChecker.Kills) (poolSize minimum : Nat)
    (represent : Signed (Fin n) → Signed (Fin n) → Signed (Fin n) → Nat)
    (reflected : reflection kind selected bad kill poolSize represent = true)
    (trace : CoverChecker.Trace)
    (checked : CoverChecker.check kill (fun _ => 0) (List.range poolSize) (minimum-1) 0 bad trace = true)
    (rows : Formula (Fin n)) (arity : ∀ row ∈ rows, row.length = 3)
    (valid : ∀ u ∈ selected, evaluate kind rows (world n u) = true)
    (invalid : ∀ u ∈ bad, evaluate kind rows (world n u) = false) : minimum ≤ rows.length := by
  classical
  have witnesses : ∀ r : {row // row ∈ rows}, ∃ c ∈ List.range poolSize,
      ∀ u ∈ bad, rowValue kind r.val u = false → kill c u = true := by
    intro r
    apply reflection_sound kind selected bad kill poolSize represent reflected r.val (arity _ r.property)
    intro u hu
    exact List.all_eq_true.mp (valid u hu) r.val r.property
  let image (r : {row // row ∈ rows}) := Classical.choose (witnesses r)
  let chosen := rows.attach.map image
  have members : ∀ c ∈ chosen, c ∈ List.range poolSize := by
    intro c hc
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
    exact (Classical.choose_spec (witnesses r)).1
  have covers : ∀ u ∈ bad, ∃ c ∈ chosen, kill c u = true := by
    intro u hu
    obtain ⟨row,hr,hfalse⟩ := false_row kind rows u (invalid u hu)
    let r : {row // row ∈ rows} := ⟨row,hr⟩
    refine ⟨image r,List.mem_map.mpr ⟨r,by simp,rfl⟩,?_⟩
    exact (Classical.choose_spec (witnesses r)).2 u hu hfalse
  have h := CoverChecker.cardinal_lower_bound kill (List.range poolSize) bad minimum trace checked chosen members covers
  simpa [chosen] using h

/-- End-to-end transfer of a reflected cover certificate to every original
helper count. Anchors are explicit domain restrictions, and all three-literal
shapes and chosen canonical witnesses are preserved through substitution. -/
theorem all_helper_lower_bound {n b N : Nat} (kind : Kind)
    (boundary : Fin (n+1) → Fin b → Bool) (relation domain : (Fin b → Bool) → Prop)
    (positive : ∀ r, domain (boundary r) ∧ relation (boundary r))
    (completeRows : ∀ x, domain x → relation x → ∃ r, boundary r = x)
    (encodeVar : CanonicalColumns.TargetVars boundary → Fin N)
    (selectedCode : Fin (n+1) → Nat) (bad : List Nat)
    (matrix : ∀ r v, world N (selectedCode r) (encodeVar v) = CanonicalColumns.canonical boundary r v)
    (badSound : ∀ u ∈ bad,
      domain (fun i => world N u (encodeVar (.inl i))) ∧
      ¬ relation (fun i => world N u (encodeVar (.inl i))))
    (kill : CoverChecker.Kills) (poolSize minimum : Nat)
    (represent : Signed (Fin N) → Signed (Fin N) → Signed (Fin N) → Nat)
    (reflected : reflection kind (List.ofFn selectedCode) bad kill poolSize represent = true)
    (trace : CoverChecker.Trace)
    (checked : CoverChecker.check kill (fun _ => 0) (List.range poolSize) (minimum-1) 0 bad trace = true) :
    ∀ (H : Type) (rows : Formula (Sum (Fin b) H)),
      (∀ row ∈ rows, row.length = 3) → CanonicalColumns.RealizesOn kind rows relation domain →
      minimum ≤ rows.length := by
  have core := CanonicalColumns.all_helper_lower_bound_on kind boundary relation domain positive completeRows
    (fun lengths => ∀ k ∈ lengths, k = 3) minimum
  intro H rows shape hr
  apply core ?_ H rows ?_ hr
  · intro target hshape hchosen hreal
    let rename v : Signed (Fin N) := ⟨encodeVar v,true⟩
    let physical := substitute rename target
    have physicalShape : ∀ row ∈ physical, row.length = 3 := by
      intro row hm
      obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hm
      simpa using hshape old.length (List.mem_map.mpr ⟨old,ho,rfl⟩)
    have selectedValid : ∀ u ∈ List.ofFn selectedCode, evaluate kind physical (world N u) = true := by
      intro u hu
      obtain ⟨r,hr⟩ := List.mem_ofFn.mp hu
      rw [← hr,evaluate_substitute]
      have he : pullback rename (world N (selectedCode r)) = CanonicalColumns.canonical boundary r :=
        funext (matrix r)
      rw [he]
      exact hchosen r
    have forbidden : ∀ u ∈ bad, evaluate kind physical (world N u) = false := by
      intro u hu
      obtain ⟨hd,hn⟩ := badSound u hu
      cases he : evaluate kind physical (world N u) with
      | false => rfl
      | true =>
        have valid : evaluate kind target (pullback rename (world N u)) = true := by
          simpa only [physical,evaluate_substitute] using he
        have contradicts := (hreal (fun i => world N u (encodeVar (.inl i))) hd).mpr
          ⟨pullback rename (world N u),rfl,valid⟩
        exact False.elim (hn contradicts)
    have hm := lower_bound kind (List.ofFn selectedCode) bad kill poolSize minimum represent reflected trace checked
      physical physicalShape selectedValid forbidden
    simpa [physical,substitute] using hm
  · intro k hk
    obtain ⟨row,hm,rfl⟩ := List.mem_map.mp hk
    exact shape row hm

end NPFormal.TemplateBridge
