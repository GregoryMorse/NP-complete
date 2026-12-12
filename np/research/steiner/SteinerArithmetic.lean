import SteinerTopology
import WordEquality
import TourScriptPrefix
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SteinerArithmetic
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open WeightedSteiner (Instance Bits)
open SteinerWires
open FiniteRegions (card indicator mass)

def append {p : Instance} (s : Tape p) {m : Nat} (suffix : Script s.dim m) : Tape p :=
  ⟨m,concat s.script suffix,fun k => (TourScriptPrefix.appended s.script suffix).wire (s.wire k)⟩

theorem keep {p : Instance} (s : Tape p) {m : Nat} (suffix : Script s.dim m) (bits : Bits p) (q : Slot p) :
    (append s suffix).value bits q=s.value bits q :=
  (TourScriptPrefix.appended s.script suffix).eval _ _

theorem unitTerms {A : Type} {n : Nat} (xs : List A) (lit : A → Signed (Fin n)) (x : Fin n → Bool) :
    WeightedWords.total (xs.map (fun a => (lit a,1))) x=card xs (fun a => (lit a).eval x) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases h : (lit a).eval x <;> simp [h,card,WeightedWords.total,List.map_map,Function.comp_def] at ih ⊢ <;> omega

theorem append_total {n : Nat} (a b : List (WeightedWords.Term n)) (x : Fin n → Bool) :
    WeightedWords.total (a++b) x=WeightedWords.total a x+WeightedWords.total b x := by
  simp [WeightedWords.total,List.map_append,List.sum_append]

def censusTerms {p : Instance} (s : Tape p) : List (WeightedWords.Term s.dim) :=
  ((List.finRange p.edges.length).map fun i => (s.input i,1)) ++
  ((List.finRange p.n).map fun v => ((s.wire (.active v)).neg,1)) ++ [(s.wire .seen,1)]

def censusWidth (p : Instance) : Nat := BinaryWidths.width (p.edges.length+p.n+1)

theorem census_mass {p : Instance} (s : Tape p) :
    WeightedWords.mass (censusTerms s)=p.edges.length+p.n+1 := by
  simp [WeightedWords.mass,censusTerms,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    List.map_const',List.sum_replicate_nat,Nat.add_assoc]

theorem census_total {p : Instance} (s : Tape p) (bits : Bits p)
    (active : ∀ u,s.value bits (.active u)=WeightedSteiner.active p bits u)
    (nonempty : s.value bits .seen=WeightedSteiner.someActive p bits) :
    WeightedWords.total (censusTerms s) (s.world bits)=
      (p.n-WeightedSteiner.activeCount p bits)+(WeightedSteiner.selected p bits).length+
        indicator (WeightedSteiner.someActive p bits) := by
  simp only [censusTerms,append_total,unitTerms,input_value,eval_neg]
  change card (List.finRange p.edges.length) bits + card (List.finRange p.n) (fun u => !(s.value bits (.active u)))+
    indicator (s.value bits .seen)=_
  simp only [active,nonempty,WeightedSteiner.selected_count]
  have partition := FiniteRegions.card_complement (List.finRange p.n) (WeightedSteiner.active p bits)
  rw [List.length_finRange] at partition
  change card (List.finRange p.n) (fun u => !(WeightedSteiner.active p bits u))+WeightedSteiner.activeCount p bits=p.n at partition
  omega

def census {p : Instance} (s : Tape p) : Tape p :=
  let w := WeightedWords.compile (censusWidth p) (censusTerms s) (s.wire .zero)
  let eq := WordEquality.compare w.word p.n w.zero.neg
  append s (prepend w.program eq.script)

theorem census_valid {p : Instance} (s : Tape p) (bits : Bits p) (falseRail : s.value bits .zero=false)
    (active : ∀ u,s.value bits (.active u)=WeightedSteiner.active p bits u)
    (nonempty : s.value bits .seen=WeightedSteiner.someActive p bits) :
    valid (census s).script bits=true ↔ valid s.script bits=true ∧
      (WeightedSteiner.selected p bits).length+indicator (WeightedSteiner.someActive p bits)=WeightedSteiner.activeCount p bits := by
  let w := WeightedWords.compile (censusWidth p) (censusTerms s) (s.wire .zero)
  let eq := WordEquality.compare w.word p.n w.zero.neg
  change valid (concat s.script (prepend w.program eq.script)) bits=true ↔ _
  rw [concat_valid,prepend_valid,Bool.and_eq_true]
  apply and_congr_right
  intro _
  have massFit : WeightedWords.mass (censusTerms s)<2^censusWidth p := by
    rw [census_mass]
    exact BinaryWidths.fits _
  have fit : p.n<2^w.word.length := by
    rw [w.word_length]
    have all := BinaryWidths.fits (p.edges.length+p.n+1)
    change p.n<2^BinaryWidths.width (p.edges.length+p.n+1)
    omega
  have rail : w.zero.neg.eval (Program.eval w.program (s.world bits))=true := by
    rw [eval_neg]
    change !(WeightedWords.zeroValue w (s.world bits))=true
    rw [WeightedWords.compile_zero]
    change !(s.value bits .zero)=true
    rw [falseRail]
    rfl
  have checked := WordEquality.compare_valid w.word p.n w.zero.neg _ rail fit
  change valid eq.script (Program.eval w.program (s.world bits))=true ↔
    (WeightedSteiner.selected p bits).length+indicator (WeightedSteiner.someActive p bits)=WeightedSteiner.activeCount p bits
  rw [checked]
  change WeightedWords.value w (s.world bits)=p.n ↔ _
  have fitsSum := WeightedWords.no_overflow _ _ _ massFit (s.world bits) falseRail
  change WeightedWords.value w (s.world bits)=WeightedWords.total (censusTerms s) (s.world bits) at fitsSum
  rw [fitsSum,census_total s bits active nonempty]
  have bound : WeightedSteiner.activeCount p bits≤p.n := by
    unfold WeightedSteiner.activeCount card
    simpa only [List.length_finRange] using List.length_filter_le (WeightedSteiner.active p bits) (List.finRange p.n)
  omega

def costTerms {p : Instance} (s : Tape p) : List (WeightedWords.Term s.dim) :=
  ((List.finRange p.edges.length).filter (fun i => p.weight i != 0)).map (fun i => (s.input i,p.weight i))

theorem cost_mass {p : Instance} (s : Tape p) :
    WeightedWords.mass (costTerms s)=mass (List.finRange p.edges.length) p.weight := by
  have filtered (ls : List (Fin p.edges.length)) :
      mass (ls.filter (fun i => p.weight i != 0)) p.weight=mass ls p.weight := by
    induction ls with
    | nil => rfl
    | cons i rest ih =>
      by_cases h : p.weight i=0 <;> simp [mass,h,bne_iff_ne,Nat.zero_add] at ih ⊢ <;> exact ih
  simpa only [WeightedWords.mass,costTerms,List.map_map,Function.comp_def,mass] using
    filtered (List.finRange p.edges.length)

theorem cost_total {p : Instance} (s : Tape p) (bits : Bits p) :
    WeightedWords.total (costTerms s) (s.world bits)=WeightedSteiner.cost p bits := by
  have sum (xs : List (Fin p.edges.length)) :
      WeightedWords.total ((xs.filter (fun i => p.weight i != 0)).map (fun i => (s.input i,p.weight i))) (s.world bits)=
        mass (xs.filter bits) p.weight := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      cases on : bits i <;> by_cases coeff : p.weight i=0 <;>
        simp [coeff,bne_iff_ne,on,mass,WeightedWords.total,List.map_map,Function.comp_def] at ih ⊢ <;> omega
  exact sum _

def appendCost {p : Instance} (s : Tape p) : Tape p :=
  let terms := costTerms s
  let total := WeightedWords.mass terms
  if p.budget<total then
    let c := WeightedRows.compile (BinaryWidths.width total) terms (s.wire .zero) p.budget
    append s c.script
  else s

theorem cost_valid {p : Instance} (s : Tape p) (bits : Bits p) (falseRail : s.value bits .zero=false) :
    valid (appendCost s).script bits=true ↔ valid s.script bits=true ∧ WeightedSteiner.cost p bits≤p.budget := by
  by_cases live : p.budget<WeightedWords.mass (costTerms s)
  · let capacity := BinaryWidths.width (WeightedWords.mass (costTerms s))
    let c := WeightedRows.compile capacity (costTerms s) (s.wire .zero) p.budget
    have eq : appendCost s=append s c.script := ite_eq_left live
    rw [eq]
    change valid (concat s.script c.script) bits=true ↔ _
    rw [concat_valid,Bool.and_eq_true]
    have fits : WeightedWords.mass (costTerms s)<2^capacity := BinaryWidths.fits _
    have checked := WeightedRows.integer_valid capacity (costTerms s) (s.wire .zero) p.budget
      (Nat.lt_trans live fits) fits (s.world bits) falseRail
    change valid c.script (Program.eval (program s.script) bits)=_ at checked
    rw [checked,cost_total s bits]
    exact and_congr_right (fun _ => Iff.of_eq decide_eq_true_eq)
  · have eq : appendCost s=s := ite_eq_right live
    rw [eq]
    have limit : mass (List.finRange p.edges.length) p.weight≤p.budget := by
      rw [← cost_mass s]
      exact Nat.le_of_not_gt live
    have yes := Nat.le_trans (WeightedSteiner.allEdgesLimit p bits) limit
    exact ⟨fun h => ⟨h,yes⟩,And.left⟩

end NPFormal.SteinerArithmetic
