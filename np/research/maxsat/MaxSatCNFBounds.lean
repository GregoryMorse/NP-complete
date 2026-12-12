import MaxSatCNF
import NPFormal.FiniteGraphCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MaxSatCNFBounds
open MaxSatBridge MaxSatCNF

theorem missing_clauses (f : CNF) (no : Solutions satProblem f → False) : 1≤f.clauses.length := by
  by_cases empty : f.clauses=[]
  · have all : Solutions satProblem f := ⟨fun _ => false,
      (PalomarBridge.satisfied_iff_all f _).mpr (by simp [empty])⟩
    exact False.elim (no all)
  · exact List.length_pos_iff.mpr empty

def allWords (p : Threshold) (q : p.minimum≤0) :
    WitnessEquiv (Fin p.tape.n → Bool) (Solutions maxsatProblem p) where
  encode w := ⟨w,by change p.minimum≤(score p.tape w : Int); omega⟩
  decode w := w.val
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem fits_models (m : Nat) (f : CNF) (read : Fin m → Solutions satProblem f)
    (unique : ∀ a b,read a=read b → a=b) :
    m≤2^f.n := by
  let codes := BitCodes.equivalence f.n
  exact FiniteGraphCounts.retained_vertices (fun i => codes.encode (read i).val) (fun a b same =>
    unique a b (Subtype.ext (codes.encode_injective same)))

theorem exact_cube (p : Threshold) (q : p.minimum≤0) (narrow : Bool) :
    (unweightedBuild p narrow).formula=cube p.tape.n := by
  have branch : unweightedBuild p narrow = unconstrained narrow p.tape.n (accepts p) (fun w => by
      change p.minimum≤(score p.tape w : Int)
      omega) := by
    unfold unweightedBuild
    apply dite_eq_left q
  exact congrArg MaxSatCNF.Result.formula branch

theorem exact_variables (p : Threshold) (q : p.minimum≤0) (f : CNF)
    (codec : WitnessEquiv (Solutions maxsatProblem p) (Solutions satProblem f)) :
    p.tape.n≤f.n := by
  let e := (BitCodes.equivalence p.tape.n).symm.trans ((allWords p q).trans codec)
  have fits := fits_models _ f e.encode (fun _ _ same => e.encode_injective same)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2 : Nat))).mp fits

theorem tagged_variables (p : Threshold) (q : p.minimum≤0) (f : CNF) (k : Nat) (strict : 1<k)
    (codec : WitnessEquiv (Solutions maxsatProblem p × Fin k) (Solutions satProblem f)) :
    p.tape.n+1≤f.n := by
  let e := (WitnessEquiv.finProduct (2^p.tape.n) k (by omega)).symm.trans
    ((((BitCodes.equivalence p.tape.n).symm.trans (allWords p q)).product (WitnessEquiv.refl (Fin k))).trans codec)
  have fits := fits_models _ f e.encode (fun _ _ same => e.encode_injective same)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2 : Nat))).mp
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left _ strict) fits

def twoCode (p : Threshold) (q : p.minimum≤0) :
    WitnessEquiv (Solutions maxsatProblem p × Fin 2) (Solutions satProblem (cube (p.tape.n+1))) := by
  let trueWords : WitnessEquiv (Fin (p.tape.n+1) → Bool) {w : Fin (p.tape.n+1) → Bool // True} :=
    ⟨fun w => ⟨w,trivial⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact (((allWords p q).symm.product (BitCodes.equivalence 1).symm).trans
    (PrivateLayout.join p.tape.n 1 Bool)).trans
      (trueWords.trans (unconstrained false (p.tape.n+1) (fun _ => True) (fun _ => trivial)).witnesses)

theorem sufficient_precision {n : Nat} (terms : List (WeightedWords.Term n)) (peak : Fin n → Bool)
    (realized : ∀ e∈terms,e.1.eval peak=true) (width : Nat) (positive : 0<width)
    (fits : ∀ w,WeightedWords.total terms w<2^width) :
    BinaryWidths.width (WeightedWords.mass terms)≤width := by
  have maximal : WeightedWords.total terms peak=WeightedWords.mass terms := by
    unfold WeightedWords.total WeightedWords.mass
    congr 1
    apply List.map_congr_left
    intro e belongs
    simp [realized e belongs]
  exact BinaryWidths.minimum _ _ positive (maximal ▸ fits peak)

end NPFormal.MaxSatCNFBounds
