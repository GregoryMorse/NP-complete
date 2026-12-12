import CompleteWalkRank
import RankedCNFMinimum
import RawColorRank
import WalkNarrowFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CompleteWalkSAT
open CompleteWalkRank
open OrientedPermutationRank (count)
open GadgetSubstitution

def exact {P : Problem} (capacity : P.Instance → Nat)
    (rank : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (capacity p))) :
    ParsimoniousReduction P satProblem where
  map p := RankedCNF.emit (capacity p)
  witnesses p := (rank p).trans (RankedCNF.exactCode (capacity p))

def strict {P : Problem} (capacity : P.Instance → Nat)
    (rank : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (capacity p))) :
    UniformReduction P satProblem where
  map p := RankedCNF.emit (capacity p*2)
  factor _ := 2
  positive _ := by decide
  witnesses p := (((rank p).product (WitnessEquiv.refl (Fin 2))).trans
      (RankedCNF.taggedCode (capacity p) 2 (by decide))).symm

def decision {P : Problem} (capacity : P.Instance → Nat)
    (rank : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (capacity p)))
    (positive : ∀ p : P.Instance,0<capacity p) : DecisionReduction P satProblem where
  map _ := ⟨0,[]⟩
  correct p := ⟨fun _ => ⟨⟨Fin.elim0,fun j => Fin.elim0 j⟩⟩,fun _ =>
    ⟨(rank p).decode ⟨0,positive p⟩⟩⟩

def pathExact : ParsimoniousReduction pathProblem satProblem :=
  exact (fun p => count p.1) (fun p => pathRank p.2)

def cycleExact : ParsimoniousReduction cycleProblem satProblem :=
  exact (fun p => count p.1) (fun p => cycleRank p.2)

def pathStrict : UniformReduction pathProblem satProblem :=
  strict (fun p => count p.1) (fun p => pathRank p.2)

def cycleStrict : UniformReduction cycleProblem satProblem :=
  strict (fun p => count p.1) (fun p => cycleRank p.2)

def pathDecision : DecisionReduction pathProblem satProblem :=
  decision (fun p => count p.1) (fun p => pathRank p.2) (fun p => OrientedPermutationRank.positive p.1)

def cycleDecision : DecisionReduction cycleProblem satProblem :=
  decision (fun p => count p.1) (fun p => cycleRank p.2) (fun p => OrientedPermutationRank.positive p.1)

def pathThree : ParsimoniousReduction pathProblem NumericRoutes.threeSatProblem :=
  pathExact.trans TypedCNF.exactPrefix

def cycleThree : ParsimoniousReduction cycleProblem NumericRoutes.threeSatProblem :=
  cycleExact.trans TypedCNF.exactPrefix

def narrowStrict {P : Problem} (r : UniformReduction P satProblem) :
    UniformReduction P NumericRoutes.threeSatProblem where
  map p := TypedCNF.exactPrefix.map (r.map p)
  factor := r.factor
  positive := r.positive
  witnesses p := (TypedCNF.exactPrefix.witnesses (r.map p)).symm.trans (r.witnesses p)

theorem exact_variables {W : Type} {q : Nat} (rank : WitnessEquiv W (Fin q))
    (target : CNF) (witnesses : WitnessEquiv W (Solutions satProblem target)) :
    (RankedCNF.emit q).n≤target.n := by
  let e := rank.symm.trans witnesses
  exact (OrdinalBits.width_le_iff q target.n).mpr
    (RawColorRank.rank_capacity q target e.encode (fun _ _ h => e.encode_injective h))

theorem strict_variables {W : Type} {q : Nat} (rank : WitnessEquiv W (Fin q))
    (positive : 0<q) (target : CNF) (factor : Nat) (strict : 1<factor)
    (witnesses : WitnessEquiv (W × Fin factor) (Solutions satProblem target)) :
    (RankedCNF.emit q).n+1≤target.n := by
  let e := (WitnessEquiv.finProduct q factor (by omega)).symm.trans
    (((rank.symm).product (WitnessEquiv.refl (Fin factor))).trans witnesses)
  have room := RawColorRank.rank_capacity _ target e.encode (fun _ _ h => e.encode_injective h)
  exact OrdinalBits.strict_width positive strict (by simpa only [Nat.mul_comm factor] using room)

theorem fixed_rank_minimum (q : Nat) (target : Formula (Fin (OrdinalBits.width q)))
    (fixed : ∀ word,evaluate .cnf target word=decide (LaminarRadix.packSum word<q)) :
    (RankedCNF.emit q).clauses.length≤target.length ∧
      ((RankedCNF.emit q).clauses.map List.length).sum≤(target.map List.length).sum ∧
      ClauseCosts.width (RankedCNF.emit q).clauses≤ClauseCosts.width target := by
  have rs : (RankedCNF.emit q).clauses.map List.length=(RankedCNF.rows q).map List.length := by
    simp [RankedCNF.emit,FiniteCNF.formula,List.map_map,Function.comp_def]
  have count := congrArg List.length rs
  simp only [List.length_map] at count
  rw [count,rs]
  change _ ∧ _ ∧ ((RankedCNF.emit q).clauses.map List.length).foldr Nat.max 0≤_
  rw [rs]
  have width_eq {A : Type} (ls : List (List A)) : FixedDecoderCNF.width ls=ClauseCosts.width ls := by
    induction ls with
    | nil => rfl
    | cons hd tl ih =>
      change max hd.length (FixedDecoderCNF.width tl)=max hd.length (ClauseCosts.width tl)
      rw [ih]
  have h := RankedCNFMinimum.fixed_decoder_minimum q target fixed
  simpa only [width_eq,ClauseCosts.width] using h

theorem doubled_lengths (w cap : Nat) (fit : cap<2^w) :
    RankedCNF.cutoffLengths (w+1) (2*cap+1)=RankedCNF.cutoffLengths w cap := by
  induction w generalizing cap with
  | zero =>
    have zero : cap=0 := by omega
    subst cap
    decide
  | succ w ih =>
    have pow : 2^(w+1)=2^w*2 := Nat.pow_succ _ _
    change (if 2*cap+1<2^(w+1) then 1::RankedCNF.cutoffLengths (w+1) (2*cap+1)
      else (RankedCNF.cutoffLengths (w+1) (2*cap+1-2^(w+1))).map Nat.succ)=
      (if cap<2^w then 1::RankedCNF.cutoffLengths w cap
      else (RankedCNF.cutoffLengths w (cap-2^w)).map Nat.succ)
    by_cases small : cap<2^w
    · have h : 2*cap+1<2^(w+1) := by omega
      rw [ite_eq_left h,ite_eq_left small,ih cap small]
    · have h : ¬2*cap+1<2^(w+1) := by omega
      have lower : cap-2^w<2^w := by omega
      have arith : 2*cap+1-2^(w+1)=2*(cap-2^w)+1 := by omega
      rw [ite_eq_right h,ite_eq_right small,arith,ih _ lower]

theorem strict_shape (q : Nat) (positive : 0<q) :
    (RankedCNF.emit (q*2)).n=(RankedCNF.emit q).n+1 ∧
      (RankedCNF.emit (q*2)).clauses.map List.length=(RankedCNF.emit q).clauses.map List.length := by
  have size := RankedCNF.two_tag_variables positive
  refine ⟨size,?_⟩
  have w : OrdinalBits.width (q*2)=OrdinalBits.width q+1 := size
  have cap : q*2-1=2*(q-1)+1 := by omega
  have fit : q-1<2^OrdinalBits.width q := by have each := OrdinalBits.fits q; omega
  rw [RankedCNF.emitted_lengths,RankedCNF.emitted_lengths,ite_eq_right (by omega : q*2≠0),
    ite_eq_right (by omega : q≠0),w,cap,doubled_lengths _ _ fit]

def excess (q : Nat) : Nat := FlatCompiler.auxiliaries (PalomarBridge.formula (RankedCNF.emit q))

theorem excess_from_lengths (q : Nat) :
    excess q=(((RankedCNF.emit q).clauses.map List.length).map (fun n => n-3)).sum := by
  simp [excess,FlatCompiler.auxiliaries,PalomarBridge.formula,FlatCompiler.extra,List.map_map,Function.comp_def]

theorem narrow_same_excess (q : Nat) (positive : 0<q) : excess (q*2)=excess q := by
  rw [excess_from_lengths (q*2),excess_from_lengths q,(strict_shape q positive).2]

theorem narrow_shape (q : Nat) :
    let f := RankedCNF.emit q
    let out := (TypedCNF.exactPrefix.map f).val
    out.n=f.n+excess q ∧ out.clauses.length=f.clauses.length+3*excess q ∧
      (out.clauses.map List.length).sum=(f.clauses.map List.length).sum+6*excess q ∧
      ClauseCosts.width out.clauses=min 3 (ClauseCosts.width f.clauses) := by
  let f := RankedCNF.emit q
  have h := TypedCNF.exact_shape f
  have w := (WalkNarrowFrontier.width_of_full f).trans (OneHotNarrowComparison.target_width f)
  refine ⟨h.1,?_,?_,w⟩
  · simpa only [excess,f,PalomarBridge.formula,List.length_map] using h.2.1
  · simpa only [excess,f,FlatCompiler.literals,PalomarBridge.formula,List.map_map,Function.comp_def,
      List.length_map] using h.2.2

theorem narrow_exact_variables {W : Type} {q : Nat} (rank : WitnessEquiv W (Fin q))
    (noAux : excess q=0) (target : NumericRoutes.threeSatProblem.Instance)
    (witnesses : WitnessEquiv W (Solutions NumericRoutes.threeSatProblem target)) :
    (TypedCNF.exactPrefix.map (RankedCNF.emit q)).val.n≤target.val.n := by
  have dims := (narrow_shape q).1
  rw [dims,noAux,Nat.add_zero]
  exact exact_variables rank target.val witnesses

theorem narrow_strict_variables {W : Type} {q : Nat} (rank : WitnessEquiv W (Fin q))
    (positive : 0<q) (noAux : excess q=0) (target : NumericRoutes.threeSatProblem.Instance)
    (factor : Nat) (strict : 1<factor)
    (witnesses : WitnessEquiv (W × Fin factor) (Solutions NumericRoutes.threeSatProblem target)) :
    (TypedCNF.exactPrefix.map (RankedCNF.emit (q*2))).val.n≤target.val.n := by
  rw [(narrow_shape (q*2)).1,narrow_same_excess q positive,noAux,Nat.add_zero,(strict_shape q positive).1]
  exact strict_variables rank positive target.val factor strict witnesses

end NPFormal.CompleteWalkSAT
