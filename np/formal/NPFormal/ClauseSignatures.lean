import NPFormal.ClauseCompatibility
import NPFormal.FiniteRegions
import NPFormal.ThreeClauseSpectrum
set_option linter.unusedSimpArgs false
namespace NPFormal.ClauseSignatures
open GadgetSubstitution CountCubes CNFCubes ClauseCompatibility

def occurs {n : Nat} (row : List (Signed (Fin n))) (i : Fin n) : Bool :=
  decide (i ∈ row.map Signed.var)

theorem occurs_mem {n : Nat} (row : List (Signed (Fin n))) (l : Signed (Fin n)) (h : l ∈ row) :
    occurs row l.var=true := by
  apply decide_eq_true
  exact List.mem_map.mpr ⟨l,h,rfl⟩

theorem support_card {n : Nat} (row : List (Signed (Fin n))) :
    support row = FiniteRegions.card (List.finRange n) (occurs row) := by
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  by_cases h : i ∈ row.map Signed.var <;> simp [mask,CNFDensity.pins,occurs,h]

theorem occurs_append {n : Nat} (a b : List (Signed (Fin n))) (i : Fin n) :
    occurs (a++b) i = (occurs a i || occurs b i) := by
  simp [occurs]

theorem support_pair {n : Nat} (a b : List (Signed (Fin n))) :
    support (a++b) = FiniteRegions.card (List.finRange n) (fun i => occurs a i || occurs b i) := by
  rw [support_card]
  congr 1
  funext i
  exact occurs_append a b i

theorem support_triple {n : Nat} (a b c : List (Signed (Fin n))) :
    support (a++b++c) = FiniteRegions.card (List.finRange n) (fun i => occurs a i || occurs b i || occurs c i) := by
  rw [support_card]
  congr 1
  funext i
  rw [occurs_append,occurs_append]

def signature {n : Nat} (a b c : List (Signed (Fin n))) : FiniteRegions.Signature :=
  FiniteRegions.signature (List.finRange n) (occurs a) (occurs b) (occurs c)

theorem formula_occurs {n : Nat} (a b c : List (Signed (Fin n))) (i : Fin n) :
    SupportCompression.occurs [a,b,c] i = (occurs a i || occurs b i || occurs c i) := by
  simp [SupportCompression.occurs,SupportCompression.variables,occurs,Bool.or_assoc]

theorem sizes {n : Nat} (a b c : List (Signed (Fin n))) :
    (signature a b c).a=support a ∧ (signature a b c).b=support b ∧ (signature a b c).c=support c :=
  ⟨(support_card a).symm,(support_card b).symm,(support_card c).symm⟩

theorem feasible {n : Nat} (a b c : List (Signed (Fin n))) :
    let s := signature a b c
    ThreeClauseSpectrum.feasible s.a s.b s.c s.ab s.ac s.bc s.t := by
  let s := signature a b c
  have h := FiniteRegions.venn_bounds (List.finRange n) (occurs a) (occurs b) (occurs c)
  change s.ab≤s.a ∧ s.ab≤s.b ∧ s.ac≤s.a ∧ s.ac≤s.c ∧ s.bc≤s.b ∧ s.bc≤s.c ∧
    s.t≤s.ab ∧ s.t≤s.ac ∧ s.t≤s.bc ∧ s.ab+s.ac≤s.a+s.t ∧ s.ab+s.bc≤s.b+s.t ∧ s.ac+s.bc≤s.c+s.t at h
  change ThreeClauseSpectrum.feasible s.a s.b s.c s.ab s.ac s.bc s.t
  unfold ThreeClauseSpectrum.feasible
  omega

theorem pair_sizes {n : Nat} (a b c : List (Signed (Fin n))) :
    let s := signature a b c
    support (a++b)=s.a+s.b-s.ab ∧ support (a++c)=s.a+s.c-s.ac ∧ support (b++c)=s.b+s.c-s.bc := by
  let s := signature a b c
  have ab := FiniteRegions.pair_union (List.finRange n) (occurs a) (occurs b)
  have ac := FiniteRegions.pair_union (List.finRange n) (occurs a) (occurs c)
  have bc := FiniteRegions.pair_union (List.finRange n) (occurs b) (occurs c)
  rw [← support_pair] at ab ac bc
  change support (a++b)+s.ab=s.a+s.b at ab
  change support (a++c)+s.ac=s.a+s.c at ac
  change support (b++c)+s.bc=s.b+s.c at bc
  change support (a++b)=s.a+s.b-s.ab ∧ support (a++c)=s.a+s.c-s.ac ∧ support (b++c)=s.b+s.c-s.bc
  omega

theorem union_size {n : Nat} (a b c : List (Signed (Fin n))) :
    let s := signature a b c
    support (a++b++c)=s.a+s.b+s.c-s.ab-s.ac-s.bc+s.t := by
  let s := signature a b c
  have eq := FiniteRegions.triple_union (List.finRange n) (occurs a) (occurs b) (occurs c)
  rw [← support_triple] at eq
  change support (a++b++c)+s.ab+s.ac+s.bc=s.a+s.b+s.c+s.t at eq
  have h := FiniteRegions.venn_bounds (List.finRange n) (occurs a) (occurs b) (occurs c)
  change s.ab≤s.a ∧ s.ab≤s.b ∧ s.ac≤s.a ∧ s.ac≤s.c ∧ s.bc≤s.b ∧ s.bc≤s.c ∧
    s.t≤s.ab ∧ s.t≤s.ac ∧ s.t≤s.bc ∧ s.ab+s.ac≤s.a+s.t ∧ s.ab+s.bc≤s.b+s.t ∧ s.ac+s.bc≤s.c+s.t at h
  change support (a++b++c)=s.a+s.b+s.c-s.ab-s.ac-s.bc+s.t
  omega

theorem disjoint_compatible {n : Nat} (a b : List (Signed (Fin n))) (ha : Coherent a) (hb : Coherent b)
    (disjoint : FiniteRegions.card (List.finRange n) (fun i => occurs a i && occurs b i)=0) :
    falsifiable (a++b)=true := by
  apply (falsifiable_eq_true _).mpr
  apply (coherent_append a b).mpr
  refine ⟨ha,hb,?_⟩
  intro l hl r hr same
  have empty := FiniteRegions.zero_at (List.finRange n) (fun i => occurs a i && occurs b i)
    disjoint l.var (List.mem_finRange _)
  have al := occurs_mem a l hl
  have bl : occurs b l.var=true := by rw [same]; exact occurs_mem b r hr
  simp [al,bl] at empty

theorem inclusion_three {n : Nat} (a b c : List (Signed (Fin n))) :
    count (evaluate .cnf [a,b,c]) + count (fun x => !clause a x) + count (fun x => !clause b x) +
      count (fun x => !clause c x) + count (fun x => !clause (a++b++c) x) =
    2^n + count (fun x => !clause (a++b) x) + count (fun x => !clause (a++c) x) +
      count (fun x => !clause (b++c) x) := by
  have h := CountCubes.inclusion_three (fun x => !clause a x) (fun x => !clause b x) (fun x => !clause c x)
  have ev : evaluate .cnf [a,b,c] = (fun x => clause a x && clause b x && clause c x) := by
    funext x; simp [evaluate,clause,Bool.and_assoc]
  simpa only [ev,clause_append,Bool.not_not,Bool.not_or] using h

/-- An actual full-support CNF has exactly the count of its Venn/sign profile.
    Raw clauses may repeat literals; coherence excludes only tautologies. -/
theorem count_signature {n : Nat} (a b c : List (Signed (Fin n)))
    (ha : Coherent a) (hb : Coherent b) (hc : Coherent c)
    (covers : ∀ i, (occurs a i || occurs b i || occurs c i)=true) :
    let s := signature a b c
    (count (evaluate .cnf [a,b,c]) : Int) =
      ThreeClauseSpectrum.value s.a s.b s.c s.ab s.ac s.bc s.t
        (falsifiable (a++b)) (falsifiable (a++c)) (falsifiable (b++c)) := by
  let s := signature a b c
  have sz := sizes a b c
  change s.a=support a ∧ s.b=support b ∧ s.c=support c at sz
  have pairs := pair_sizes a b c
  change support (a++b)=s.a+s.b-s.ab ∧ support (a++c)=s.a+s.c-s.ac ∧ support (b++c)=s.b+s.c-s.bc at pairs
  have full : support (a++b++c)=n := by
    rw [support_triple]
    exact (FiniteRegions.full _ _ (fun i _ => covers i)).trans List.length_finRange
  have union := union_size a b c
  change support (a++b++c)=s.a+s.b+s.c-s.ab-s.ac-s.bc+s.t at union
  have arity : s.a+s.b+s.c-s.ab-s.ac-s.bc+s.t=n := union.symm.trans full
  have balance := inclusion_three a b c
  rw [ClauseCompatibility.rejected_count a,ClauseCompatibility.rejected_count b,
    ClauseCompatibility.rejected_count c,ClauseCompatibility.rejected_count (a++b++c),
    ClauseCompatibility.rejected_count (a++b),ClauseCompatibility.rejected_count (a++c),
    ClauseCompatibility.rejected_count (b++c),
    (falsifiable_eq_true a).mpr ha,(falsifiable_eq_true b).mpr hb,(falsifiable_eq_true c).mpr hc,
    triple_flag,full] at balance
  simp only [ite_true,Nat.sub_self,Nat.pow_zero] at balance
  rw [← sz.1,← sz.2.1,← sz.2.2,pairs.1,pairs.2.1,pairs.2.2] at balance
  have integer := congrArg (fun v : Nat => (v : Int)) balance
  simp only [Int.natCast_add,Int.natCast_pow,apply_ite] at integer
  change (count (evaluate .cnf [a,b,c]) : Int) =
    ThreeClauseSpectrum.value s.a s.b s.c s.ab s.ac s.bc s.t
      (falsifiable (a++b)) (falsifiable (a++c)) (falsifiable (b++c))
  unfold ThreeClauseSpectrum.value
  rw [arity]
  cases p : falsifiable (a++b) <;> cases q : falsifiable (a++c) <;> cases r : falsifiable (b++c) <;>
    simp [p,q,r] at integer ⊢ <;> omega

end NPFormal.ClauseSignatures
