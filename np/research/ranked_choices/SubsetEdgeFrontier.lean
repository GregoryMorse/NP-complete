import SparseSubsetLayouts
import SmallSubsetFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SubsetEdgeFrontier
open SubsetDuality (Kind Instance problem)
open SubsetCountBounds (models)
open SparseSubsetLayouts (Shape)
open GraphComplements (edgeCount)
open RankedFifteenBounds (amount positive)

inductive Layout
  | baseline (exponent : Nat)
  | sparse (shape : Shape) (free threshold : Nat)
  deriving DecidableEq, Repr

def order : Layout → Nat
  | .baseline e => e+5
  | .sparse s t _ => SparseSubsetLayouts.width s+t

def edges : Layout → Nat
  | .baseline _ => 3
  | .sparse s _ _ => SparseSubsetLayouts.edgeSize s

def count : Layout → Nat
  | .baseline e => amount e
  | .sparse s t k => SparseSubsetLayouts.size s t k

def target (kind : Kind) : Layout → Instance
  | .baseline e => RankedFifteenSubset.target kind e
  | .sparse s t k => SparseSubsetLayouts.target kind s t k

def code (kind : Kind) : (l : Layout) → WitnessEquiv (Fin (count l)) (Solutions (problem kind) (target kind l))
  | .baseline e => RankedFifteenSubset.code kind e
  | .sparse s t k => SparseSubsetLayouts.code kind s t k

theorem target_count (kind : Kind) (l : Layout) : models kind (target kind l)=count l := by
  cases l
  · exact RankedFifteenSubset.target_count _ _
  · exact SparseSubsetLayouts.target_count _ _ _ _

theorem target_order (kind : Kind) (l : Layout) : (target kind l).graph.n=order l := by
  cases l
  · cases kind <;> simp [target,order,RankedFifteenSubset.target,SubsetDuality.output,
      SubsetDuality.toggleGraph]
    all_goals omega
  · exact SparseSubsetLayouts.target_order _ _ _ _

theorem target_edges (kind : Kind) (h : kind≠.clique) (l : Layout) :
    edgeCount (target kind l).graph=edges l := by
  cases l with
  | baseline e =>
    cases kind
    · exact RankedFifteenSubset.graph_edges e
    · exact RankedFifteenSubset.graph_edges e
    · exact (h rfl).elim
  | sparse s t k => exact SparseSubsetLayouts.target_edges kind h s t k

def exp (b : Nat) (strict : Bool) : Nat := b+strict.toNat

def factor (b c : Nat) : Nat := c / amount b

def allowed (strict : Bool) (f : Nat) : Bool := if strict then decide (1<f) else f==1

def eligible (b : Nat) (strict : Bool) (c : Nat) : Bool :=
  allowed strict (factor b c) && (amount b * factor b c == c)

theorem eligible_iff (b : Nat) (strict : Bool) (c : Nat) :
    eligible b strict c=true ↔ ∃ f, allowed strict f=true ∧ c=amount b*f := by
  simp only [eligible,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨good,same⟩
    exact ⟨factor b c,good,same.symm⟩
  · rintro ⟨f,good,rfl⟩
    rw [show factor b (amount b*f)=f from Nat.mul_div_cancel_left f (positive b)]
    exact ⟨good,rfl⟩

theorem eligible_floor {b c : Nat} {strict : Bool} (fit : eligible b strict c=true) :
    amount (exp b strict)≤c := by
  obtain ⟨f,good,rfl⟩ := (eligible_iff b strict c).mp fit
  cases strict with
  | false =>
    have one : f=1 := eq_of_beq good
    simp [exp,one]
  | true =>
    have atLeast : 2≤f := of_decide_eq_true good
    change amount (b+1)≤amount b*f
    rw [RankedFifteenFrontier.next_amount]
    exact Nat.mul_le_mul_left _ atLeast

theorem baseline_eligible (b : Nat) (strict : Bool) :
    eligible b strict (count (.baseline (exp b strict)))=true := by
  apply (eligible_iff b strict _).mpr
  cases strict
  · exact ⟨1,rfl,by simp [count,exp]⟩
  · exact ⟨2,rfl,RankedFifteenFrontier.next_amount b⟩

def shapes : List Shape := [.empty,.edge,.path,.matching]

def candidates (b : Nat) (strict : Bool) (cap : Nat) : List Layout :=
  (.baseline (exp b strict) :: shapes.flatMap (fun s =>
    (List.range (cap+1)).flatMap (fun t => (List.range (cap+1)).map (.sparse s t))))
    |>.filter (fun l => decide (order l≤cap) && eligible b strict (count l))

theorem candidate_fit {b cap : Nat} {strict : Bool} {l : Layout}
    (seen : l∈candidates b strict cap) : order l≤cap ∧ eligible b strict (count l)=true := by
  have h := (List.mem_filter.mp seen).2
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using h

theorem baseline_mem {b cap : Nat} {strict : Bool}
    (fits : order (.baseline (exp b strict))≤cap) :
    .baseline (exp b strict)∈candidates b strict cap := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_cons_self, Bool.and_eq_true_iff.mpr ⟨decide_eq_true fits,baseline_eligible b strict⟩⟩

theorem sparse_mem {b cap t k : Nat} {strict : Bool} {s : Shape}
    (fits : order (.sparse s t k)≤cap)
    (eligibleCount : eligible b strict (count (.sparse s t k))=true) :
    .sparse s t k∈candidates b strict cap := by
  have live : 0<SparseSubsetLayouts.size s t k := Nat.lt_of_lt_of_le (positive _) (eligible_floor eligibleCount)
  have boundK := SparseSubsetLayouts.cutoff s t k live
  have shape : s∈shapes := by cases s <;> decide
  apply List.mem_filter.mpr
  refine ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s,shape,
    List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ?_,
    List.mem_map.mpr ⟨k,List.mem_range.mpr ?_,rfl⟩⟩⟩),?_⟩
  · change SparseSubsetLayouts.width s+t≤cap at fits
    omega
  · change SparseSubsetLayouts.width s+t≤cap at fits
    omega
  · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true fits,eligibleCount⟩

theorem conflicts_edges (kind : Kind) (h : kind≠.clique) (p : Instance) :
    (SubsetRows.conflicts kind p).length=edgeCount p.graph := by
  cases kind
  · rfl
  · rfl
  · exact (h rfl).elim

/-- Every competing graph is weakly dominated by a candidate through its own order. -/
theorem spanning (kind : Kind) (notClique : kind≠.clique) (p : Instance)
    (b cap : Nat) (strict : Bool) (bounded : p.graph.n≤cap)
    (good : eligible b strict (models kind p)=true) :
    ∃ l∈candidates b strict cap, order l≤p.graph.n ∧ edges l≤edgeCount p.graph := by
  let e := exp b strict
  have many := eligible_floor good
  have physical := conflicts_edges kind notClique p
  rcases SparseThresholdCounts.comparison_envelope kind p e many with dense | sparse
  · exact ⟨.baseline e,baseline_mem (Nat.le_trans dense.1 bounded),dense.1,physical ▸ dense.2⟩
  · have floor := SubsetCountBounds.order_floor kind p e many
    obtain ⟨s,sameEdges,width,sameCount⟩ := SparseSubsetLayouts.realize_spectrum
      (by omega) sparse.1 sparse.2
    let l := Layout.sparse s (p.graph.n-SparseSubsetLayouts.width s) (RankedSubsetOrder.minimumThreshold kind p)
    have orderEq : order l=p.graph.n := by
      change SparseSubsetLayouts.width s+(p.graph.n-SparseSubsetLayouts.width s)=p.graph.n
      omega
    have countEq : count l=models kind p := sameCount
    have edgeEq : edges l=edgeCount p.graph := sameEdges.trans physical
    have bound : order l≤cap := Nat.le_trans (Nat.le_of_eq orderEq) bounded
    have fit : eligible b strict (count l)=true := by rw [countEq]; exact good
    exact ⟨l,sparse_mem bound fit,Nat.le_of_eq orderEq,Nat.le_of_eq edgeEq⟩

def beats (a b : Layout) : Bool :=
  decide (order a≤order b ∧ edges a≤edges b ∧ order a+edges a<order b+edges b)

def frontier (b : Nat) (strict : Bool) (cap : Nat) : List Layout :=
  let pool := candidates b strict cap
  pool.filter fun a => !(pool.any fun c => beats c a)

theorem candidate_at (b : Nat) (strict : Bool) (cap : Nat) (l : Layout)
    (h : l∈candidates b strict cap) :
    ∃ f∈frontier b strict cap, order f≤order l ∧ edges f≤edges l := by
  generalize sizeEq : order l+edges l=n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases dominated : (candidates b strict cap).any (fun c => beats c l)=true
    · obtain ⟨a,ha,improves⟩ := List.any_eq_true.mp dominated
      have size := of_decide_eq_true improves
      change order a≤order l ∧ edges a≤edges l ∧ order a+edges a<order l+edges l at size
      obtain ⟨f,hf,fo,fe⟩ := ih (order a+edges a) (sizeEq ▸ size.2.2) a ha rfl
      exact ⟨f,hf,Nat.le_trans fo size.1,Nat.le_trans fe size.2.1⟩
    · have stay : l∈frontier b strict cap := by
        exact List.mem_filter.mpr ⟨h,by simpa only [Bool.not_eq_true'] using Bool.eq_false_of_ne_true dominated⟩
      exact ⟨l,stay,Nat.le_refl _,Nat.le_refl _⟩

theorem complete (kind : Kind) (notClique : kind≠.clique) (p : Instance)
    (b cap : Nat) (strict : Bool) (bounded : p.graph.n≤cap)
    (good : eligible b strict (models kind p)=true) :
    ∃ f∈frontier b strict cap, order f≤p.graph.n ∧ edges f≤edgeCount p.graph := by
  obtain ⟨l,hl,no,ne⟩ := spanning kind notClique p b cap strict bounded good
  obtain ⟨f,hf,fo,fe⟩ := candidate_at b strict cap l hl
  exact ⟨f,hf,Nat.le_trans fo no,Nat.le_trans fe ne⟩

/-- The cap limits which minimal points we output, never which graphs can dominate one. -/
theorem minimal (kind : Kind) (notClique : kind≠.clique) (p : Instance)
    {b cap : Nat} {strict : Bool} {l : Layout} (h : l∈frontier b strict cap)
    (good : eligible b strict (models kind p)=true)
    (betterOrder : p.graph.n≤order l) (betterEdges : edgeCount p.graph≤edges l) :
    p.graph.n=order l ∧ edgeCount p.graph=edges l := by
  have mem := List.mem_filter.mp h
  have bound := (candidate_fit mem.1).1
  obtain ⟨a,ha,no,ne⟩ := spanning kind notClique p b cap strict (Nat.le_trans betterOrder bound) good
  by_cases same : p.graph.n=order l ∧ edgeCount p.graph=edges l
  · exact same
  · have improves : beats a l=true := decide_eq_true (by omega)
    have absent : (candidates b strict cap).any (fun c => beats c l)=false := by
      simpa only [Bool.not_eq_true'] using mem.2
    have missing := Bool.ne_true_of_eq_false absent
    exact (missing (List.any_eq_true.mpr ⟨a,ha,improves⟩)).elim

theorem tail_top (n : Nat) : BitThresholdRank.tail n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (BitThresholdRank.tail n (n+1)+BitThresholdRank.tail n n)=1
    rw [MemoThresholdRank.tail_zero n (n+1) (by omega),ih]

theorem tail_before_top (n : Nat) : BitThresholdRank.tail (n+1) n=n+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change BitThresholdRank.tail (n+1) (n+1)+BitThresholdRank.tail (n+1) n=n+1+2
    rw [tail_top,ih]
    omega

def sufficientCap (b : Nat) (strict : Bool) : Nat := amount (exp b strict)-1

theorem cutoff_edgeless (b : Nat) (strict : Bool) :
    ∃ l∈candidates b strict (sufficientCap b strict), edges l=0 := by
  let e := exp b strict
  let cap := sufficientCap b strict
  have size : 1<amount e := by
    have pow := Nat.two_pow_pos e
    unfold amount
    omega
  have below : cap-1+1=cap := by change (amount e-1)-1+1=amount e-1; omega
  have enough : cap+1=amount e := by change amount e-1+1=amount e; omega
  let l := Layout.sparse .empty cap (cap-1)
  have n : order l=cap := Nat.zero_add _
  have countEq : count l=amount e := by
    change SparseSubsetLayouts.size .empty cap (cap-1)=amount e
    rw [SparseSubsetLayouts.empty_size]
    calc
      BitThresholdRank.tail cap (cap-1)=BitThresholdRank.tail (cap-1+1) (cap-1) :=
        congrArg (fun n => BitThresholdRank.tail n (cap-1)) below.symm
      _ = cap-1+2 := tail_before_top _
      _ = amount e := by omega
  have fit : eligible b strict (count l)=true := by
    rw [countEq]
    exact baseline_eligible b strict
  exact ⟨l,sparse_mem (Nat.le_of_eq n) fit,rfl⟩

/-- Every target is dominated by a layout in this finite frontier. The cap
can be exponential in the bit length of the known source count. -/
theorem complete_unbounded (kind : Kind) (notClique : kind≠.clique) (p : Instance)
    (b : Nat) (strict : Bool) (good : eligible b strict (models kind p)=true) :
    ∃ f∈frontier b strict (sufficientCap b strict), order f≤p.graph.n ∧ edges f≤edgeCount p.graph := by
  by_cases bounded : p.graph.n≤sufficientCap b strict
  · exact complete kind notClique p b _ strict bounded good
  · obtain ⟨l,hl,noEdges⟩ := cutoff_edgeless b strict
    obtain ⟨f,hf,fo,fe⟩ := candidate_at b strict _ l hl
    have cap := (candidate_fit hl).1
    exact ⟨f,hf,by omega,by omega⟩

def exact {P : Problem} (kind : Kind) (b : P.Instance → Nat) (l : P.Instance → Layout)
    (src : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p))))
    (fit : ∀ p, eligible (b p) false (count (l p))=true) :
    ParsimoniousReduction P (problem kind) where
  map p := target kind (l p)
  witnesses p := (src p).trans ((WitnessEquiv.finCast (by
    obtain ⟨f,h,same⟩ := (eligible_iff _ _ _).mp (fit p)
    have one : f=1 := eq_of_beq h
    simpa [one] using same.symm)).trans (code kind (l p)))

theorem divisor_gt_one (b : Nat) (l : Layout) (fit : eligible b true (count l)=true) :
    1<factor b (count l) := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp fit).1

def strict {P : Problem} (kind : Kind) (b : P.Instance → Nat) (l : P.Instance → Layout)
    (src : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p))))
    (fit : ∀ p, eligible (b p) true (count (l p))=true) : UniformReduction P (problem kind) where
  map p := target kind (l p)
  factor p := factor (b p) (count (l p))
  positive p := Nat.lt_trans (by decide) (divisor_gt_one _ _ (fit p))
  witnesses p := ((((src p).product (WitnessEquiv.refl _)).trans
    (WitnessEquiv.finProduct _ _ (Nat.lt_trans (by decide) (divisor_gt_one _ _ (fit p))))).trans
    ((WitnessEquiv.finCast (eq_of_beq (Bool.and_eq_true_iff.mp (fit p)).2)).trans (code kind (l p)))).symm

end NPFormal.SubsetEdgeFrontier
