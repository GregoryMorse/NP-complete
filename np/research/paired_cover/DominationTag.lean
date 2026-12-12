import CoverCosts
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DominationTag
open DominatingCover FiniteRegions
variable {n : Nat}

def link (adj : Fin n → Fin n → Bool) : Fin (n+2) → Fin (n+2) → Bool :=
  Fin.addCases (fun i => Fin.addCases (adj i) (fun _ => false))
    (fun i => Fin.addCases (fun _ => false) (fun j => i != j))

def append (p : SubsetDuality.Instance) : SubsetDuality.Instance where
  graph := ⟨p.graph.n+2,link p.graph.adjacent,by
    intro u v
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) v <;>
      simp only [link,Fin.addCases_left,Fin.addCases_right]
    · exact p.graph.symmetric _ _
    · simp [bne,SatDomination.beq_swap i j]⟩
  bound := p.bound+1

def front (w : Fin (n+2) → Bool) (i : Fin n) := w (i.castAdd 2)
def tail (w : Fin (n+2) → Bool) (i : Fin 2) := w (i.natAdd n)
def join (x : Fin n → Bool) (d : Fin 2) : Fin (n+2) → Bool :=
  Fin.addCases x (fun i => i == d)

theorem split_count (w : Fin (n+2) → Bool) :
    VertexSubsets.card w = VertexSubsets.card (front w) + VertexSubsets.card (tail w) := by
  simp only [←SetCoverILP.chosen_card,chosen]
  rw [List.ofFn_add,List.countP_append]
  rfl

theorem cross (i : Fin n) (j : Fin 2) : i.castAdd 2 ≠ j.natAdd n := by
  intro eq
  have bad := congrArg Fin.val eq
  change i.val=n+j.val at bad
  omega

theorem dom_iff (adj : Fin n → Fin n → Bool) (w : Fin (n+2) → Bool) :
    dominates (link adj) w ↔ dominates adj (front w) ∧ ∃ d,tail w d=true := by
  have both (i j : Fin n) : closed (link adj) (i.castAdd 2) (j.castAdd 2)=closed adj i j := by
    simp only [closed,link,Fin.addCases_left]
    have eq : (i.castAdd 2 == j.castAdd 2)=(i==j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨fun h => Fin.ext (congrArg (fun q : Fin (n+2) => q.val) h),fun h => h ▸ rfl⟩
    rw [eq]
  have no (i : Fin n) (j : Fin 2) : closed (link adj) (i.castAdd 2) (j.natAdd n)=false := by
    simp only [closed,link,Fin.addCases_left,Fin.addCases_right,Bool.or_false]
    exact beq_eq_false_iff_ne.mpr (cross i j)
  constructor
  · intro h
    constructor
    · intro i
      obtain ⟨u,yes,edge⟩ := h (i.castAdd 2)
      revert yes edge
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · exact fun yes edge => ⟨j,yes,(both i j) ▸ edge⟩
      · intro _ edge
        rw [no] at edge
        contradiction
    · obtain ⟨u,yes,edge⟩ := h ((0 : Fin 2).natAdd n)
      revert yes edge
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · intro _ edge
        simp only [closed,link,Fin.addCases_left,Fin.addCases_right,Bool.or_false,beq_iff_eq] at edge
        exact (cross j 0 edge.symm).elim
      · exact fun yes _ => ⟨j,yes⟩
  · rintro ⟨old,d,yes⟩ v
    refine Fin.addCases (fun i => ?_) (fun i => ?_) v
    · obtain ⟨j,selected,near⟩ := old i
      exact ⟨j.castAdd 2,selected,(both i j).trans near⟩
    · refine ⟨d.natAdd n,yes,?_⟩
      by_cases eq : i=d
      · simp [closed,eq]
      · simp only [closed,link,Fin.addCases_right,bne,
          beq_eq_false_iff_ne.mpr eq,Bool.not_false,Bool.or_true]

theorem tight (p : CNF) (w : Fin (SatDomination.order p) → Bool)
    (dom : dominates (SatDomination.output p).graph.adjacent w) :
    p.n ≤ VertexSubsets.card w := by
  have base := mass_le (List.finRange p.n) (fun _ => 1) (SatDomination.localCount p w)
    (fun i _ => (SatDomination.full_block _ (SatDomination.free_inside p w dom i 2 (by decide))
      (SatDomination.free_inside p w dom i 3 (by decide))).1)
  simp only [mass_const,Nat.one_mul,List.length_finRange] at base
  rw [SatDomination.card_split]
  exact Nat.le_add_right_of_le base

theorem split (p : CNF) (w : Fin (SatDomination.order p+2) → Bool) :
    valid (append (SatDomination.output p)) w ↔
      valid (SatDomination.output p) (front w) ∧
      ∃ d : Fin 2,tail w=(fun i => i == d) := by
  change ((VertexSubsets.card w : Int) ≤ (p.n : Int)+1 ∧
    dominates (link (SatDomination.output p).graph.adjacent) w) ↔ _
  rw [split_count,dom_iff]
  constructor
  · rintro ⟨bound,dom,d,on⟩
    have low := tight p (front w) dom
    have pos : 0<VertexSubsets.card (tail w) :=
      List.length_pos_iff_exists_mem.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_finRange _,on⟩⟩
    have one : VertexSubsets.card (tail w)=1 := by omega
    refine ⟨⟨show (VertexSubsets.card (front w) : Int) ≤ p.n by omega,dom⟩,d,?_⟩
    funext j
    by_cases same : j=d
    · simp [same,on]
    · have off : tail w j=false := by
        apply Bool.eq_false_iff.mpr
        intro bad
        have lower : 2≤VertexSubsets.card (tail w) := by
          apply (show [j,d].Nodup by simp [same]).length_le_of_subset
          intro i mem
          apply List.mem_filter.mpr
          refine ⟨List.mem_finRange _,?_⟩
          simp at mem
          rcases mem with rfl | rfl <;> assumption
        omega
      simp [off,same]
  · rintro ⟨⟨bound,dom⟩,d,same⟩
    rw [same]
    change (VertexSubsets.card (front w) : Int) ≤ p.n at bound
    have one : VertexSubsets.card (fun i => i == d)=1 := SetPackingBridge.singleton_card _
    exact ⟨by omega,dom,d,BEq.rfl⟩

def exact : ParsimoniousReduction satProblem problem :=
  ClauseFrontier.reduction.trans SatDomination.reduction

theorem front_join (v : Fin n → Bool) (d : Fin 2) : front (join v d)=v := by
  funext i
  simp only [front,join,Fin.addCases_left]

theorem tail_join (v : Fin n → Bool) (d : Fin 2) : tail (join v d)=(fun i => i == d) := by
  funext i
  simp only [tail,join,Fin.addCases_right]

theorem bit_id : ∀ d : Fin 2,(if (0 : Fin 2)==d then (0 : Fin 2) else 1)=d := by decide

def prod (p : CNF) : WitnessEquiv (Solutions problem (append (SatDomination.output p)))
    (Solutions problem (SatDomination.output p) × Fin 2) where
  encode w :=
    let d : Fin 2 := if tail w.val 0 then 0 else 1
    (⟨front w.val,((split p w.val).mp w.property).1⟩,d)
  decode z := ⟨join z.1.val z.2,(split p _).mpr (by
    refine ⟨?_,z.2,?_⟩
    · erw [front_join]; exact z.1.property
    · exact tail_join _ _)⟩
  decode_encode w := by
    apply Subtype.ext
    obtain ⟨_,d,eq⟩ := (split p w.val).mp w.property
    change join (front w.val) (if tail w.val 0 then 0 else 1)=w.val
    rw [eq]
    rw [bit_id]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [join,Fin.addCases_left,front]
    · simp only [join,Fin.addCases_right]
      exact (congrFun eq j).symm
  encode_decode z := by
    apply Prod.ext
    · exact Subtype.ext (front_join _ _)
    · change (if tail (join z.1.val z.2) 0 then (0 : Fin 2) else 1)=z.2
      erw [tail_join,bit_id]

def strict : UniformReduction satProblem problem where
  map p := append (exact.map p)
  factor _ := 2
  positive _ := by decide
  witnesses p := (prod (ClauseFrontier.output p)).trans
    ((exact.witnesses p).symm.product (WitnessEquiv.refl _))

end NPFormal.DominationTag
