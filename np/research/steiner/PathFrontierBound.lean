import SteinerFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PathFrontierBound
open WeightedSteiner
open OrderedEdgeConnectivity (Edge adjacent)
open FiniteRegions (card indicator mass)

def line {n : Nat} (u v : Fin n) : Bool :=
  decide (u.val+1=v.val ∨ v.val+1=u.val)

theorem line_rounds {n : Nat} (positive : 0<n) (k : Nat) (v : Fin n) :
    BoundedFrontier.rounds line ⟨0,positive⟩ k v=true ↔ v.val≤k := by
  let r : Fin n := ⟨0,positive⟩
  induction k generalizing v with
  | zero =>
    change (v==r)=true ↔ v.val≤0
    rw [beq_iff_eq]
    exact ⟨fun h => h ▸ Nat.le_refl _,fun h => Fin.ext (Nat.eq_zero_of_le_zero h)⟩
  | succ k ih =>
    change BoundedFrontier.step line r (BoundedFrontier.rounds line r k) v=true ↔ _
    constructor
    · intro reach
      by_cases thisRoot : v=r
      · subst v
        exact Nat.zero_le _
      simp only [BoundedFrontier.step,ite_eq_right thisRoot,Bool.or_eq_true,List.any_eq_true,
        Bool.and_eq_true,line,decide_eq_true_eq] at reach
      rcases reach with old | ⟨u,_,_,edge,seen⟩
      · have before := (ih v).mp old
        omega
      · have before := (ih u).mp seen
        omega
    · intro close
      by_cases before : v.val≤k
      · exact BoundedFrontier.step_keeps _ _ _ _ ((ih v).mpr before)
      · let u : Fin n := ⟨k,by have := v.isLt; omega⟩
        have edge : line v u=true := decide_eq_true (Or.inr (by change k+1=v.val; omega))
        exact BoundedFrontier.step_adds _ _ _ edge ((ih u).mpr (Nat.le_refl _))

def segment {n : Nat} (i : Fin n) : Edge (n+1) :=
  (⟨i.val,by have := i.isLt; omega⟩,⟨i.val+1,by have := i.isLt; omega⟩)

def track (n : Nat) : Instance where
  n := n+1
  edges := (List.finRange n).map segment
  forward e mem := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    change i.val<i.val+1
    omega
  simple := (List.nodup_finRange n).map segment (fun i j ne eq =>
    ne (Fin.ext (congrArg (fun e => e.1.val) eq)))
  terminal _ := true
  weight _ := 0
  budget := 0
  weightBits := 1
  budgetBits := 1
  weightPositive := by decide
  budgetPositive := by decide
  weightsFit _ := by decide
  budgetFits := by decide

def full (n : Nat) : Bits (track n) := fun _ => true

theorem all_edges (n : Nat) : selected (track n) (full n)=(track n).edges := by
  have filtered : (List.finRange (track n).edges.length).filter (full n)=List.finRange (track n).edges.length :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [selected,filtered]
  rw [List.finRange,List.map_ofFn]
  exact List.ofFn_getElem

theorem selected_line (n : Nat) : adjacent (selected (track n) (full n))=line := by
  rw [all_edges]
  funext u v
  apply Bool.eq_iff_iff.mpr
  have ordered (a b : Fin (n+1)) : (a,b)∈(track n).edges ↔ a.val+1=b.val := by
    change (a,b)∈(List.finRange n).map segment ↔ _
    constructor
    · intro mem
      obtain ⟨i,_,same⟩ := List.mem_map.mp mem
      have ha := congrArg (fun e => e.1.val) same
      have hb := congrArg (fun e => e.2.val) same
      change i.val=a.val at ha
      change i.val+1=b.val at hb
      omega
    · intro eq
      let i : Fin n := ⟨a.val,by have := b.isLt; omega⟩
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,Prod.ext (Fin.ext rfl) (Fin.ext eq)⟩
  change (((track n).edges.contains (u,v) || (track n).edges.contains (v,u))=true) ↔ _
  simp only [Bool.or_eq_true,List.contains_iff_mem,line,decide_eq_true_eq]
  exact or_congr (ordered u v) (ordered v u)

theorem active_all (n : Nat) (u : Fin (track n).n) :
    active (track n) (full n) u=true := rfl

theorem root_zero (n : Nat) : SteinerFrontier.root (track n) (full n)=some ⟨0,by change 0<n+1; omega⟩ := by
  change (List.finRange (n+1)).find? (fun _ => true)=some (⟨0,by omega⟩ : Fin (n+1))
  rw [List.finRange_succ]
  rfl

theorem exact_at (n k : Nat) (u : Fin (track n).n) :
    SteinerFrontier.rounds (track n) (full n) k u=true ↔ u.val≤k := by
  rw [SteinerFrontier.rounds_single _ _ _ (root_zero n),selected_line n]
  exact line_rounds (by change 0<n+1; omega) k u

theorem path_is_valid (n : Nat) : accepts (track n) (full n) := by
  apply (shape _ _).mpr
  refine ⟨(SteinerFrontier.reaches_active _ _).mp (fun u _ => ?_),?_,?_⟩
  · exact (exact_at n n u).mpr (by have bound := u.isLt; change u.val<n+1 at bound; omega)
  · have fullSize : activeCount (track n) (full n)=n+1 :=
      (FiniteRegions.full _ _ (fun u _ => active_all n u)).trans List.length_finRange
    rw [all_edges,fullSize]
    have arcs : (track n).edges.length=n := by simp [track]
    have someVertex : someActive (track n) (full n)=true := List.any_eq_true.mpr
      ⟨⟨0,by change 0<n+1; omega⟩,List.mem_finRange _,rfl⟩
    rw [arcs,someVertex]
    rfl
  · simp [cost,track,mass,List.map_const',List.sum_replicate_nat]

/-- In the retained sparse frontier class, every uniform depth bound must
    allow n-1 rounds at order n. The witness is a path with the root at one end. -/
theorem path_minimum (n k : Nat) :
    (∀ v,active (track n) (full n) v=true → SteinerFrontier.rounds (track n) (full n) k v=true) ↔ n≤k := by
  refine ⟨fun h => ?_,fun enough v _ => (exact_at n k v).mpr ?_⟩
  · let far : Fin (track n).n := ⟨n,by change n<n+1; omega⟩
    exact (exact_at n k far).mp (h far (active_all n far))
  · have bound := v.isLt
    change v.val<n+1 at bound
    omega

end NPFormal.PathFrontierBound
