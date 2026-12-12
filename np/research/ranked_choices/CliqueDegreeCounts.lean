import CliqueIndexed
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CliqueDegreeCounts
open GraphComplements (edgeCount)
open SubsetCountBounds (models truth truth_iff)
open VertexSubsets (card clique)
open CountCubes (count)
open FiniteGraphCounts (Arc arcEnumeration arcEnumeration_length doubled)

def adjacent (g : SymmetricGraphs.Instance) (v u : Fin g.n) : Bool :=
  (v != u) && g.adjacent v u

theorem adjacent_iff (g : SymmetricGraphs.Instance) (v u : Fin g.n) :
    adjacent g v u=true ↔ v≠u ∧ g.adjacent v u=true := by simp [adjacent]

def neighbors (g : SymmetricGraphs.Instance) (v : Fin g.n) :=
  (List.finRange g.n).filter (adjacent g v)

abbrev degree (g : SymmetricGraphs.Instance) (v : Fin g.n) : Nat := (neighbors g v).length
abbrev Neighbor (g : SymmetricGraphs.Instance) (v : Fin g.n) := {u : Fin g.n // adjacent g v u=true}

theorem degree_sum (g : SymmetricGraphs.Instance) :
    FiniteRegions.mass (List.finRange g.n) (degree g)=2*edgeCount g := by
  have eq := doubled g.adjacent g.symmetric
  change (HamiltonianBounds.arcs g.adjacent).length=edgeCount g*2 at eq
  rw [HamiltonianBounds.arcs,List.length_flatMap] at eq
  change ((List.finRange g.n).map
    (fun a => ((List.finRange g.n).filter (fun b => a != b && g.adjacent a b)).length)).sum
      =2*edgeCount g
  simpa only [List.length_map,Nat.mul_comm] using eq

theorem live_iff_positive (g : SymmetricGraphs.Instance) (v : Fin g.n) :
    CliqueSupport.live g v=true ↔ 0<degree g v := by
  constructor
  · intro live
    rcases List.mem_flatMap.mp (List.contains_iff_mem.mp live) with ⟨⟨a,b⟩,edge,seen⟩
    obtain ⟨lt,ab⟩ := (ThreeColorExtension.mem_edges _ _ _).mp edge
    have neq : a≠b := fun same => Nat.lt_irrefl _ (by simpa only [same] using lt)
    rw [List.mem_cons,List.mem_singleton] at seen
    rcases seen with rfl | rfl
    · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange b,(adjacent_iff g _ _).mpr ⟨neq,ab⟩⟩)
    · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange a,
        (adjacent_iff g _ _).mpr ⟨neq.symm,(g.symmetric _ _).trans ab⟩⟩)
  · intro pos
    obtain ⟨u,seen⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
    obtain ⟨ne,edge⟩ := (adjacent_iff _ _ _).mp (List.mem_filter.mp seen).2
    exact CliqueSupport.endpoint_live g v u ne edge

def support (g : SymmetricGraphs.Instance) := (List.finRange g.n).filter (CliqueSupport.live g)

theorem degree_add_one (g : SymmetricGraphs.Instance) (v : Fin g.n)
    (live : CliqueSupport.live g v=true) : degree g v+1≤(support g).length := by
  have distinct : (v::neighbors g v).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,(List.nodup_finRange _).filter _⟩
    intro self
    exact ((adjacent_iff _ _ _).mp (List.mem_filter.mp self).2).1 rfl
  apply List.Nodup.length_le_of_subset distinct
  intro u seen
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange _,?_⟩
  rcases List.mem_cons.mp seen with rfl | mem
  · exact live
  · have ⟨ne,edge⟩ := (adjacent_iff _ _ _).mp (List.mem_filter.mp mem).2
    exact CliqueSupport.endpoint_live g _ _ ne.symm ((g.symmetric _ _).trans edge)

theorem support_mass (g : SymmetricGraphs.Instance) :
    FiniteRegions.mass (support g) (degree g)=2*edgeCount g := by
  rw [← degree_sum]
  unfold support FiniteRegions.mass
  generalize List.finRange g.n=xs
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    cases h : CliqueSupport.live g u
    · have zero : degree g u=0 := by
        by_cases zero : degree g u=0
        · exact zero
        · have yes := (live_iff_positive g u).mpr (Nat.pos_of_ne_zero zero)
          rw [h] at yes
          cases yes
      simp [h,ih,zero]
    · simp [h,ih]

theorem min_degree (g : SymmetricGraphs.Instance) (m : 0<edgeCount g) :
    ∃ v : Fin g.n, 0<degree g v ∧
      (∀ u∈support g, degree g v≤degree g u) ∧ degree g v*(degree g v+1)≤2*edgeCount g := by
  let ds := (support g).map (degree g)
  have nonempty : ds≠[] := by
    intro empty
    have eq := support_mass g
    change ds.sum=2*edgeCount g at eq
    rw [empty,List.sum_nil] at eq
    omega
  obtain ⟨d,h⟩ : ∃ d,ds.min?=some d := by
    cases eq : ds.min? with
    | none => exact (nonempty (List.min?_eq_none_iff.mp eq)).elim
    | some d => exact ⟨d,rfl⟩
  obtain ⟨v,hv,same⟩ := List.mem_map.mp (List.min?_mem h)
  have live := (List.mem_filter.mp hv).2
  have least (u : Fin g.n) (here : u∈support g) : d≤degree g u :=
    (List.min?_eq_some_iff.mp h).2 _ (List.mem_map.mpr ⟨u,here,rfl⟩)
  have sum : d*(support g).length≤2*edgeCount g := by
    have lower := List.mul_length_le_sum_of_min?_eq_some_nat h
    rw [show ds.length=(support g).length by simp [ds]] at lower
    change d*(support g).length≤FiniteRegions.mass (support g) (degree g) at lower
    rwa [support_mass] at lower
  refine ⟨v,(live_iff_positive g v).mp live,fun u hu => same ▸ least u hu,?_⟩
  rw [same]
  exact Nat.le_trans (Nat.mul_le_mul_left d (same ▸ degree_add_one g v live)) sum

def detach (g : SymmetricGraphs.Instance) (v : Fin g.n) : SymmetricGraphs.Instance where
  n := g.n
  adjacent a b := if a=v ∨ b=v then false else g.adjacent a b
  symmetric a b := by
    by_cases h : a=v <;> by_cases j : b=v <;> simp [h,j,g.symmetric a b]

theorem detach_adjacent (g : SymmetricGraphs.Instance) (v a b : Fin g.n) :
    (detach g v).adjacent a b=true ↔ a≠v ∧ b≠v ∧ g.adjacent a b=true := by
  by_cases h : a=v <;> by_cases j : b=v <;> simp [detach,h,j]

def neighborEnum (g : SymmetricGraphs.Instance) (v : Fin g.n) : Enumeration (Neighbor g v) :=
  FiniteModels.filterEnumeration (finEnumeration g.n) (adjacent g v)

def arcSplit (g : SymmetricGraphs.Instance) (v : Fin g.n) :
    WitnessEquiv (Arc g.adjacent) (Sum (Arc (detach g v).adjacent) (Neighbor g v × Bool)) where
  encode e := by
    if h : e.val.1=v then
      exact .inr (⟨e.val.2,(adjacent_iff _ _ _).mpr ⟨h ▸ e.property.1,h ▸ e.property.2⟩⟩,false)
    else if j : e.val.2=v then
      exact .inr (⟨e.val.1,(adjacent_iff _ _ _).mpr ⟨Ne.symm h,(g.symmetric _ _).trans (j ▸ e.property.2)⟩⟩,true)
    else
      exact .inl ⟨e.val,e.property.1,(detach_adjacent _ _ _ _).mpr ⟨h,j,e.property.2⟩⟩
  decode s :=
    match s with
    | .inl e => ⟨e.val,e.property.1,((detach_adjacent _ _ _ _).mp e.property.2).2.2⟩
    | .inr (u,false) => ⟨(v,u.val),(adjacent_iff _ _ _).mp u.property⟩
    | .inr (u,true) => ⟨(u.val,v),((adjacent_iff _ _ _).mp u.property).1.symm,
        (g.symmetric _ _).trans ((adjacent_iff _ _ _).mp u.property).2⟩
  decode_encode e := by
    by_cases h : e.val.1=v
    · rw [dite_eq_left h]
      exact Subtype.ext (Prod.ext h.symm rfl)
    · rw [dite_eq_right h]
      by_cases j : e.val.2=v
      · rw [dite_eq_left j]
        exact Subtype.ext (Prod.ext rfl j.symm)
      · rw [dite_eq_right j]
        rfl
  encode_decode s := by
    cases s with
    | inl a =>
      have h := (detach_adjacent _ _ _ _).mp a.property.2
      simp only [dite_eq_right h.1,dite_eq_right h.2.1] <;> rfl
    | inr e =>
      obtain ⟨u,dir⟩ := e
      have h := ((adjacent_iff _ _ _).mp u.property).1
      cases dir <;> simp [Ne.symm h]

theorem edges_detach (g : SymmetricGraphs.Instance) (v : Fin g.n) :
    edgeCount g=edgeCount (detach g v)+degree g v := by
  classical
  let A := Sum (Arc (detach g v).adjacent) (Neighbor g v × Bool)
  letI : BEq A := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq A := {eq_of_beq := of_decide_eq_true,rfl := of_decide_eq_self_eq_true _}
  have eq := witness_count_eq (arcSplit g v) (arcEnumeration g.adjacent)
    ((arcEnumeration (detach g v).adjacent).sum ((neighborEnum g v).product BooleanGadgets.boolEnumeration))
  simp only [Enumeration.sum_length,Enumeration.product_length,arcEnumeration_length,neighborEnum,
    FiniteModels.filterEnumeration_length,finEnumeration,doubled _ g.symmetric,doubled _ (detach g v).symmetric,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil] at eq
  change edgeCount g*2=edgeCount (detach g v)*2+degree g v*2 at eq
  omega

abbrev total (g : SymmetricGraphs.Instance) := models .clique ⟨g,2⟩

def withVertex (g : SymmetricGraphs.Instance) (v : Fin g.n) (w : Fin g.n → Bool) : Bool :=
  truth .clique ⟨g,2⟩ w && w v

theorem without_vertex (g : SymmetricGraphs.Instance) (v : Fin g.n) (w : Fin g.n → Bool) :
    truth .clique ⟨detach g v,2⟩ w=(truth .clique ⟨g,2⟩ w && !w v) := by
  apply Bool.eq_iff_iff.mpr
  rw [truth_iff .clique ⟨detach g v,2⟩ w,Bool.and_eq_true_iff,truth_iff .clique ⟨g,2⟩ w]
  change ((2 : Int)≤(card w : Int) ∧ clique (detach g v) w) ↔
    ((2 : Int)≤(card w : Int) ∧ clique g w) ∧ (!w v)=true
  constructor
  · rintro ⟨size,proper⟩
    refine ⟨⟨size,fun a b ne x y => ((detach_adjacent _ _ _ _).mp (proper a b ne x y)).2.2⟩,?_⟩
    cases picked : w v
    · rfl
    · obtain ⟨u,ne,yes⟩ := CliqueSupport.other_selected w (by omega) v
      have impossible := (detach_adjacent _ _ _ _).mp (proper v u ne picked yes)
      exact (impossible.1 rfl).elim
  · rintro ⟨⟨size,proper⟩,skip⟩
    have absent : w v=false := by simpa only [Bool.not_eq_true'] using skip
    refine ⟨size,fun a b ne x y => (detach_adjacent _ _ _ _).mpr ⟨?_,?_,proper a b ne x y⟩⟩
    · intro same
      simp [same,absent] at x
    · intro same
      simp [same,absent] at y

theorem count_detach (g : SymmetricGraphs.Instance) (v : Fin g.n) :
    total g=total (detach g v)+count (withVertex g v) := by
  have eq := CanonicalColumns.filter_partition_length (fun w : Fin g.n → Bool => w v)
    ((CanonicalColumns.columns g.n).values.filter (truth .clique ⟨g,2⟩))
  simp only [List.filter_filter] at eq
  rw [show (fun w : Fin g.n → Bool => !w v && truth .clique ⟨g,2⟩ w)=truth .clique ⟨detach g v,2⟩
    from funext (fun w => (Bool.and_comm _ _).trans (without_vertex g v w).symm)] at eq
  rw [show (fun w : Fin g.n → Bool => w v && truth .clique ⟨g,2⟩ w)=withVertex g v
    from funext (fun _ => Bool.and_comm _ _)] at eq
  change count (withVertex g v)+total (detach g v)=total g at eq
  omega

def pins (g : SymmetricGraphs.Instance) (v u : Fin g.n) : Option Bool :=
  if u=v then some true else if adjacent g v u then none else some false

theorem pin_free (g : SymmetricGraphs.Instance) (v : Fin g.n) : CountCubes.free (pins g v)=degree g v := by
  change ((List.finRange _).filter (fun u => (pins g v u).isNone)).length=
    ((List.finRange _).filter (adjacent g v)).length
  congr 1
  apply List.filter_congr
  intro u _
  by_cases eq : u=v
  · subst u
    simp [pins,adjacent]
  · cases h : adjacent g v u <;> simp [pins,eq,h]

theorem pinned_singleton (g : SymmetricGraphs.Instance) (v : Fin g.n) :
    CountCubes.agrees (pins g v) (CliqueIndexed.atom (some v))=true := by
  simp only [CountCubes.agrees,List.all_eq_true,List.mem_finRange,forall_const]
  intro u
  by_cases same : u=v
  · subst u
    simp [pins,CountCubes.matchBit,CliqueIndexed.atom]
  · cases seen : adjacent g v u <;> simp [pins,same,seen,CountCubes.matchBit,CliqueIndexed.atom]

theorem count_with_lt (g : SymmetricGraphs.Instance) (v : Fin g.n) :
    count (withVertex g v)<2^degree g v := by
  let fitted := CountCubes.agrees (pins g v)
  let one : Fin g.n → Bool := CliqueIndexed.atom (some v)
  have fit (w : Fin g.n → Bool) (ok : withVertex g v w=true) : fitted w=true := by
    obtain ⟨valid,pick⟩ := Bool.and_eq_true_iff.mp ok
    have proper := ((truth_iff _ _ _).mp valid).2
    simp only [fitted,CountCubes.agrees,List.all_eq_true,List.mem_finRange,forall_const]
    intro u
    by_cases same : u=v
    · subst u
      simp [pins,CountCubes.matchBit,pick]
    · cases seen : adjacent g v u
      · have absent : w u=false := by
          apply Bool.eq_false_of_ne_true
          intro both
          have yes := (adjacent_iff _ _ _).mpr ⟨Ne.symm same,proper v u (Ne.symm same) pick both⟩
          rw [seen] at yes
          cases yes
        simp [pins,same,seen,CountCubes.matchBit,absent]
      · simp [pins,same,seen,CountCubes.matchBit]
  have singleton_fits : fitted one=true := pinned_singleton g v
  have singleton_bad : withVertex g v one≠true := by
    intro yes
    have many : (2 : Int)≤(card one : Int) := ((truth_iff _ _ _).mp (Bool.and_eq_true_iff.mp yes).1).1
    have single : card one=1 := CliqueIndexed.atom_card _
    omega
  let xs := (CanonicalColumns.columns g.n).values
  have distinct : (one::xs.filter (withVertex g v)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun seen => singleton_bad (List.mem_filter.mp seen).2,?_⟩
    exact (CanonicalColumns.columns g.n).nodup.filter _
  have inside : (one::xs.filter (withVertex g v)) ⊆ xs.filter fitted := by
    intro w seen
    rcases List.mem_cons.mp seen with same | member
    · subst w
      exact List.mem_filter.mpr ⟨(CanonicalColumns.columns _).complete _,singleton_fits⟩
    · exact List.mem_filter.mpr ⟨(List.mem_filter.mp member).1,fit w (List.mem_filter.mp member).2⟩
  have lt := distinct.length_le_of_subset inside
  change count (withVertex g v)+1≤count fitted at lt
  rw [show count fitted=2^degree g v from (CountCubes.count_agrees _ _).trans (by rw [pin_free])] at lt
  omega

theorem pinned_choices (g : SymmetricGraphs.Instance) (v : Fin g.n) (w : Fin g.n → Bool)
    (yes : CountCubes.agrees (pins g v) w=true) :
    w v=true ∧ ∀ u,u≠v → w u=true → adjacent g v u=true := by
  simp only [CountCubes.agrees,List.all_eq_true,List.mem_finRange,forall_const] at yes
  refine ⟨by simpa [pins,CountCubes.matchBit] using yes v,?_⟩
  intro u ne chosen
  cases h : adjacent g v u
  · have forbidden := yes u
    simp [pins,ne,h,chosen,CountCubes.matchBit] at forbidden
  · rfl

theorem small_singleton {n : Nat} (w : Fin n → Bool) (v : Fin n)
    (picked : w v=true) (small : card w<2) : w=CliqueIndexed.atom (some v) := by
  funext u
  by_cases eq : u=v
  · simp [eq,CliqueIndexed.atom,picked]
  · have rest : w u=false := by
      apply Bool.eq_false_of_ne_true
      intro yes
      have size := CliqueLowThreshold.selected_pair w u v eq yes picked
      omega
    simp [rest,CliqueIndexed.atom,eq]

theorem complete_neighbors (g : SymmetricGraphs.Instance) (v : Fin g.n)
    (complete : ∀ a b, adjacent g v a=true → adjacent g v b=true → a≠b → g.adjacent a b=true) :
    count (withVertex g v)+1=2^degree g v := by
  let base := (CanonicalColumns.columns g.n).values
  let one := CliqueIndexed.atom (some v)
  let fitted := CountCubes.agrees (pins g v)
  have inside : base.filter fitted ⊆ one::base.filter (withVertex g v) := by
    intro w seen
    have ⟨member,agrees⟩ := List.mem_filter.mp seen
    have ⟨pick,others⟩ := pinned_choices g v w agrees
    apply List.mem_cons.mpr
    by_cases small : card w<2
    · exact Or.inl (small_singleton w v pick small)
    · apply Or.inr
      refine List.mem_filter.mpr ⟨member,Bool.and_eq_true_iff.mpr ⟨?_,pick⟩⟩
      apply (truth_iff .clique ⟨g,2⟩ w).mpr
      refine ⟨Int.ofNat_le.mpr (by omega : 2≤card w),?_⟩
      intro a b ne aa bb
      by_cases first : a=v
      · subst a
        exact ((adjacent_iff _ _ _).mp (others b (Ne.symm ne) bb)).2
      · by_cases last : b=v
        · subst b
          exact (g.symmetric _ _).trans ((adjacent_iff _ _ _).mp (others a first aa)).2
        · exact complete a b (others a first aa) (others b last bb) ne
  have lower := List.Nodup.length_le_of_subset ((CanonicalColumns.columns g.n).nodup.filter fitted) inside
  change count fitted≤count (withVertex g v)+1 at lower
  rw [show count fitted=2^degree g v from (CountCubes.count_agrees _ _).trans (by rw [pin_free])] at lower
  have upper := count_with_lt g v
  omega

theorem detach_step (g : SymmetricGraphs.Instance) (v : Fin g.n) :
    total g≤total (detach g v)+(2^degree g v-1) := by
  have lt := count_with_lt g v
  rw [count_detach g v]
  omega

theorem no_edges (g : SymmetricGraphs.Instance) (empty : edgeCount g=0) : total g=0 := by
  apply (BooleanBranches.count_zero_iff _).mpr
  intro w yes
  have ok := (truth_iff _ _ _).mp yes
  have size : 2≤card w := Int.ofNat_le.mp ok.1
  have pick : ∃ u,w u=true := by
    apply Classical.byContradiction
    intro none
    have words : w=(fun _ => false) := by
      funext i
      exact Bool.eq_false_of_ne_true (fun yes => none ⟨i,yes⟩)
    rw [words] at size
    have nil : (List.finRange g.n).filter (fun _ => false)=[] :=
      List.filter_eq_nil_iff.mpr (fun _ _ => by decide)
    change 2≤((List.finRange g.n).filter (fun _ => false)).length at size
    rw [nil] at size
    simp at size
  obtain ⟨u,hu⟩ := pick
  obtain ⟨v,ne,hv⟩ := CliqueSupport.other_selected w size u
  have deg : 0<degree g u := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨List.mem_finRange v,(adjacent_iff _ _ _).mpr ⟨ne,ok.2 u v ne hu hv⟩⟩)
  have eq := edges_detach g u
  omega

end NPFormal.CliqueDegreeCounts
