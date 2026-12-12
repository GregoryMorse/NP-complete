import PinnedThresholdCounts
import RankedSubsetOrder
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SparseThresholdCounts
open BitThresholdRank (tail tail_count)
open VertexSubsets (card)
open SubsetDuality (Instance)
open SubsetRows (conflicts source_characterization edgeCondition)
open SubsetCountBounds (truth models)
open CountCubes

abbrev Edge (n : Nat) := Fin n × Fin n

def bad {n : Nat} (e : Edge n) (w : Fin n → Bool) : Bool := w e.1 && w e.2
def lower {n : Nat} (k : Nat) (w : Fin n → Bool) : Bool := decide (k≤card w)
def endpoints {n : Nat} (e : Edge n) : List (Fin n) := [e.1,e.2]

def joined {n : Nat} (e f : Edge n) : List (Fin n) :=
  endpoints e ++ (endpoints f).filter (fun v => !(endpoints e).contains v)

theorem joined_mem {n : Nat} (e f : Edge n) (v : Fin n) :
    v∈joined e f ↔ v∈endpoints e ∨ v∈endpoints f := by
  by_cases seen : v∈endpoints e <;> simp [joined,List.contains_iff_mem,seen]

theorem joined_unique {n : Nat} (e f : Edge n) (he : e.1≠e.2) (hf : f.1≠f.2) :
    (joined e f).Nodup := by
  have first : (endpoints e).Nodup := by simp [endpoints,he]
  have second : (endpoints f).Nodup := by simp [endpoints,hf]
  refine List.nodup_append.mpr ⟨first,second.filter _,fun v hv w hw ne => ?_⟩
  subst w
  simpa [List.contains_iff_mem,hv] using (List.mem_filter.mp hw).2

theorem joined_length {n : Nat} (e f : Edge n) (he : e.1.val<e.2.val) (hf : f.1.val<f.2.val) (ne : e≠f) :
    (joined e f).length=3 ∨ (joined e f).length=4 := by
  let rest := (endpoints f).filter (fun v => !(endpoints e).contains v)
  have le : rest.length≤2 := List.length_filter_le _ (endpoints f)
  have nonempty : rest≠[] := by
    intro empty
    have included : ∀ v∈endpoints f,v∈endpoints e := by
      intro v there
      have no := List.filter_eq_nil_iff.mp empty v there
      simpa [List.contains_iff_mem] using no
    have a := included f.1 (by simp [endpoints])
    have b := included f.2 (by simp [endpoints])
    simp [endpoints] at a b
    rcases a with a | a <;> rcases b with b | b
    · rw [a,b] at hf
      omega
    · exact ne (Prod.ext a.symm b.symm)
    · rw [a,b] at hf
      omega
    · rw [a,b] at hf
      omega
  have pos : 0<rest.length := List.length_pos_iff.mpr nonempty
  change ((endpoints e)++rest).length=3 ∨ ((endpoints e)++rest).length=4
  rw [List.length_append]
  change 2+rest.length=3 ∨ 2+rest.length=4
  omega

def indicator {n : Nat} (vertices : List (Fin n)) (v : Fin n) : Bool := decide (v∈vertices)

theorem indicator_card {n : Nat} (vs : List (Fin n)) (distinct : vs.Nodup) :
    card (indicator vs)=vs.length := by
  let present := (List.finRange n).filter (indicator vs)
  have same : present.Perm vs := (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) distinct).mpr
    (fun j => by simp [present,indicator])
  exact same.length_eq

theorem pinned_iff {n : Nat} (vs : List (Fin n)) (k : Nat) (w : Fin n → Bool) :
    PinnedThresholdCounts.accepted (indicator vs) k w=(lower k w && vs.all w) := by
  apply Bool.eq_iff_iff.mpr
  have agree : agrees (PinnedThresholdCounts.pins (indicator vs)) w=true ↔ ∀ i∈vs,w i=true := by
    simp only [agrees,List.all_eq_true, List.mem_finRange,forall_const]
    constructor
    · intro yes i take
      have hit := yes i
      simpa [PinnedThresholdCounts.pins,indicator,take,matchBit] using hit
    · intro yes i
      by_cases take : i∈vs
      · simp [PinnedThresholdCounts.pins,indicator,take,matchBit,yes i take]
      · simp [PinnedThresholdCounts.pins,indicator,take,matchBit]
  simp only [PinnedThresholdCounts.accepted,Bool.and_eq_true,agree,List.all_eq_true,lower,decide_eq_true_eq]
  exact and_comm

theorem list_count {n : Nat} (vs : List (Fin n)) (distinct : vs.Nodup) (k : Nat) :
    count (fun w => lower k w && vs.all w)=tail (n-vs.length) (k-vs.length) := by
  rw [← funext (pinned_iff vs k),PinnedThresholdCounts.pinned_count,indicator_card vs distinct]

theorem pair_count {n : Nat} (e : Edge n) (ne : e.1≠e.2) (k : Nat) :
    count (fun w => lower k w && bad e w)=tail (n-2) (k-2) := by
  have h := list_count (endpoints e) (by simp [endpoints,ne]) k
  simpa [endpoints,bad] using h

theorem joint_count {n : Nat} (e f : Edge n) (he : e.1≠e.2) (hf : f.1≠f.2) (k : Nat) :
    count (fun w => lower k w && (bad e w && bad f w))=
      tail (n-(joined e f).length) (k-(joined e f).length) := by
  have test : ∀ w : Fin n → Bool, (joined e f).all w= (bad e w && bad f w) := by
    intro w
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,joined_mem,bad,Bool.and_eq_true]
    constructor
    · intro h
      exact ⟨⟨h _ (Or.inl (by simp [endpoints])),h _ (Or.inl (by simp [endpoints]))⟩,
        ⟨h _ (Or.inr (by simp [endpoints])),h _ (Or.inr (by simp [endpoints]))⟩⟩
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ i (first|last)
      · simp [endpoints] at first
        exact first.elim (fun h => h.symm ▸ a) (fun h => h.symm ▸ b)
      · simp [endpoints] at last
        exact last.elim (fun h => h.symm ▸ c) (fun h => h.symm ▸ d)
  simpa only [test] using list_count (joined e f) (joined_unique e f he hf) k

theorem inclusion_two {n : Nat} (a p q : (Fin n → Bool) → Bool) :
    count (fun w => a w && (!p w && !q w)) + count (fun w => a w && p w) + count (fun w => a w && q w)=
      count a+count (fun w => a w && (p w && q w)) := by
  unfold count
  have identity (xs : List (Fin n → Bool)) :
      (xs.filter (fun w => a w && (!p w && !q w))).length +
        (xs.filter (fun w => a w && p w)).length+(xs.filter (fun w => a w && q w)).length=
        (xs.filter a).length+(xs.filter (fun w => a w && (p w && q w))).length := by
    induction xs with
    | nil => simp
    | cons w ws ih =>
      cases ha : a w <;> cases hp : p w <;> cases hq : q w <;> simp [ha,hp,hq] at * <;> omega
  exact identity _

theorem independent_semantics (p : Instance) (w : Fin p.graph.n → Bool) :
    truth .independent p w=
      (lower p.bound.toNat w && !(conflicts .independent p).any (fun e => bad e w)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [truth,decide_eq_true_eq,Bool.and_eq_true,lower,Int.toNat_le]
  rw [source_characterization]
  change ((p.bound≤(card w : Int) ∧ edgeCondition .independent p w) ↔ _)
  apply and_congr_right'
  simp only [Bool.not_eq_true',List.any_eq_false,edgeCondition,bad,Bool.and_eq_true,
    SubsetRows.pairCondition,SubsetDuality.isCover,Bool.false_eq_true,ite_false]

theorem no_edge (p : Instance) (h : conflicts .independent p=[]) :
    models .independent p=tail p.graph.n p.bound.toNat := by
  unfold models
  rw [show truth .independent p=lower p.bound.toNat from funext (fun w => by
    simp [independent_semantics,h])]
  exact tail_count _ _

theorem one_edge (p : Instance) (e : Edge p.graph.n) (edges : conflicts .independent p=[e])
    (ordered : e.1≠e.2) :
    models .independent p + tail (p.graph.n-2) (p.bound.toNat-2) = tail p.graph.n p.bound.toNat := by
  have opt := inclusion_two (lower p.bound.toNat) (bad e) (fun _ => false)
  have yes : truth .independent p=(fun w => lower p.bound.toNat w && !bad e w) := by
    funext w
    simp [independent_semantics,edges]
  unfold models
  simp only [Bool.not_false,Bool.and_true,Bool.and_false,count_false,Nat.add_zero] at opt
  rw [← yes,pair_count e ordered] at opt
  exact opt.trans (tail_count _ _)

theorem two_edges (p : Instance) (e f : Edge p.graph.n) (edges : conflicts .independent p=[e,f])
    (first : e.1≠e.2) (second : f.1≠f.2) :
    models .independent p+2*tail (p.graph.n-2) (p.bound.toNat-2)=
      tail p.graph.n p.bound.toNat+tail (p.graph.n-(joined e f).length) (p.bound.toNat-(joined e f).length) := by
  have calcCount := inclusion_two (lower p.bound.toNat) (bad e) (bad f)
  have yes : truth .independent p=(fun w => lower p.bound.toNat w && (!bad e w && !bad f w)) := by
    funext w
    rw [independent_semantics,edges]
    cases first : bad e w <;> cases second : bad f w <;> simp [first,second]
  rw [← yes,pair_count e first,pair_count f second,joint_count e f first second,
    show count (lower p.bound.toNat)=tail p.graph.n p.bound.toNat from tail_count _ _] at calcCount
  unfold models
  omega

def spectra (n k : Nat) : Nat → List Nat
  | 0 => [tail n k]
  | 1 => [tail n k-tail (n-2) (k-2)]
  | 2 => [tail n k+tail (n-3) (k-3)-2*tail (n-2) (k-2),
    tail n k+tail (n-4) (k-4)-2*tail (n-2) (k-2)]
  | _+3 => []

theorem sparse_spectrum (p : Instance) (small : (conflicts .independent p).length≤2) :
    models .independent p∈spectra p.graph.n p.bound.toNat (conflicts .independent p).length := by
  have ordered (e : Edge p.graph.n) (seen : e∈conflicts .independent p) : e.1.val<e.2.val :=
    ((ThreeColorExtension.mem_edges p.graph e.1 e.2).mp seen).1
  have noDup : (conflicts .independent p).Nodup := ThreeColorExtension.edges_unique p.graph
  generalize edges : conflicts .independent p=es at small ⊢
  cases es with
  | nil => simp [spectra,no_edge p edges]
  | cons e rest =>
    have before := ordered e (by simp [edges])
    have distinct : e.1≠e.2 := fun same => (Nat.lt_irrefl _) (by simpa only [same] using before)
    cases rest with
    | nil =>
      have eq := one_edge p e edges distinct
      simp only [List.length_cons,List.length_nil,spectra,List.mem_singleton]
      omega
    | cons f rest =>
      cases rest with
      | nil =>
        have back := ordered f (by simp [edges])
        have diff : f.1≠f.2 := fun same => (Nat.lt_irrefl _) (by simpa only [same] using back)
        rw [edges] at noDup
        have different : e≠f := fun same => (List.nodup_cons.mp noDup).1 (by simp [same])
        have eq := two_edges p e f edges distinct diff
        simp [spectra]
        rcases joined_length e f before back different with h | h <;> rw [h] at eq
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      | cons h ts =>
        simp at small

theorem dual_models (kind : SubsetDuality.Kind) (p : Instance) :
    models kind p=models .independent (SubsetDuality.output kind .independent p) := by
  classical
  let dest := SubsetDuality.output kind .independent p
  let e : WitnessEquiv (Solutions (SubsetDuality.problem kind) p)
      (Solutions (SubsetDuality.problem .independent) dest) :=
    (SubsetDuality.reduction kind .independent).witnesses p
  letI : BEq (Solutions (SubsetDuality.problem .independent) dest) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Solutions (SubsetDuality.problem .independent) dest) :=
    {eq_of_beq := of_decide_eq_true,rfl := of_decide_eq_self_eq_true _}
  have forward := SubsetCountBounds.equivalent_count kind p e (SubsetCountBounds.enumeration .independent dest)
  have same := SubsetCountBounds.equivalent_count .independent dest
    (WitnessEquiv.refl _) (SubsetCountBounds.enumeration .independent dest)
  exact forward.trans same.symm

theorem comparison_envelope (kind : SubsetDuality.Kind) (p : Instance) (b : Nat)
    (many : RankedFifteenBounds.amount b≤models kind p) :
    (b+5≤p.graph.n ∧ 3≤(conflicts kind p).length) ∨
      ((conflicts kind p).length≤2 ∧
        models kind p∈spectra p.graph.n (RankedSubsetOrder.minimumThreshold kind p) (conflicts kind p).length) := by
  by_cases small : (conflicts kind p).length≤2
  · apply Or.inr
    refine ⟨small,?_⟩
    have same := dual_models kind p
    cases kind <;> exact same.symm ▸ sparse_spectrum _ small
  · apply Or.inl
    have floor := SubsetCountBounds.order_floor kind p b many
    by_cases boundary : p.graph.n=b+4
    · have none := SubsetCountBounds.thin_boundary kind p b many boundary
      rw [none,List.length_nil] at small
      exact (small (by decide)).elim
    · omega

end NPFormal.SparseThresholdCounts
