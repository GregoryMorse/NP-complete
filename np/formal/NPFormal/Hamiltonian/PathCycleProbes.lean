import NPFormal.HamiltonianVariants
import NPFormal.Hamiltonian.PathCycleCosts
import NPFormal.Hamiltonian.PathCycleMasks
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PathCycleSemantics
open PermutationMatrix

private theorem first_if_no_incoming (g : HamiltonianEncoding.Instance) (positive : 0<g.n)
    (v : Fin g.n) (noIncoming : ∀ u,g.adjacent u v=false) (w : Solutions problem g) :
    w.val.val (head g.n positive)=v := by
  obtain ⟨i,atVertex⟩ := w.val.property.2 v
  have first : i.val=0 := by
    by_cases zero : i.val=0
    · exact zero
    · have bound := i.isLt
      let j : Fin g.n := ⟨i.val-1,by omega⟩
      have step := w.property.1 j i (by change i.val=i.val-1+1; omega)
      rw [atVertex,noIncoming] at step
      contradiction
  exact (congrArg w.val.val (Fin.ext first)).symm.trans atVertex

private theorem last_if_no_outgoing (g : HamiltonianEncoding.Instance) (positive : 0<g.n)
    (v : Fin g.n) (noOutgoing : ∀ u,g.adjacent v u=false) (w : Solutions problem g) :
    w.val.val (tail g.n positive)=v := by
  obtain ⟨i,atVertex⟩ := w.val.property.2 v
  have final : i.val+1=g.n := by
    by_cases last : i.val+1=g.n
    · exact last
    · have before : i.val+1<g.n := by have bound := i.isLt; omega
      let j : Fin g.n := ⟨i.val+1,before⟩
      have step := w.property.1 i j rfl
      rw [atVertex,noOutgoing] at step
      contradiction
  have same : i=tail g.n positive := Fin.ext (by change i.val=g.n-1; omega)
  exact (congrArg w.val.val same).symm.trans atVertex

private theorem endpoint_if_one_neighbor (g : HamiltonianEncoding.Instance) (positive : 0<g.n)
    (symmetric : ∀ u v,g.adjacent u v=g.adjacent v u) (v : Fin g.n)
    (one : ∀ x y,g.adjacent v x=true → g.adjacent v y=true → x=y)
    (w : Solutions problem g) :
    w.val.val (head g.n positive)=v ∨ w.val.val (tail g.n positive)=v := by
  obtain ⟨i,atVertex⟩ := w.val.property.2 v
  by_cases first : i.val=0
  · exact Or.inl ((congrArg w.val.val (Fin.ext first)).symm.trans atVertex)
  by_cases final : i.val+1=g.n
  · have same : i=tail g.n positive := Fin.ext (by change i.val=g.n-1; omega)
    exact Or.inr ((congrArg w.val.val same).symm.trans atVertex)
  have before : i.val+1<g.n := by have bound := i.isLt; omega
  let j : Fin g.n := ⟨i.val-1,by omega⟩
  let k : Fin g.n := ⟨i.val+1,before⟩
  have left := w.property.1 j i (by change i.val=i.val-1+1; omega)
  have right := w.property.1 i k rfl
  rw [atVertex,symmetric] at left
  rw [atVertex] at right
  have hit := w.val.property.1 _ _ (one _ _ left right)
  have values := congrArg Fin.val hit
  change i.val-1=i.val+1 at values
  omega

private def swap {n : Nat} (a b p : Fin n) : Fin n :=
  if p=a then b else if p=b then a else p

private theorem swap_left {n : Nat} (a b : Fin n) : swap a b a=b := by simp [swap]

private theorem swap_right {n : Nat} (a b : Fin n) : swap a b b=a := by
  by_cases same : a=b
  · simp [swap,same]
  · simp [swap,Ne.symm same]

private theorem swap_twice {n : Nat} (a b p : Fin n) : swap a b (swap a b p)=p := by
  by_cases left : p=a
  · subst p
    rw [swap_left,swap_right]
  by_cases right : p=b
  · subst p
    rw [swap_right,swap_left]
  · simp [swap,left,right]

private theorem swap_injective {n : Nat} (a b p q : Fin n)
    (same : swap a b p=swap a b q) : p=q := by
  have h := congrArg (swap a b) same
  simpa only [swap_twice] using h

private def chain {n : Nat} (directed : Bool) (a b : Fin n) : HamiltonianEncoding.Instance :=
  ⟨n,directed,fun u v => decide ((swap a b u).val+1=(swap a b v).val ∨
    directed=false ∧ (swap a b v).val+1=(swap a b u).val)⟩

private theorem chain_simple {n : Nat} (directed : Bool) (a b u : Fin n) :
    (chain directed a b).adjacent u u=false := by simp [chain]

private theorem chain_symmetric {n : Nat} (a b u v : Fin n) :
    (chain false a b).adjacent u v=(chain false a b).adjacent v u := by
  simp [chain,or_comm]

private def chainWitness {n : Nat} (directed : Bool) (a b : Fin n)
    (oriented : ∀ i j : Fin n,i.val=0 → j.val+1=n → 2≤n → directed=false →
      (swap a b i).val<(swap a b j).val) : Solutions problem (chain directed a b) :=
  ⟨⟨swap a b,swap_injective a b,fun v => ⟨swap a b v,swap_twice a b v⟩⟩,by
    constructor
    · intro i j consecutive
      change Fin n at i j
      change decide ((swap a b (swap a b i)).val+1=(swap a b (swap a b j)).val ∨ _)=true
      have edge : (swap a b (swap a b i)).val+1=(swap a b (swap a b j)).val := by
        rw [swap_twice,swap_twice]
        exact consecutive.symm
      exact decide_eq_true (Or.inl edge)
    · intro undirected i j first last large
      exact oriented i j first last large undirected⟩

private theorem chain_no_incoming {n : Nat} (positive : 0<n) (v u : Fin n) :
    (chain true (head n positive) v).adjacent u v=false := by
  simp [chain,swap_right,head]

private theorem chain_no_outgoing {n : Nat} (positive : 0<n) (v u : Fin n) :
    (chain true (tail n positive) v).adjacent v u=false := by
  have bound := (swap (tail n positive) v u).isLt
  have last : (tail n positive).val+1=n := by change n-1+1=n; omega
  simp [chain,swap_right,last,Nat.ne_of_gt bound]

def DecisionCorrect (n : Nat) (directed : Bool) (outgoing incoming : Fin n → Bool) : Prop :=
  ∀ adjacent : Fin n → Fin n → Bool, (∀ u,adjacent u u=false) →
    (directed=false → ∀ u v,adjacent u v=adjacent v u) →
      Nonempty (Solutions problem ⟨n,directed,adjacent⟩) →
      Nonempty (Solutions HamiltonianEncoding.problem
        (withAttachments ⟨n,directed,adjacent⟩ outgoing incoming))

theorem directed_full {n : Nat} (positive : 0<n) (outgoing incoming : Fin n → Bool)
    (correct : DecisionCorrect n true outgoing incoming) (v : Fin n) :
    outgoing v=true ∧ incoming v=true := by
  let starts := chain true (head n positive) v
  let ends := chain true (tail n positive) v
  have startWitness := chainWitness true (head n positive) v (fun _ _ _ _ _ bad => nomatch bad)
  have endWitness := chainWitness true (tail n positive) v (fun _ _ _ _ _ bad => nomatch bad)
  have startCycle := correct starts.adjacent (chain_simple _ _ _) (fun bad => nomatch bad) ⟨startWitness⟩
  have endCycle := correct ends.adjacent (chain_simple _ _ _) (fun bad => nomatch bad) ⟨endWitness⟩
  have enoughStart : minimumOrder starts.directed≤starts.n+1 := by
    change 2≤n+1
    omega
  have enoughEnd : minimumOrder ends.directed≤ends.n+1 := by
    change 2≤n+1
    omega
  exact ⟨outgoing_forced starts outgoing incoming enoughStart v
    (first_if_no_incoming starts positive v (chain_no_incoming positive v)) startCycle,
    incoming_forced ends outgoing incoming enoughEnd v
    (last_if_no_outgoing ends positive v (chain_no_outgoing positive v)) endCycle⟩

private theorem swap_self {n : Nat} (a i : Fin n) : swap a a i=i := by
  by_cases equal : i=a <;> simp [swap,equal]

private theorem endpoint_degree_one {n : Nat} (a b v : Fin n)
    (endRank : (swap a b v).val=0 ∨ (swap a b v).val+1=n)
    (u w : Fin n) (uEdge : (chain false a b).adjacent v u=true)
    (wEdge : (chain false a b).adjacent v w=true) : u=w := by
  have aEdge : (swap a b v).val+1=(swap a b u).val ∨
      false=false ∧ (swap a b u).val+1=(swap a b v).val := of_decide_eq_true uEdge
  have bEdge : (swap a b v).val+1=(swap a b w).val ∨
      false=false ∧ (swap a b w).val+1=(swap a b v).val := of_decide_eq_true wEdge
  simp at aEdge bEdge
  have uBound := (swap a b u).isLt
  have wBound := (swap a b w).isLt
  apply swap_injective a b
  apply Fin.ext
  rcases endRank with lo|hi <;> rcases aEdge with beforeA|afterA <;>
    rcases bEdge with beforeB|afterB <;> omega

theorem undirected_full {n : Nat} (large : 2≤n) (neighbors : Fin n → Bool)
    (correct : DecisionCorrect n false neighbors neighbors) (v : Fin n) :
    neighbors v=true := by
  have positive : 0<n := by omega
  let first : Fin n := head n positive
  let final : Fin n := tail n positive
  have apart : final≠first := by
    intro same
    have values := congrArg Fin.val same
    change n-1=0 at values
    omega
  let swapWith := if v=final then first else v
  let probe := chain false first swapWith
  have endRank : (swap first swapWith v).val=0 ∨ (swap first swapWith v).val+1=n := by
    by_cases last : v=final
    · simp only [swapWith,ite_eq_left last,swap_self]
      exact Or.inr (by rw [last]; change n-1+1=n; omega)
    · exact Or.inl (by simp [swapWith,last,swap_right,first,head])
  have ordered (i j : Fin n) (lo : i.val=0) (hi : j.val+1=n) :
      (swap first swapWith i).val<(swap first swapWith j).val := by
    have ei : i=first := Fin.ext lo
    have ej : j=final := Fin.ext (by change j.val=n-1; omega)
    rw [ei,ej]
    by_cases last : v=final
    · simp only [swapWith,ite_eq_left last,swap_self]
      change 0<n-1
      omega
    · simp only [swapWith,ite_eq_right last,swap_left]
      have stays : swap first v final=final := by simp [swap,apart,Ne.symm last]
      rw [stays]
      have before := v.isLt
      have ne : v.val≠n-1 := fun equal => last (Fin.ext equal)
      change v.val<n-1
      omega
  have source := chainWitness false first swapWith (fun i j lo hi _ _ => ordered i j lo hi)
  have target := correct probe.adjacent (chain_simple _ _ _) (fun _ => chain_symmetric _ _) ⟨source⟩
  have enough : minimumOrder probe.directed≤probe.n+1 := by
    change 3≤n+1
    omega
  exact neighbor_forced probe neighbors enough v
    (endpoint_if_one_neighbor probe positive (chain_symmetric _ _) v
      (endpoint_degree_one _ _ _ endRank)) target

def endpointMask {n : Nat} (required : Fin n → Bool) (v : Fin n) : Bool :=
  if (List.finRange n).any required then required v else true

def noIncoming (g : HamiltonianEncoding.Instance) (v : Fin g.n) : Bool :=
  (List.finRange g.n).all (fun u => !(g.adjacent u v))

def noOutgoing (g : HamiltonianEncoding.Instance) (v : Fin g.n) : Bool :=
  (List.finRange g.n).all (fun u => !(g.adjacent v u))

private theorem endpointMask_complete {n : Nat} (required : Fin n → Bool) (v : Fin n)
    (forced : ∀ u,required u=true → v=u) : endpointMask required v=true := by
  unfold endpointMask
  split
  · rename_i existsRequired
    obtain ⟨u,_,needed⟩ := List.any_eq_true.mp existsRequired
    exact (congrArg required (forced u needed)).trans needed
  · rfl

theorem directed_mask_complete (g : HamiltonianEncoding.Instance) (positive : 0<g.n)
    (w : Solutions problem g) :
    rootOK positive (endpointMask (noIncoming g)) (endpointMask (noOutgoing g)) w.val := by
  constructor
  · apply endpointMask_complete
    intro v required
    apply first_if_no_incoming g positive v _ w
    intro u
    have none := List.all_eq_true.mp required u (List.mem_finRange u)
    simpa using none
  · apply endpointMask_complete
    intro v required
    apply last_if_no_outgoing g positive v _ w
    intro u
    have none := List.all_eq_true.mp required u (List.mem_finRange u)
    simpa using none

def neighbors (g : HamiltonianEncoding.Instance) (v : Fin g.n) : List (Fin g.n) :=
  (List.finRange g.n).filter (g.adjacent v)

def leaf (g : HamiltonianEncoding.Instance) (v : Fin g.n) : Bool :=
  (neighbors g v).length==1

def leaves (g : HamiltonianEncoding.Instance) : List (Fin g.n) :=
  (List.finRange g.n).filter (leaf g)

def undirectedMask (g : HamiltonianEncoding.Instance) (v : Fin g.n) : Bool :=
  if (leaves g).length=2 then leaf g v else true

private theorem leaf_one (g : HamiltonianEncoding.Instance) (v : Fin g.n) (isLeaf : leaf g v=true)
    (u w : Fin g.n) (a : g.adjacent v u=true) (b : g.adjacent v w=true) : u=w := by
  have length : (neighbors g v).length=1 := eq_of_beq isLeaf
  obtain ⟨only,one⟩ := List.length_eq_one_iff.mp length
  have first : u∈neighbors g v := List.mem_filter.mpr ⟨List.mem_finRange u,a⟩
  have second : w∈neighbors g v := List.mem_filter.mpr ⟨List.mem_finRange w,b⟩
  simp only [one,List.mem_singleton] at first second
  exact first.trans second.symm

private theorem two_leaves (g : HamiltonianEncoding.Instance) (two : (leaves g).length=2) :
    ∃ a b : Fin g.n,a≠b ∧ leaf g a=true ∧ leaf g b=true := by
  obtain ⟨a,b,list⟩ : ∃ a b,leaves g=[a,b] := by
    cases shape : leaves g with
    | nil => simp [shape] at two
    | cons a tail =>
      cases tail with
      | nil => simp [shape] at two
      | cons b rest =>
        have empty : rest=[] := by simpa [shape] using two
        exact ⟨a,b,by simp [empty]⟩
  have different : a≠b := by
    have unique : (leaves g).Nodup := (List.nodup_finRange g.n).filter _
    rw [list] at unique
    exact fun equal => (List.nodup_cons.mp unique).1 (by simp [equal])
  have first : a∈leaves g := by simp [list]
  have second : b∈leaves g := by simp [list]
  exact ⟨a,b,different,(List.mem_filter.mp first).2,(List.mem_filter.mp second).2⟩

theorem undirected_mask_complete (g : HamiltonianEncoding.Instance) (positive : 0<g.n)
    (symmetric : ∀ u v,g.adjacent u v=g.adjacent v u) (w : Solutions problem g) :
    rootOK positive (undirectedMask g) (undirectedMask g) w.val := by
  by_cases two : (leaves g).length=2
  · obtain ⟨a,b,separate,leafA,leafB⟩ := two_leaves g two
    have endsA := endpoint_if_one_neighbor g positive symmetric a (leaf_one g a leafA) w
    have endsB := endpoint_if_one_neighbor g positive symmetric b (leaf_one g b leafB) w
    unfold rootOK undirectedMask
    simp only [ite_eq_left two]
    rcases endsA with firstA|lastA <;> rcases endsB with firstB|lastB
    · exact False.elim (separate (firstA.symm.trans firstB))
    · exact ⟨(congrArg (leaf g) firstA).trans leafA,(congrArg (leaf g) lastB).trans leafB⟩
    · exact ⟨(congrArg (leaf g) firstB).trans leafB,(congrArg (leaf g) lastA).trans leafA⟩
    · exact False.elim (separate (lastA.symm.trans lastB))
  · unfold rootOK undirectedMask
    simp [two]

def selectedMasks (g : HamiltonianEncoding.Instance) : (Fin g.n → Bool) × (Fin g.n → Bool) :=
  if g.directed then (endpointMask (noIncoming g),endpointMask (noOutgoing g))
  else (undirectedMask g,undirectedMask g)

def selectedWitnesses (g : HamiltonianVariants.Instance) (large : minimumOrder g.graph.directed≤g.graph.n+1) :
    WitnessEquiv (Solutions problem g.graph)
      (Solutions HamiltonianEncoding.problem
        (withAttachments g.graph (selectedMasks g.graph).1 (selectedMasks g.graph).2)) := by
  have positive := source_positive g.graph large
  have all (w : Solutions problem g.graph) :
      rootOK positive (selectedMasks g.graph).1 (selectedMasks g.graph).2 w.val := by
    cases directed : g.graph.directed
    · have good := undirected_mask_complete g.graph positive (g.symmetric directed) w
      simpa [selectedMasks,directed] using good
    · have good := directed_mask_complete g.graph positive w
      simpa [selectedMasks,directed] using good
  let select : WitnessEquiv (Solutions problem g.graph)
      {w : Solutions problem g.graph // rootOK positive
        (selectedMasks g.graph).1 (selectedMasks g.graph).2 w.val} :=
    ⟨fun w => ⟨w,all w⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact select.trans (withAttachmentsWitnesses g.graph _ _ large)

theorem positive_mask_size {n : Nat} (mask : Fin n → Bool) (v : Fin n) (selected : mask v=true) :
    0<maskSize mask := by
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange v,selected⟩)

private theorem one_element_mask {n : Nat} (mask : Fin n → Bool) (v : Fin n) (selected : mask v=true)
    (unique : ∀ u,mask u=true → u=v) : maskSize mask=1 := by
  have nodup : ((List.finRange n).filter mask).Nodup := (List.nodup_finRange n).filter mask
  have bound := nodup.length_le_of_subset (l₂:=[v]) (by
    intro u present
    exact List.mem_singleton.mpr (unique u (List.mem_filter.mp present).2))
  have positive := positive_mask_size mask v selected
  change maskSize mask≤1 at bound
  omega

private theorem detected_mask_size {n : Nat} (needed : Fin n → Bool) (v : Fin n)
    (someNeeded : ∃ u,needed u=true) (forced : ∀ u,needed u=true → v=u) :
    maskSize (endpointMask needed)=1 := by
  obtain ⟨u,yes⟩ := someNeeded
  have detects : (List.finRange n).any needed=true := List.any_eq_true.mpr ⟨u,List.mem_finRange u,yes⟩
  have head : needed v=true := (congrArg needed (forced u yes)).trans yes
  have same : endpointMask needed=needed := by
    funext i
    simp [endpointMask,detects]
  rw [same]
  exact one_element_mask needed v head (fun i h => (forced i h).symm)

theorem directed_detected_minimum (g : HamiltonianEncoding.Instance) (positive : 0<g.n)
    (directed : g.directed=true) (w : Solutions problem g)
    (start : ∃ v,noIncoming g v=true) (finish : ∃ v,noOutgoing g v=true)
    (outgoing incoming : Fin g.n → Bool) (admitted : rootOK positive outgoing incoming w.val) :
    maskSize (selectedMasks g).1+maskSize (selectedMasks g).2=2 ∧
      2≤maskSize outgoing+maskSize incoming := by
  have first : maskSize (endpointMask (noIncoming g))=1 := by
    apply detected_mask_size _ (w.val.val (head g.n positive)) start
    intro v need
    apply first_if_no_incoming g positive v _ w
    intro u
    simpa using List.all_eq_true.mp need u (List.mem_finRange u)
  have last : maskSize (endpointMask (noOutgoing g))=1 := by
    apply detected_mask_size _ (w.val.val (tail g.n positive)) finish
    intro v need
    apply last_if_no_outgoing g positive v _ w
    intro u
    simpa using List.all_eq_true.mp need u (List.mem_finRange u)
  have out := positive_mask_size outgoing _ admitted.1
  have inc := positive_mask_size incoming _ admitted.2
  refine ⟨?_,by omega⟩
  simp [selectedMasks,directed,first,last]

theorem undirected_detected_minimum (g : HamiltonianEncoding.Instance) (large : 2≤g.n)
    (undirected : g.directed=false) (w : Solutions problem g) (two : (leaves g).length=2)
    (neighbors : Fin g.n → Bool) (admitted : rootOK (by omega) neighbors neighbors w.val) :
    maskSize (selectedMasks g).1=2 ∧ 2≤maskSize neighbors := by
  let first := w.val.val (head g.n (by omega))
  let last := w.val.val (tail g.n (by omega))
  have different : first≠last := by
    intro same
    have eq := w.val.property.1 _ _ same
    have numbers := congrArg Fin.val eq
    change 0=g.n-1 at numbers
    omega
  have both : [first,last].Nodup := by simp [different]
  have bound := both.length_le_of_subset (l₂:=(List.finRange g.n).filter neighbors) (by
    intro i found
    have yes : neighbors i=true := by
      rcases List.mem_cons.mp found with eq|member
      · rw [eq]
        exact admitted.1
      · rw [List.mem_singleton.mp member]
        exact admitted.2
    exact List.mem_filter.mpr ⟨List.mem_finRange _,yes⟩)
  have size : maskSize (leaf g)=2 := two
  have selected : (selectedMasks g).1=undirectedMask g := by simp [selectedMasks,undirected]
  have same : undirectedMask g=leaf g := by
    funext i
    simp [undirectedMask,two]
  exact ⟨by rw [selected,same]; exact size,bound⟩

end NPFormal.PathCycleSemantics
