import NPFormal.GraphSubset.CliqueTransversals
import NPFormal.GraphMap.CompactEdgeArithmetic
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.LocalTupleGraph
open FiniteDomainTables TableIncidence

def host (p : Instance) : SymmetricGraphs.Instance :=
  ⟨CompactGraphMap.targetSize p,(GraphMapBits.compact p).host,
    (GraphMapBits.compact p).host_simple.2 rfl⟩

def owner (p : Instance) (u : Fin (host p).n) : Fin (order p) :=
  ((CompactGraphMap.candidateIds p).decode u).1

theorem within (p : Instance) (u v : Fin (host p).n) (same : owner p u=owner p v) :
    (host p).adjacent u v=false := by
  apply Bool.eq_false_iff.mpr
  intro edge
  have id := congrArg Fin.val same
  rcases ((GraphMapBits.compact p).host_spec u v).mp edge with h | h
  · exact (Nat.ne_of_lt h.1) id
  · exact (Nat.ne_of_lt h.1) id.symm

def pick (p : Instance) (f : (i : Fin (order p)) → labelType p i) :
    BlockTransversals.Section (owner p) :=
  ⟨fun i => (CompactGraphMap.candidateIds p).encode ⟨i,f i⟩,fun i =>
    congrArg Sigma.fst ((CompactGraphMap.candidateIds p).decode_encode ⟨i,f i⟩)⟩

def read (p : Instance) (s : BlockTransversals.Section (owner p)) (i : Fin (order p)) : labelType p i :=
  s.property i ▸ ((CompactGraphMap.candidateIds p).decode (s.val i)).2

theorem cast_pair {s : Nat} {V : Fin s → Type} (x : Σ j,V j) (i : Fin s) (h : x.1=i) :
    (⟨i,h ▸ x.2⟩ : Σ j,V j)=x := by
  rcases x with ⟨j,a⟩
  change j=i at h
  subst j
  rfl

theorem read_pair (p : Instance) (s : BlockTransversals.Section (owner p)) (i : Fin (order p)) :
    (⟨i,read p s i⟩ : CompactGraphMap.Candidate p)=(CompactGraphMap.candidateIds p).decode (s.val i) :=
  cast_pair _ i (s.property i)

def assignments (p : Instance) :
    WitnessEquiv ((i : Fin (order p)) → labelType p i) (BlockTransversals.Section (owner p)) where
  encode := pick p
  decode := read p
  decode_encode f := by
    funext i
    have recovered := (read_pair p (pick p f) i).trans
      ((CompactGraphMap.candidateIds p).decode_encode ⟨i,f i⟩)
    exact eq_of_heq (Sigma.mk.inj recovered).2
  encode_decode s := by
    apply Subtype.ext
    funext i
    exact (congrArg (CompactGraphMap.candidateIds p).encode (read_pair p s i)).trans
      ((CompactGraphMap.candidateIds p).encode_decode (s.val i))

theorem valid (p : Instance) (f : (i : Fin (order p)) → labelType p i) :
    TypedIncidence.Agrees (needed p) (links p) f ↔ CliqueTransversals.compatible (host p) (owner p) (pick p f) := by
  have edge (i j : Fin (order p)) : (host p).adjacent ((pick p f).val i) ((pick p f).val j)=true ↔
      CompactMapWitnesses.Compatible (needed p) (links p) ⟨i,f i⟩ ⟨j,f j⟩ := by
    exact ((GraphMapBits.compact p).host_spec _ _).trans (CompactGraphMap.image_relation p (fun i => ⟨i,f i⟩) i j)
  constructor
  · intro h i j different
    apply (edge i j).mpr
    rcases Nat.lt_or_gt_of_ne (fun same => different (Fin.ext same)) with less | less
    · exact Or.inl ⟨less,h _ _ less⟩
    · exact Or.inr ⟨less,h _ _ less⟩
  · intro h i j less required
    rcases (edge i j).mp (h i j (fun same => (Nat.ne_of_lt less) (congrArg Fin.val same))) with first | reverse
    · exact first.2 required
    · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt less) reverse.1)

def live (p : Instance) : SubsetDuality.Instance := ⟨GraphComplements.complement (host p),order p⟩

def liveWitnesses (p : Instance) (normal : HiddenTableLayout.Normalized p) :
    WitnessEquiv (Solutions problem p) (Solutions (SubsetDuality.problem .independent) (live p)) :=
  ((entries p normal).trans ((assignments p).restrict _ _ (valid p))).trans
    (CliqueTransversals.independentWitnesses (host p) (owner p) (within p))

theorem host_vertices (p : Instance) : (live p).graph.n=(CompactEdgeArithmetic.capacities p).sum :=
  (CompactEdgeArithmetic.capacity_sum p).symm

theorem bound (p : Instance) : (live p).bound=(p.n+p.tables.length : Nat) := rfl

theorem edge_count (p : Instance) (normal : HiddenTableLayout.Normalized p) (typed : TableLabels.WellTyped p) :
    GraphComplements.edgeCount (live p).graph =
      CompactGraphMap.targetSize p*(CompactGraphMap.targetSize p-1)/2-
        ((CompactGraphMap.targetSize p*CompactGraphMap.targetSize p-
          ((CompactEdgeArithmetic.capacities p).map (fun d => d*d)).sum)/2-CompactEdgeArithmetic.missing p) := by
  change GraphComplements.edgeCount (GraphComplements.complement (host p))=_
  rw [GraphComplements.edge_count]
  exact congrArg (fun x => CompactGraphMap.targetSize p*(CompactGraphMap.targetSize p-1)/2-x)
    (CompactEdgeArithmetic.host_formula p normal typed)

def pairs (n : Nat) : Nat := (PermutationMatrix.pairs n).length

theorem pairs_twice (n : Nat) : 2*pairs n+n=n*n := by
  unfold pairs
  rw [FinitePairCounts.pairs_double]
  cases n with
  | zero => rfl
  | succ k => simp [Nat.mul_succ]

theorem pairs_add (a b : Nat) : pairs (a+b)=pairs a+pairs b+a*b := by
  have left := pairs_twice (a+b)
  have first := pairs_twice a
  have second := pairs_twice b
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm b a] at left
  omega

theorem within_cross (cards : List Nat) :
    pairs cards.sum=(cards.map pairs).sum+CompactEdgeArithmetic.crossList cards := by
  induction cards with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.sum_cons,List.map_cons,pairs_add,CompactEdgeArithmetic.crossList,ih]
    omega

theorem block_edges (p : Instance) (normal : HiddenTableLayout.Normalized p) (typed : TableLabels.WellTyped p) :
    GraphComplements.edgeCount (live p).graph = (CompactEdgeArithmetic.capacities p |>.map pairs).sum+
      CompactEdgeArithmetic.missing p := by
  let cs := CompactEdgeArithmetic.capacities p
  let h := GraphComplements.edgeCount (host p)
  have hostBalance := CompactEdgeBalance.host_balance p
  rw [CompactEdgeCapacities.ordered_count,CompactEdgeCapacities.required_count p normal,
    CompactEdgeCapacities.allowed_count p normal typed] at hostBalance
  have capacityLaw := CompactEdgeArithmetic.capacity_difference p typed
  have allowedLe : (p.tables.map (fun t => t.scope.length*t.tuples.length)).sum≤
      CompactEdgeCapacities.needCapacity p := by
    rw [← CompactEdgeCapacities.allowed_count p normal typed,← CompactEdgeCapacities.required_count p normal]
    simp only [CompactEdgeBalance.incidences,CompactEdgeBalance.requirements,Enumeration.map,
      List.length_map,FiniteModels.filterEnumeration_length]
    have unique : ((CompactEdgeBalance.ordered p).values.filter (CompactEdgeBalance.linkBit p)).Nodup :=
      (CompactEdgeBalance.ordered p).nodup.filter (CompactEdgeBalance.linkBit p)
    exact unique.length_le_of_subset (by
      intro w found
      obtain ⟨member,good⟩ := List.mem_filter.mp found
      exact List.mem_filter.mpr ⟨member,CompactEdgeBalance.specific p w good⟩)
  change h+CompactEdgeCapacities.needCapacity p=CompactEdgeCapacities.crossCapacity p+
    (p.tables.map (fun t => t.scope.length*t.tuples.length)).sum at hostBalance
  have balance : h+CompactEdgeArithmetic.missing p=CompactEdgeCapacities.crossCapacity p := by omega
  have blocks := within_cross cs
  change pairs cs.sum=(cs.map pairs).sum+CompactEdgeArithmetic.crossList cs at blocks
  have cross : CompactEdgeCapacities.crossCapacity p=CompactEdgeArithmetic.crossList cs :=
    CompactEdgeArithmetic.weighted_pairs (order p) (GraphVertexCodec.capacities p)
  have total := GraphComplements.edge_partition (host p)
  rw [← FinitePairCounts.pairs_length] at total
  change GraphComplements.edgeCount (live p).graph+h=pairs (CompactGraphMap.targetSize p) at total
  rw [← CompactEdgeArithmetic.capacity_sum p] at total
  rw [cross] at balance
  dsimp only [cs] at blocks balance
  omega

end NPFormal.LocalTupleGraph
