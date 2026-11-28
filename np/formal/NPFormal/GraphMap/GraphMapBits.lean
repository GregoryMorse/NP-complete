import NPFormal.GraphMap.CompactGraphMap
import NPFormal.GraphMap.IncidenceDecisions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapBits
open TypedSpine TypedIncidence FiniteDomainTables
open IncidenceDecisions

def edgeBit {s : Nat} {V : Fin s → Type} (links : ∀ i j, V i → V j → Bool) :
    Slot s V → Slot s V → Bool
  | .anchor i,.anchor j => j.val==i.val+1
  | .anchor i,.value j _ => i.val==j.val
  | .value i _,.anchor j => j.val==i.val+3
  | .value i a,.value j b => decide (i.val<j.val) && links i j a b

theorem edge_iff {s : Nat} {V : Fin s → Type} (b : ∀ i j, V i → V j → Bool) (r : Links V)
    (truth : ∀ i j x y,b i j x y=true ↔ r i j x y) (x y : Slot s V) :
    edgeBit b x y=true ↔ Edge r x y := by
  cases x <;> cases y <;> simp [edgeBit,Edge,truth,Bool.and_eq_true]

def Simple {n : Nat} (directed : Bool) (adjacent : Fin n → Fin n → Bool) : Prop :=
  (∀ v,adjacent v v=false) ∧ (directed=false → ∀ a b,adjacent a b=adjacent b a)

theorem empty_simple (n : Nat) (directed : Bool) : Simple (n:=n) directed (fun _ _ => false) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

theorem spine_simple {s n : Nat} {V : Fin s → Type} (bits : ∀ i j,V i → V j → Bool)
    (links : Links V) (correct : ∀ i j a b,bits i j a b=true ↔ links i j a b)
    (decode : Fin n → Slot s V) : Simple true (fun i j => edgeBit bits (decode i) (decode j)) :=
  ⟨fun i => Bool.eq_false_iff.mpr (fun found =>
    (Nat.lt_irrefl _) (increase ((edge_iff bits links correct _ _).mp found))),fun no => by contradiction⟩

structure View (g : GraphMapRelations.Pair) where
  directed : Bool
  pattern : Fin g.sources → Fin g.sources → Bool
  host : Fin g.targets → Fin g.targets → Bool
  pattern_spec : ∀ a b,pattern a b=true ↔ g.pattern a b
  host_spec : ∀ a b,host a b=true ↔ g.host a b
  pattern_simple : Simple directed pattern
  host_simple : Simple directed host

def impossible (directed : Bool) : View TypedGraphMap.impossible :=
  ⟨directed,fun _ _ => false,fun _ _ => false,fun _ _ => by simp [TypedGraphMap.impossible],
    fun _ _ => by simp [TypedGraphMap.impossible],empty_simple _ _,empty_simple _ _⟩

def small (p : Instance) : View (SmallGraphMap.graph p) :=
  ⟨true,fun _ _ => false,fun _ _ => false,fun _ _ => by simp [SmallGraphMap.graph],
    fun _ _ => by simp [SmallGraphMap.graph],empty_simple _ _,empty_simple _ _⟩

theorem cached_apply {n : Nat} {A : Type} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f)[i.val]=f i := by simp

def withSpine (p : Instance) : View (GraphMapRelations.graph p) :=
  let pat := Vector.ofFn (n := (GraphMapRelations.graph p).sources)
    (GraphVertexCodec.pattern (TableIncidence.order p)).decode
  let hosts := Vector.ofFn (n := (GraphMapRelations.graph p).targets) (GraphVertexCodec.host p).decode
  { directed := true
    pattern a b := edgeBit (fun i j _ _ => neededBit p i j) pat[a.val] pat[b.val]
    host a b := edgeBit (linksBit p) hosts[a.val] hosts[b.val]
    pattern_spec a b := by
      rw [show pat[a.val]=(GraphVertexCodec.pattern (TableIncidence.order p)).decode a from cached_apply _ _,
        show pat[b.val]=(GraphVertexCodec.pattern (TableIncidence.order p)).decode b from cached_apply _ _]
      exact edge_iff _ _ (fun i j _ _ => needed_iff p i j) _ _
    host_spec a b := by
      rw [show hosts[a.val]=(GraphVertexCodec.host p).decode a from cached_apply _ _,
        show hosts[b.val]=(GraphVertexCodec.host p).decode b from cached_apply _ _]
      exact edge_iff _ _ (links_iff p) _ _
    pattern_simple := spine_simple _ (patternLinks (TableIncidence.needed p))
      (fun i j _ _ => needed_iff p i j) (fun a => pat[a.val])
    host_simple := spine_simple _ (TableIncidence.links p) (links_iff p) (fun a => hosts[a.val]) }

def compatibleBit (p : Instance) (a b : CompactGraphMap.Candidate p) : Bool :=
  let check := fun x y : CompactGraphMap.Candidate p =>
    decide (x.1.val<y.1.val) && (!(neededBit p x.1 y.1) || linksBit p x.1 y.1 x.2 y.2)
  check a b || check b a

theorem compatible_iff (p : Instance) (a b : CompactGraphMap.Candidate p) :
    compatibleBit p a b=true ↔
      CompactMapWitnesses.Compatible (TableIncidence.needed p) (TableIncidence.links p) a b := by
  have direction (x y : CompactGraphMap.Candidate p) :
      (!(neededBit p x.1 y.1) || linksBit p x.1 y.1 x.2 y.2)=true ↔
        (TableIncidence.needed p x.1 y.1 → TableIncidence.links p x.1 y.1 x.2 y.2) := by
    by_cases n : neededBit p x.1 y.1=true
    · rw [n]
      simpa only [Bool.not_true,Bool.false_or] using
        (links_iff p x.1 y.1 x.2 y.2).trans ⟨fun e _ => e,fun h => h ((needed_iff p _ _).mp n)⟩
    · have f := Bool.eq_false_iff.mpr n
      rw [f]
      exact ⟨fun _ yes => (n ((needed_iff p _ _).mpr yes)).elim,fun _ => rfl⟩
  simp only [compatibleBit,CompactMapWitnesses.Compatible,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,direction]

def compact (p : Instance) : View (CompactGraphMap.graph p) :=
  let hosts := Vector.ofFn (n := (CompactGraphMap.graph p).targets) (CompactGraphMap.candidateIds p).decode
  { directed := false
    pattern a b := decide (a≠b)
    host a b := compatibleBit p hosts[a.val] hosts[b.val]
    pattern_spec _ _ := decide_eq_true_eq.to_iff
    host_spec a b := by
      rw [show hosts[a.val]=(CompactGraphMap.candidateIds p).decode a from cached_apply _ _,
        show hosts[b.val]=(CompactGraphMap.candidateIds p).decode b from cached_apply _ _]
      exact compatible_iff p _ _
    pattern_simple := ⟨fun _ => by simp,fun _ a b => by
      by_cases same : a=b
      · subst b
        rfl
      · simp [same,Ne.symm same]⟩
    host_simple := ⟨fun a => Bool.eq_false_iff.mpr (fun yes =>
      CompactGraphMap.no_loop p _ ((compatible_iff p _ _).mp yes)),
      fun _ _ _ => Bool.or_comm _ _⟩ }

def exact (p : Instance) : View (TypedGraphMap.output p) := by
  by_cases bad : CSPCNF.bad p=true
  · have eq : TypedGraphMap.output p=TypedGraphMap.impossible := by simp [TypedGraphMap.output,bad]
    exact cast (congrArg View eq.symm) (impossible true)
  · let core := ActiveTables.output p
    by_cases tiny : TableIncidence.order core≤1
    · have eq : TypedGraphMap.output p=SmallGraphMap.graph core := by simp [TypedGraphMap.output,bad,tiny,core]
      exact cast (congrArg View eq.symm) (small core)
    · have eq : TypedGraphMap.output p=GraphMapRelations.graph core := by simp [TypedGraphMap.output,bad,tiny,core]
      exact cast (congrArg View eq.symm) (withSpine core)

def counted (mode : GraphMapRelations.Mode) (p : Instance) (normal : HiddenTableLayout.Normalized p)
    (typing : TableLabels.WellTyped p) : View (CompactGraphMap.compile mode p normal typing).target := by
  by_cases bad : CSPCNF.bad p=true
  · have eq : (CompactGraphMap.compile mode p normal typing).target=TypedGraphMap.impossible := by
      simp [CompactGraphMap.compile,bad]
    exact cast (congrArg View eq.symm) (impossible false)
  · have eq : (CompactGraphMap.compile mode p normal typing).target=
        CompactGraphMap.graph (ActiveTables.output p) := by simp [CompactGraphMap.compile,bad]
    exact cast (congrArg View eq.symm) (compact (ActiveTables.output p))

end NPFormal.GraphMapBits
