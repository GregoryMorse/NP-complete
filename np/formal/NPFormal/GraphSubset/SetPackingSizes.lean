import NPFormal.GraphSubset.SetPackingBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SetPackingBridge
open FiniteRegions

def frequency (p : Instance) (e : Fin p.elements) : Nat :=
  card (List.finRange p.rows) (fun u => p.has u e)

def incidences (p : Instance) : Nat := mass (List.finRange p.rows) (fun u => (row p u).length)

theorem incidence_columns (p : Instance) : incidences p=mass (List.finRange p.elements) (frequency p) := by
  change (mass (List.finRange p.rows) (fun u => card (List.finRange p.elements) (p.has u)))=
    mass (List.finRange p.elements) (fun e => card (List.finRange p.rows) (fun u => p.has u e))
  simp only [card_mass]
  exact mass_swap _ _ (fun u e => indicator (p.has u e))

theorem singleton_card {n : Nat} (u : Fin n) : card (List.finRange n) (fun v => v==u)=1 := by
  rw [card,List.filter_beq,(List.nodup_finRange n).count_of_mem (List.mem_finRange u)]
  rfl

theorem two_card {n : Nat} (u v : Fin n) (different : u≠v) :
    card (List.finRange n) (fun w => (w==u) || (w==v))=2 := by
  have empty : (List.finRange n).filter (fun w => (w==u) && (w==v))=[] :=
    List.filter_eq_nil_iff.mpr (by
      intro w _ both
      obtain ⟨first,second⟩ := (Bool.and_eq_true _ _).mp both
      exact different ((eq_of_beq first).symm.trans (eq_of_beq second)))
  have zero : card (List.finRange n) (fun w => (w==u) && (w==v))=0 := by rw [card,empty] <;> rfl
  have count := pair_union (List.finRange n) (fun w => w==u) (fun w => w==v)
  rw [singleton_card u,singleton_card v,zero,Nat.add_zero] at count
  exact count

theorem frequency_two (p : SubsetDuality.Instance) (e : Fin (edgeList p.graph).length) :
    frequency (incidence p) e=2 := by
  let a := ((edgeList p.graph).get e).1
  let b := ((edgeList p.graph).get e).2
  have different : a≠b := fun same => (Nat.ne_of_lt (edge_data p.graph e).1) (congrArg Fin.val same)
  have swap : (fun u => (a==u) || (b==u))=(fun u => (u==a) || (u==b)) := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,beq_iff_eq]
    exact or_congr ⟨Eq.symm,Eq.symm⟩ ⟨Eq.symm,Eq.symm⟩
  change card (List.finRange p.graph.n) (fun u => incident p.graph u e)=2
  simp only [incident_eq]
  rw [swap]
  exact two_card a b different

theorem incidence_total (p : SubsetDuality.Instance) :
    incidences (incidence p)=2*(edgeList p.graph).length := by
  rw [incidence_columns]
  have same := mass_congr (List.finRange (incidence p).elements) (frequency (incidence p)) (fun _ => 2)
    (frequency_two p)
  rw [same,mass_const,List.length_finRange]
  rfl

def maximum (xs : List Nat) : Nat := xs.foldr max 0

theorem max_constant {A : Type} (xs : List A) (c : Nat) :
    maximum (xs.map (fun _ => c))=if xs.isEmpty then 0 else c := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    have next : maximum (c::rest.map (fun _ => c))=max c (maximum (rest.map (fun _ => c))) := rfl
    change max c (maximum (rest.map (fun _ => c)))=c
    rw [ih]
    cases rest.isEmpty <;> simp

def degrees (g : SymmetricGraphs.Instance) : List Nat :=
  (List.finRange g.n).map (fun v => card (List.finRange (edgeList g).length) (incident g v))

structure Parameters where
  elements : Nat
  rows : Nat
  incidences : Nat
  largestRow : Nat
  emptyRows : Nat
  largestFrequency : Nat
  elementIdBits : Nat
  rowIdBits : Nat
  witnessBits : Nat
  threshold : Int
  thresholdBits : Nat
  indexed : Bool
  atLeast : Bool
  deriving DecidableEq

def parameters (p : Instance) : Parameters :=
  let sizes := (List.finRange p.rows).map fun u => (row p u).length
  ⟨p.elements,p.rows,incidences p,maximum sizes,(sizes.filter (·==0)).length,
    maximum ((List.finRange p.elements).map (frequency p)),BinaryWidths.width (p.elements-1),
    BinaryWidths.width (p.rows-1),p.rows,p.bound,SignedWidths.width p.bound,true,true⟩

theorem incidence_parameters (p : SubsetDuality.Instance) :
    let n := p.graph.n
    let m := (edgeList p.graph).length
    let d := degrees p.graph
    parameters (incidence p)=⟨m,n,2*m,maximum d,(d.filter (·==0)).length,if m=0 then 0 else 2,
      BinaryWidths.width (m-1),BinaryWidths.width (n-1),n,p.bound,SignedWidths.width p.bound,true,true⟩ := by
  have freqs : ((List.finRange (incidence p).elements).map (frequency (incidence p)))=
      (List.finRange (incidence p).elements).map (fun _ => 2) :=
    List.map_congr_left (fun e _ => frequency_two p e)
  unfold parameters
  rw [incidence_total,freqs,max_constant]
  simp only [List.isEmpty_iff_length_eq_zero,List.length_finRange]
  rfl

theorem intersection_parameters (p : Instance) :
    let q := SubsetBounds.parameters .independent (toIndependent.map p)
    q.vertices=p.rows ∧
      q.edges=card (PermutationMatrix.pairs p.rows) (fun uv => overlap p uv.1 uv.2) ∧
      q.threshold=p.bound ∧ q.thresholdBits=SignedWidths.width p.bound ∧
      q.vertexIdBits=BinaryWidths.width (p.rows-1) ∧ q.witnessBits=p.rows ∧
      q.kind=.independent ∧ q.atMost=false := by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change (FiniteGraphCounts.edges (graph p).adjacent).length=
    card (PermutationMatrix.pairs p.rows) (fun uv => overlap p uv.1 uv.2)
  unfold FiniteGraphCounts.edges card
  congr 1
  apply List.filter_congr
  intro uv seen
  have ordered := (PermutationMatrix.mem_pairs _ _ _).mp seen
  have different : uv.1≠uv.2 := fun h => (Nat.ne_of_lt ordered) (congrArg Fin.val h)
  exact graph_overlap p uv.1 uv.2 different

end NPFormal.SetPackingBridge
