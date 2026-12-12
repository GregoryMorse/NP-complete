import DeletionNoCutBits
import DeletionParityReach
import DeletionDirectedInit
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionNoCutReach
open DeletionNoCutBits (Matrix cell seed seed_iff pivot pivot_iff close)
open TightCoverBudget (Edges)
open DeletionParityWalk (port vertex parity port_vertex)
open DeletionParityGraph (Hit Touches mark identity mark_entry)

theorem pivot_agrees {n : Nat} (rows : Matrix n) (k : Fin n) :
    cell (pivot rows k) = DeletionWarshall.step (cell rows) k := by
  funext i j
  exact Bool.eq_iff_iff.mpr ((pivot_iff rows i j k).trans
    (DeletionWarshall.step_iff (cell rows) k i j).symm)

theorem fold_agrees {n : Nat} (rows : Matrix n) (ks : List (Fin n)) :
    cell (ks.foldl pivot rows) = DeletionWarshall.run (cell rows) ks := by
  induction ks generalizing rows with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons,ih,DeletionWarshall.run,pivot_agrees]

theorem close_agrees {n : Nat} (rows : Matrix n) :
    cell (close rows) = DeletionWarshall.run (cell rows) (List.finRange n) :=
  fold_agrees rows _

def clear {m n : Nat} (rows : Matrix n) (pairs : Fin m → Fin n × Fin n) : Bool :=
  (List.finRange m).all (fun i => !(cell rows (pairs i).1 (pairs i).2))

theorem clear_iff {m n : Nat} (rows : Matrix n) (pairs : Fin m → Fin n × Fin n) :
    clear rows pairs = true ↔ ∀ i, cell rows (pairs i).1 (pairs i).2 = false := by
  simp [clear,List.all_eq_true]

def directed {n : Nat} (arcs : Edges n) : Bool :=
  clear (close (seed arcs)) (fun i => (i,i))

theorem directed_iff {n : Nat} (arcs : Edges n) :
    directed arcs = true ↔ DeletionBidirectedView.Acyclic (fun i j => (i,j) ∈ arcs) (fun _ => false) := by
  have same : (fun i j => cell (seed arcs) i j = true) = (fun i j => (i,j) ∈ arcs) := by
    funext i j
    exact propext (seed_iff arcs i j)
  unfold directed
  rw [clear_iff,close_agrees,DeletionWarshall.diagonal,same]

def liftEdge {n : Nat} (e : Fin n × Fin n) : Edges (2*n) :=
  [false,true].flatMap (fun p => [(port e.1 p,port e.2 (!p)), (port e.2 p,port e.1 (!p))])

theorem lift_edge_iff {n : Nat} (e : Fin n × Fin n) (a b : Fin (2*n)) :
    (a,b) ∈ liftEdge e ↔ Hit e a b := by
  obtain ⟨u,v⟩ := e
  unfold liftEdge Hit
  simp only [List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨p,_,eq | eq⟩ <;> cases eq <;> cases p <;> simp
  · rintro ⟨ends,opposite⟩
    have other : (!parity a) = parity b := by
      cases pa : parity a <;> cases pb : parity b <;> simp_all
    refine ⟨parity a, by cases parity a <;> simp,?_⟩
    rcases ends with eq | eq
    · left
      obtain ⟨leftEnd,rightEnd⟩ := Prod.mk.inj eq
      rw [← leftEnd,← rightEnd,other,port_vertex,port_vertex]
    · right
      obtain ⟨leftEnd,rightEnd⟩ := Prod.mk.inj eq
      rw [← rightEnd,← leftEnd,other,port_vertex,port_vertex]

def parityEdges {n : Nat} (edges : Edges n) : Edges (2*n) :=
  (List.finRange (2*n)).map (fun i => (i,i)) ++ edges.flatMap liftEdge

theorem parity_seed {n : Nat} (edges : Edges n) :
    cell (seed (parityEdges edges)) = mark (fun _ => false) (identity n) edges := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [seed_iff,mark_entry]
  have diag : (a,b) ∈ (List.finRange (2*n)).map (fun i => (i,i)) ↔ a=b := by
    simp only [List.mem_map,List.mem_finRange,true_and,Prod.mk.injEq]
    exact ⟨fun ⟨i,h,j⟩ => h.symm.trans j,fun h => ⟨a,rfl,h⟩⟩
  simp only [parityEdges,List.mem_append,diag,List.mem_flatMap,lift_edge_iff]
  change (a=b ∨ Touches edges a b) ↔
    (if Touches edges a b then (!false && !false) else identity n a b) = true
  by_cases hit : Touches edges a b <;> simp [identity,hit]

def odd {n : Nat} (edges : Edges n) : Bool :=
  clear (close (seed (parityEdges edges))) (fun i => (port i false,port i true))

theorem odd_iff {n : Nat} (edges : Edges n) :
    odd edges = true ↔ DeletionFan.Bipartite (DeletionCliqueBudget.adjacent edges) (fun _ => false) := by
  unfold odd
  rw [clear_iff,close_agrees,parity_seed]
  exact (DeletionParityReach.check_ports edges _).trans
    ((DeletionParityWalk.bipartite_iff _ (DeletionParityGraph.live_symm edges _)).trans
      (DeletionParityGraph.live_color edges _))

end NPFormal.DeletionNoCutReach
