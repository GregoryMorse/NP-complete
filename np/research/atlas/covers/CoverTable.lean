import CoverWalks
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CoverTable
open PermutationMatrix CoverSearch CoverMatching CoverSupport CoverLayout
variable {n k : Nat}

/-- Materialize the search results before projecting edges. This avoids
    re-running a matching search for each adjacency lookup in the interpreter. -/
structure Table (k : Nat) where
  existsCover : Bool
  cols : List (Fin k × List (Fin k))

def compute (r : Adj k) : Table k :=
  match solve r with
  | none => ⟨false,[]⟩
  | some p => ⟨true,columns r p⟩

def get (r : Adj k) (t : Table k) : Adj k :=
  fun i j => r i j && t.cols.any fun c => c.1 == j && c.2.contains i

theorem computed (r : Adj k) :
    get r (compute r) = support r ∧ ((compute r).existsCover = true ↔ ∃ p, Fits r p) := by
  unfold compute support
  cases eq : solve r with
  | none =>
    have no := (complete r).mp eq
    simp only [no,Bool.false_eq_true,iff_self,and_true]
    funext i j
    simp [get]
  | some p =>
    exact ⟨rfl,fun _ => ⟨p,sound r p eq⟩,fun _ => rfl⟩

def project (l : Layout n k) (d : Bool) (g : Adj n) (s : Adj k) : Adj n :=
  fun i j => g i j && (s (l.port i) (l.port j) || (!d && s (l.port j) (l.port i)))

structure Result (n k : Nat) where
  feasible : Bool
  used : List (Fin k × Fin k)
  kept : List (Fin n × Fin n)

def run (l : Layout n k) (d : Bool) (g : Adj n) : Result n k :=
  let r := l.lift g
  let t := compute r
  let s := get r t
  ⟨t.existsCover,edges true s,edges d (project l d g s)⟩

theorem output (l : Layout n k) (d : Bool) (g : Adj n) :
    (run l d g).kept = edges d (trim l d g) ∧
    ((run l d g).feasible = true ↔ ∃ p, Fits (l.lift g) p) ∧
    (∀ i j, (i,j) ∈ (run l d g).used ↔ Used (l.lift g) i j) := by
  obtain ⟨mask,yes⟩ := computed (l.lift g)
  simp only [run,mask]
  refine ⟨rfl,yes,?_⟩
  intro i j
  simp [edges,CoverLayout.pairs,List.mem_flatMap,support_iff]

theorem optimum (l : Layout n k) (d : Bool) (g h : Adj n) (sym : Sym d h) (ok : Preserves l g h) :
    (run l d g).kept.length ≤ (edges d h).length ∧
    ((run l d g).kept.length = (edges d h).length ↔ (run l d g).kept = edges d h) := by
  rw [(output l d g).1]
  exact minimum l d g h sym ok

end NPFormal.CoverTable
