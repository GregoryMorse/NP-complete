import CoverSupport
import NPFormal.Hamiltonian.PathCycleSemantics
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CoverLayout
open PermutationMatrix CoverSearch CoverSupport

variable {n N : Nat}

/-- Embed the physical graph in a matching problem. Any additional
    entries are independent of the graph (including endpoint masks). -/
structure Layout (n N : Nat) where
  port : Fin n → Fin N
  lift : Adj n → Adj N
  entry : ∀ g i j, lift g (port i) (port j) = g i j
  fixed : ∀ g h i j, lift g i j = lift h i j ∨ ∃ u v, i = port u ∧ j = port v

def cycle (n : Nat) : Layout n n where
  port := id
  lift := id
  entry _ _ _ := rfl
  fixed _ _ i j := .inr ⟨i,j,rfl,rfl⟩

def path (outgoing incoming : Fin n → Bool) : Layout n (n+1) where
  port := Fin.succ
  lift := fun g => PathCycleSemantics.attachment g outgoing incoming
  entry _ _ _ := rfl
  fixed g h i j := by
    refine Fin.cases ?_ (fun u => ?_) i
    · exact .inl rfl
    refine Fin.cases ?_ (fun v => ?_) j
    · exact .inl rfl
    · exact .inr ⟨u,v,rfl,rfl⟩

def free (n : Nat) := path (n:=n) (fun _ => true) (fun _ => true)
def fixed (a b : Fin n) := path (fun i => i == a) (fun j => j == b)

def Sub (g h : Adj n) : Prop := ∀ i j, g i j = true → h i j = true
def Sym (d : Bool) (g : Adj n) : Prop := d = false → ∀ i j, g i j = g j i
def Preserves (l : Layout n N) (g h : Adj n) : Prop :=
  ∀ p : Permutation N, Fits (l.lift g) p → Fits (l.lift h) p

/-- An undirected edge is charged once and retained if either direction
    occurs in a cover. Dummy arcs are never copied to the physical graph. -/
def trim (l : Layout n N) (d : Bool) (g : Adj n) : Adj n :=
  let s := support (l.lift g)
  fun i j => g i j && (s (l.port i) (l.port j) || (!d && s (l.port j) (l.port i)))

theorem sub (l : Layout n N) (d : Bool) (g : Adj n) : Sub (trim l d g) g :=
  fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1

theorem symmetry (l : Layout n N) (d : Bool) (g : Adj n) (sym : Sym d g) :
    Sym d (trim l d g) := by
  intro hd i j
  subst d
  simp [trim,sym rfl i j,Bool.or_comm]

theorem keeps (l : Layout n N) (d : Bool) (g : Adj n) :
    Preserves l g (trim l d g) := by
  intro p valid i
  rcases l.fixed g (trim l d g) i (p.val i) with eq|⟨u,v,hu,hv⟩
  · exact eq ▸ valid i
  subst i
  have here := valid (l.port u)
  rw [hv,l.entry] at here ⊢
  have used := (support_iff (l.lift g) (l.port u) (l.port v)).mpr ⟨p,valid,hv⟩
  simp [trim,here,used]

theorem monotone (l : Layout n N) (g h : Adj n) (le : Sub g h) :
    Sub (l.lift g) (l.lift h) := by
  intro i j
  rcases l.fixed g h i j with eq|⟨u,v,rfl,rfl⟩
  · rw [eq]
    exact id
  rw [l.entry,l.entry]
  exact le _ _

theorem covers (l : Layout n N) (d : Bool) (g : Adj n) (p : Permutation N) :
    Fits (l.lift (trim l d g)) p ↔ Fits (l.lift g) p :=
  ⟨fun h i => monotone l _ _ (sub l d g) _ _ (h i),keeps l d g p⟩

theorem necessary (l : Layout n N) (g h : Adj n) (ok : Preserves l g h)
    (u v : Fin n) (arc : support (l.lift g) (l.port u) (l.port v) = true) :
    h u v = true := by
  obtain ⟨p,valid,e⟩ := (support_iff _ _ _).mp arc
  have hit := ok p valid (l.port u)
  rw [e,l.entry] at hit
  exact hit

/-- No alternative adjacency can omit even one retained physical edge.
    The alternative may add edges or admit extra covers. -/
theorem least (l : Layout n N) (d : Bool) (g h : Adj n) (sym : Sym d h) :
    Preserves l g h ↔ Sub (trim l d g) h := by
  constructor
  · intro ok i j edge
    simp [trim] at edge
    rcases edge.2 with forward|⟨undirected,backward⟩
    · exact necessary l g h ok i j forward
    rw [sym undirected i j]
    exact necessary l g h ok j i backward
  · intro le p valid i
    exact monotone l _ _ le _ _ (keeps l d g p valid i)

def pairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)

def edges (d : Bool) (g : Adj n) : List (Fin n × Fin n) :=
  (pairs n).filter fun e => (d || decide (e.1.val < e.2.val)) && g e.1 e.2

theorem included (d : Bool) (g h : Adj n) (le : Sub g h) :
    (edges d g).Sublist (edges d h) := by
  unfold edges
  induction pairs n with
  | nil => exact List.Sublist.slnil
  | cons e tail ih =>
    rw [List.filter_cons,List.filter_cons]
    split
    next yes =>
      obtain ⟨valid,arc⟩ := (Bool.and_eq_true _ _).mp yes
      rw [valid,le _ _ arc]
      exact List.Sublist.cons_cons _ ih
    next =>
      split
      · exact List.Sublist.cons _ ih
      exact ih

theorem distinct (d : Bool) (g : Adj n) : (edges d g).Nodup := by
  unfold edges
  apply (List.filter_sublist ..).nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact (List.nodup_finRange n).map _ (fun x y ne eq => ne (congrArg Prod.snd eq))
  · apply (List.nodup_finRange n).imp
    intro i j ne x hx y hy same
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst same)

theorem minimum (l : Layout n N) (d : Bool) (g h : Adj n) (sym : Sym d h)
    (ok : Preserves l g h) :
    (edges d (trim l d g)).length ≤ (edges d h).length ∧
    ((edges d (trim l d g)).length = (edges d h).length ↔ edges d (trim l d g) = edges d h) := by
  have incl := included d _ _ ((least l d g h sym).mp ok)
  exact ⟨incl.length_le,fun e => incl.eq_of_length e,congrArg List.length⟩

end NPFormal.CoverLayout
