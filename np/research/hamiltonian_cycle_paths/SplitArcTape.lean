import DirectedCyclePaths

namespace NPFormal.SplitArcTape

open HamiltonianMatrix
open DirectedCyclePaths (adjacent from_terminal into_terminal into_start interior_arc)

def redirect {n : Nat} (large : 2 ≤ n) (v : Fin n) : Fin (n+1) :=
  if v = zero n large then Fin.last n else v.castSucc

private theorem old_ne_last {n : Nat} (v : Fin n) : v.castSucc ≠ Fin.last n := by
  intro same
  have val := congrArg Fin.val same
  change v.val = n at val
  omega

theorem redirect_injective {n : Nat} (large : 2 ≤ n) : Function.Injective (redirect large) := by
  intro u v same
  by_cases left : u = zero n large <;> by_cases right : v = zero n large
  · exact left.trans right.symm
  · have conflict : Fin.last n = v.castSucc := by simpa [redirect,left,right] using same
    exact (old_ne_last v conflict.symm).elim
  · have conflict : u.castSucc = Fin.last n := by simpa [redirect,left,right] using same
    exact (old_ne_last u conflict).elim
  · have both : u.castSucc = v.castSucc := by simpa [redirect,left,right] using same
    exact Fin.ext (congrArg (fun x : Fin (n+1) => x.val) both)

def liftArc {n : Nat} (large : 2 ≤ n) (e : Fin n × Fin n) : Fin (n+1) × Fin (n+1) :=
  (e.1.castSucc,redirect large e.2)

theorem liftArc_injective {n : Nat} (large : 2 ≤ n) : Function.Injective (liftArc large) := by
  intro a b same
  have head := redirect_injective large (congrArg Prod.snd same)
  have tail : a.1 = b.1 := Fin.ext
    (congrArg (fun e : Fin (n+1) × Fin (n+1) => e.1.val) same)
  exact Prod.ext tail head

def tape {n : Nat} (large : 2 ≤ n) (edges : List (Fin n × Fin n)) : List (Fin (n+1) × Fin (n+1)) :=
  edges.map (liftArc large)

def edgeAdj {n : Nat} (edges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  decide ((u,v) ∈ edges)

theorem tape_length {n : Nat} (large : 2 ≤ n) (edges : List (Fin n × Fin n)) :
    (tape large edges).length = edges.length := by simp [tape]

theorem tape_nodup {n : Nat} (large : 2 ≤ n) (edges : List (Fin n × Fin n)) (unique : edges.Nodup) :
    (tape large edges).Nodup :=
  unique.map _ (fun _ _ apart same => apart (liftArc_injective large same))

theorem tape_loopless {n : Nat} (large : 2 ≤ n) (edges : List (Fin n × Fin n))
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) (e : Fin (n+1) × Fin (n+1)) (present : e ∈ tape large edges) :
    e.1 ≠ e.2 := by
  obtain ⟨⟨u,v⟩,inside,rfl⟩ := List.mem_map.mp present
  intro collision
  change u.castSucc = redirect large v at collision
  by_cases atRoot : v = zero n large
  · exact old_ne_last u (by simpa [redirect,atRoot] using collision)
  · have same : u.castSucc = v.castSucc := by simpa [redirect,atRoot] using collision
    exact simple (u,v) inside (Fin.ext (congrArg (fun x : Fin (n+1) => x.val) same))

theorem tape_adjacent {n : Nat} (large : 2 ≤ n) (edges : List (Fin n × Fin n))
    (u v : Fin (n+1)) : (u,v) ∈ tape large edges ↔ adjacent large (edgeAdj edges) u v = true := by
  constructor
  · intro retained
    obtain ⟨⟨a,b⟩,present,tag⟩ := List.mem_map.mp retained
    cases tag
    have edge : edgeAdj edges a b = true := decide_eq_true present
    by_cases atRoot : b = zero n large
    · subst b
      simpa [liftArc,redirect,into_terminal] using edge
    · simpa [liftArc,redirect,atRoot,interior_arc] using edge
  · refine Fin.lastCases ?_ (fun a => ?_) u
    · intro impossible
      rw [from_terminal] at impossible
      contradiction
    · refine Fin.lastCases ?_ (fun b => ?_) v
      · intro existsArc
        have mem : (a,zero n large) ∈ edges := of_decide_eq_true
          ((into_terminal large (edgeAdj edges) a).symm.trans existsArc)
        exact List.mem_map.mpr ⟨_,mem,by simp [liftArc,redirect]⟩
      · intro existsArc
        by_cases atRoot : b = zero n large
        · subst b
          rw [into_start] at existsArc
          contradiction
        · have mem : (a,b) ∈ edges := of_decide_eq_true
            ((interior_arc large (edgeAdj edges) a b atRoot).symm.trans existsArc)
          exact List.mem_map.mpr ⟨_,mem,by simp [liftArc,redirect,atRoot]⟩

theorem adjacent_eq_tape {n : Nat} (large : 2 ≤ n) (edges : List (Fin n × Fin n)) :
    adjacent large (edgeAdj edges) = edgeAdj (tape large edges) := by
  funext u v
  have compatible := tape_adjacent large edges u v
  cases splitValue : adjacent large (edgeAdj edges) u v <;>
    cases tapeValue : edgeAdj (tape large edges) u v <;> try rfl
  · have member : (u,v) ∈ tape large edges := of_decide_eq_true tapeValue
    exfalso
    exact Bool.noConfusion (splitValue.symm.trans (compatible.mp member))
  · have trueTape : edgeAdj (tape large edges) u v = true := decide_eq_true (compatible.mpr splitValue)
    exfalso
    exact Bool.noConfusion (tapeValue.symm.trans trueTape)

theorem graph_from_tape {n : Nat} (large : 2 ≤ n) (edges : List (Fin n × Fin n)) :
    DirectedCyclePaths.graph ⟨n,edgeAdj edges⟩ =
      ⟨n+1,true,edgeAdj (tape large edges)⟩ := by
  have same := adjacent_eq_tape large edges
  unfold DirectedCyclePaths.graph
  have chosen : 2 ≤ (DirectedSplit.Instance.mk n (edgeAdj edges)).n := large
  rw [dite_eq_left chosen]
  exact congrArg (fun a => (HamiltonianEncoding.Instance.mk (n+1) true a)) same

end NPFormal.SplitArcTape
