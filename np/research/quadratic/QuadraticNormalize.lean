import QuadraticBridge
import QuadraticMonomials
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.QuadraticNormalize
open IntegerSums QuadraticMonomials

def coefficient {n : Nat} (p : Polynomial n) (key : Key n) : Int :=
  total p (fun (k,c) => delta k c key)

theorem coefficient_cons {n : Nat} (p : Polynomial n) (k : Key n) (c : Int) :
    coefficient ((k,c)::p) = fun j => delta k c j+coefficient p j := rfl

def pairKeys {n : Nat} (p : Polynomial n) : List (Pair n) :=
  p.filterMap (fun t => match t.1 with | .quadratic k => some k | _ => none)

def before {n : Nat} (a b : Pair n) : Bool :=
  decide (a.first.val<b.first.val ∨ a.first=b.first ∧ a.second.val≤b.second.val)

def orderedPairs {n : Nat} (p : Polynomial n) : List (Pair n) :=
  (pairKeys p).eraseDups.mergeSort before

private theorem dedup {A : Type} [BEq A] [LawfulBEq A] (xs : List A) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a::rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,dedup (rest.filter fun b => !(b==a))⟩
    intro present
    have conflicting := (List.mem_filter.mp (List.mem_eraseDups.mp present)).2
    simp at conflicting
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem ordered_pairs_nodup {n : Nat} (p : Polynomial n) : (orderedPairs p).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (dedup _)

theorem ordered_pairs_sorted {n : Nat} (p : Polynomial n) :
    (orderedPairs p).Pairwise (fun a b => before a b=true) := by
  apply List.pairwise_mergeSort
  · intro a b c ab bc
    simp only [before,decide_eq_true_eq] at ab bc ⊢
    rcases ab with h|⟨h,i⟩ <;> rcases bc with j|⟨j,k⟩
    · exact Or.inl (Nat.lt_trans h j)
    · exact Or.inl (j ▸ h)
    · exact Or.inl (h.symm ▸ j)
    · exact Or.inr ⟨h.trans j,Nat.le_trans i k⟩
  · intro a b
    simp only [before,Bool.or_eq_true,decide_eq_true_eq]
    by_cases same : a.first=b.first
    · rcases Nat.le_total a.second.val b.second.val with ab|ba
      · exact Or.inl (Or.inr ⟨same,ab⟩)
      · exact Or.inr (Or.inr ⟨same.symm,ba⟩)
    · have distinct : a.first.val≠b.first.val := fun h => same (Fin.ext h)
      omega

theorem ordered_pairs_cover {n : Nat} (p : Polynomial n) (k : Pair n) (c : Int)
    (h : (.quadratic k,c)∈p) : k∈orderedPairs p := by
  apply (List.mergeSort_perm _ _).mem_iff.mpr
  apply List.mem_eraseDups.mpr
  exact List.mem_filterMap.mpr ⟨(.quadratic k,c),h,rfl⟩

def keys {n : Nat} (qs : List (Pair n)) : List (Key n) :=
  .constant :: ((List.finRange n).map Key.linear ++ qs.map Key.quadratic)

theorem keys_nodup {n : Nat} (qs : List (Pair n)) (unique : qs.Nodup) : (keys qs).Nodup := by
  have linear : ((List.finRange n).map Key.linear).Nodup :=
    (List.nodup_finRange n).map _ (fun _ _ h equal => h (Key.linear.inj equal))
  have quadratic : (qs.map Key.quadratic).Nodup :=
    unique.map _ (fun _ _ h equal => h (Key.quadratic.inj equal))
  simp [keys,List.nodup_append,linear,quadratic]

theorem keys_cover {n : Nat} (p : Polynomial n) (k : Key n) (c : Int) (h : (k,c)∈p) :
    k∈keys (orderedPairs p) := by
  cases k with
  | constant => simp [keys]
  | linear i => simp [keys,List.mem_map]
  | quadratic q =>
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨q,ordered_pairs_cover p q c h,rfl⟩))

theorem dot_coefficients {n : Nat} (p : Polynomial n) (inventory : List (Key n))
    (unique : inventory.Nodup) (covers : ∀ k c,(k,c)∈p → k∈inventory) (w : Fin n → Bool) :
    dot inventory (coefficient p) (Key.active w)=eval p w := by
  induction p with
  | nil =>
    exact total_zero inventory _ (fun k _ => Int.zero_mul _)
  | cons term rest ih =>
    obtain ⟨key,c⟩ := term
    have head := covers key c List.mem_cons_self
    have tail := ih (fun k v h => covers k v (List.mem_cons_of_mem _ h))
    rw [coefficient_cons,dot_add,dot_point inventory unique key head,tail]
    rfl

def pack {n : Nat} (p : Polynomial n) (qs : List (Pair n)) : List (QuadraticBridge.Term n) :=
  qs.filterMap fun k =>
    let c := coefficient p (.quadratic k)
    if h : c=0 then none else some ⟨k.first,k.second,c,k.ordered,h⟩

def output {n : Nat} (p : Polynomial n) : QuadraticBridge.Instance :=
  ⟨n,(fun i => coefficient p (.linear i)),pack p (orderedPairs p),coefficient p .constant,0⟩

theorem pack_eval {n : Nat} (p : Polynomial n) (qs : List (Pair n)) (w : Fin n → Bool) :
    total (pack p qs) (fun t => t.coefficient*bit (w t.first && w t.second)) =
      dot qs (fun q => coefficient p (.quadratic q)) (fun q => w q.first && w q.second) := by
  induction qs with
  | nil => rfl
  | cons k ks ih =>
    unfold pack at *
    rw [List.filterMap_cons]
    by_cases zero : coefficient p (.quadratic k)=0
    · simp [dite_eq_left zero,dot,total,zero] at *
      exact ih
    · simp only [dite_eq_right zero]
      change coefficient p (.quadratic k)*bit (w k.first && w k.second)+
        total _ (fun t : QuadraticBridge.Term n => t.coefficient*bit (w t.first && w t.second)) =
          coefficient p (.quadratic k)*bit (w k.first && w k.second)+_
      rw [ih]
      rfl

theorem total_get {A : Type} (xs : List A) (f : A → Int) :
    total (List.finRange xs.length) (fun i => f (xs.get i))=total xs f := by
  have listed : List.ofFn xs.get=xs := List.ofFn_getElem
  rw [total,List.finRange,List.map_ofFn]
  change (List.ofFn (f ∘ xs.get)).sum = (xs.map f).sum
  rw [← List.map_ofFn,listed]

theorem normalize_value {n : Nat} (p : Polynomial n) (w : Fin n → Bool) :
    QuadraticBridge.value (output p) w=eval p w := by
  have grouped := dot_coefficients p (keys (orderedPairs p)) (keys_nodup _ (ordered_pairs_nodup p))
    (keys_cover p) w
  have products := pack_eval p (orderedPairs p) w
  let terms := pack p (orderedPairs p)
  let weight := fun t : QuadraticBridge.Term n => t.coefficient*bit (w t.first && w t.second)
  change coefficient p .constant + dot (List.finRange n) (fun i => coefficient p (.linear i)) w +
    total (List.finRange terms.length) (fun i => weight (terms.get i)) = eval p w
  rw [total_get]
  change coefficient p .constant + dot (List.finRange n) (fun i => coefficient p (.linear i)) w +
    total (pack p (orderedPairs p)) (fun t => t.coefficient*bit (w t.first && w t.second)) = eval p w
  rw [products]
  have expand : dot (keys (orderedPairs p)) (coefficient p) (Key.active w) =
      coefficient p .constant + dot (List.finRange n) (fun i => coefficient p (.linear i)) w +
        dot (orderedPairs p) (fun q => coefficient p (.quadratic q)) (fun q => w q.first && w q.second) := by
    simp [keys,dot,total,List.sum_append,List.map_map,Function.comp_def,bit,Int.add_assoc] <;> rfl
  exact expand.symm.trans grouped

end NPFormal.QuadraticNormalize
