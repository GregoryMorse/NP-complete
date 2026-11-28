import DeletionBlockerOptimum
import NPFormal.UnsignedBoundClauses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionComparatorOptimum
open DeletionBlockerOptimum GadgetSubstitution

def stretch {n : Nat} (addHigh : Bool) (g : List (Fin n)) : List (Fin (n+1)) :=
  (g.map Fin.castSucc) ++ (if addHigh then [Fin.last n] else [])

@[simp] theorem old_ne_high {n : Nat} (i : Fin n) : i.castSucc≠Fin.last n := by
  intro eq
  have key : i.val=n := congrArg Fin.val eq
  exact (Nat.ne_of_lt i.isLt) key

theorem stretch_old {n : Nat} (addHigh : Bool) (g : List (Fin n)) (i : Fin n) :
    i.castSucc∈stretch addHigh g ↔ i∈g := by
  cases addHigh <;> simp [stretch,List.mem_map,Fin.castSucc_inj]

theorem stretch_high {n : Nat} (addHigh : Bool) (g : List (Fin n)) :
    Fin.last n∈stretch addHigh g ↔ addHigh=true := by
  cases addHigh <;> simp [stretch,List.mem_map]

theorem stretch_subset {n : Nat} (b : Bool) {g h : List (Fin n)} (fits : stretch b g⊆stretch b h) : g⊆h :=
  fun i mem => (stretch_old b h i).mp (fits ((stretch_old b g i).mpr mem))

theorem stretch_injective {n : Nat} (b : Bool) : Function.Injective (@stretch n b) := by
  intro g h equal
  have mapped : g.map Fin.castSucc=h.map Fin.castSucc := List.append_cancel_right equal
  clear equal
  induction g generalizing h with
  | nil => cases h <;> simp_all
  | cons g rest ih =>
    cases h with
    | nil => simp at mapped
    | cons h later =>
      simp only [List.map_cons,List.cons.injEq,Fin.castSucc_inj] at mapped
      rw [mapped.1,ih mapped.2]

theorem stretch_simple {n : Nat} (b : Bool) {g : List (Fin n)} (ok : g.Nodup) : (stretch b g).Nodup := by
  have converted : (g.map Fin.castSucc).Nodup := ok.map _ (fun _ _ diff same => diff (Fin.castSucc_inj.mp same))
  cases b
  · simpa [stretch] using converted
  · apply List.pairwise_append.mpr
    refine ⟨converted,by simp,?_⟩
    intro i member j high same
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
    have eq : j=Fin.last n := List.mem_singleton.mp high
    exact old_ne_high v (same.trans eq)

theorem stretch_nonempty {n : Nat} (b : Bool) {g : List (Fin n)} (ok : g≠[]) : stretch b g≠[] := by
  cases g <;> simp_all [stretch]

theorem stretch_antichain {n : Nat} (b : Bool) {gs : Supports n} (ok : Antichain gs) :
    Antichain (gs.map (stretch b)) := by
  refine ⟨ok.distinct.map _ (fun _ _ diff same => diff (stretch_injective b same)),?_,?_⟩
  · intro g h
    obtain ⟨original,mem,rfl⟩ := List.mem_map.mp h
    exact stretch_simple b (ok.simple _ mem)
  · intro g hg h hh sub
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hg
    obtain ⟨b',mb,rfl⟩ := List.mem_map.mp hh
    exact congrArg (stretch b) (ok.minimal a ma b' mb (stretch_subset b sub))

def supports : (n : Nat) → (Fin n → Bool) → Supports n
  | 0,_ => []
  | n+1,digits =>
    let low := supports n (fun i => digits i.castSucc)
    if digits (Fin.last n) then low.map (stretch true)
    else low.map (stretch false) ++ [[Fin.last n]]

theorem nonempty (n : Nat) (digits : Fin n → Bool) : ∀ r∈supports n digits,r≠[] := by
  induction n with
  | zero => simp [supports]
  | succ n ih =>
    intro r found
    unfold supports at found
    split at found
    · obtain ⟨g,member,rfl⟩ := List.mem_map.mp found
      exact stretch_nonempty true (ih _ g member)
    · rcases List.mem_append.mp found with left | last
      · obtain ⟨g,member,rfl⟩ := List.mem_map.mp left
        exact stretch_nonempty false (ih _ g member)
      · simpa only [List.mem_singleton.mp last] using (List.cons_ne_nil (Fin.last n) [])

theorem append_last_support {n : Nat} (gs : Supports n) (ok : Antichain gs)
    (live : ∀ r∈gs,r≠[]) : Antichain (gs.map (stretch false) ++ [[Fin.last n]]) := by
  let left := gs.map (stretch false)
  have leftOK : Antichain left := stretch_antichain false ok
  have noLast (g : List (Fin (n+1))) (member : g∈left) : Fin.last n∉g := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp member
    exact fun found => Bool.false_ne_true ((stretch_high false r).mp found)
  have notEmpty (g : List (Fin (n+1))) (member : g∈left) : g≠[] := by
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp member
    exact stretch_nonempty false (live r h)
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨leftOK.distinct,by simp,?_⟩
    intro g member h single eq
    exact noLast g member (eq.symm ▸ (List.mem_singleton.mp single).symm ▸ List.mem_cons_self)
  · intro g member
    rcases List.mem_append.mp member with before | last
    · exact leftOK.simple g before
    · simp [List.mem_singleton.mp last]
  · intro g mg h mh comparison
    rcases List.mem_append.mp mg with inLeft | final
    · rcases List.mem_append.mp mh with other | endH
      · exact leftOK.minimal g inLeft h other comparison
      · have same : h=[Fin.last n] := List.mem_singleton.mp endH
        exact False.elim (noLast g inLeft (comparison (same.symm ▸ List.mem_cons_self)))
    · have last : g=[Fin.last n] := List.mem_singleton.mp final
      rcases List.mem_append.mp mh with before | endH
      · cases h with
        | nil => exact False.elim (notEmpty _ before rfl)
        | cons i tail =>
          have member : i∈g := comparison List.mem_cons_self
          have same : i=Fin.last n := List.mem_singleton.mp (last ▸ member)
          exact False.elim (noLast _ before (same ▸ List.mem_cons_self))
      · exact (List.mem_singleton.mp endH).trans last.symm

theorem certified (n : Nat) (digits : Fin n → Bool) : Antichain (supports n digits) := by
  induction n with
  | zero => exact ⟨by simp [supports],by simp [supports],by simp [supports]⟩
  | succ n ih =>
    unfold supports
    split
    · exact stretch_antichain true (ih _)
    · exact append_last_support _ (ih _) (nonempty _ _)

theorem borrow_rows {n : Nat} (gs : Supports n) :
    substitute UnsignedBoundClauses.borrow (clauses gs) = clauses (gs.map (stretch false)) := by
  simp [substitute,clauses,stretch,List.map_map,Function.comp_def,substLiteral,
    UnsignedBoundClauses.borrow,Signed.neg]

theorem clause_tape (n : Nat) (digits : Fin n → Bool) :
    clauses (supports n digits)=UnsignedBoundClauses.rows n digits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [supports,UnsignedBoundClauses.rows,←ih,borrow_rows]
    split <;> simp [clauses,stretch,List.map_map,Function.comp_def,UnsignedBoundClauses.high]

theorem minimum (n : Nat) (digits : Fin n → Bool) (f : Formula (Fin n))
    (correct : ∀ w,evaluate .cnf f w=true ↔ BitCodes.encode n w≤BitCodes.encode n digits) :
    (UnsignedBoundClauses.rows n digits).length≤f.length ∧
    ((UnsignedBoundClauses.rows n digits).map List.length).sum≤(f.map List.length).sum ∧
    ClauseCosts.width (UnsignedBoundClauses.rows n digits)≤ClauseCosts.width f := by
  rw [←clause_tape]
  apply size_minimum (certified n digits)
  intro w
  rw [correct,←clause_semantics,clause_tape,UnsignedBoundClauses.valid]

end NPFormal.DeletionComparatorOptimum
