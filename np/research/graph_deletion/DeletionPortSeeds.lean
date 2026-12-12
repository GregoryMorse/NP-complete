import DeletionPortParser
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPortSeeds
open TightCoverBudget (Edges)
open DeletionPortParser (incoming outgoing used initialStep addLeaf pairs)

theorem incoming_mem {m : Nat} (raw : Edges m) (a b : Fin m) : a ∈ incoming raw b ↔ (a,b) ∈ raw := by
  simp [incoming]

theorem outgoing_mem {m : Nat} (raw : Edges m) (a b : Fin m) : b ∈ outgoing raw a ↔ (a,b) ∈ raw := by
  simp [outgoing]

def seed {m : Nat} (raw : Edges m) (a : Fin m) : Option (Fin m × Fin m) :=
  match outgoing raw a with
  | [b] => if (incoming raw a).length = 1 then none else some (a,b)
  | _ => none

def exitOK {m : Nat} (raw : Edges m) (e : Fin m × Fin m) : Bool :=
  decide ((incoming raw e.2).length = 1 ∧ (outgoing raw e.2).length ≠ 1)

theorem seed_shape {m : Nat} {raw : Edges m} {a : Fin m} {e : Fin m × Fin m}
    (hit : seed raw a = some e) : e.1 = a ∧ outgoing raw a = [e.2] ∧ (incoming raw a).length ≠ 1 := by
  cases out : outgoing raw a with
  | nil => simp [seed, out] at hit
  | cons b tail =>
    cases tail with
    | nil =>
      by_cases count : (incoming raw a).length = 1
      · simp [seed, out, count] at hit
      · have id : (a,b) = e := by simpa [seed, out, count] using hit
        subst e
        exact ⟨rfl, rfl, count⟩
    | cons c tail => simp [seed, out] at hit

private theorem unique_member {A : Type} {xs : List A} {a b : A}
    (single : xs.length = 1) (left : a ∈ xs) (right : b ∈ xs) : a = b := by
  cases xs with
  | nil => simp at single
  | cons x tail =>
    cases tail with
    | nil => exact (List.mem_singleton.mp left).trans (List.mem_singleton.mp right).symm
    | cons y ys => simp at single

theorem distinct_ports {m : Nat} {raw : Edges m} {p q : Fin m × Fin m}
    (pSeed : seed raw p.1 = some p) (qSeed : seed raw q.1 = some q)
    (pOK : exitOK raw p = true) (qOK : exitOK raw q = true) (different : p.1 ≠ q.1) :
    p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  have pInfo := (seed_shape pSeed).2
  have qInfo := (seed_shape qSeed).2
  have pExit : (incoming raw p.2).length = 1 ∧ (outgoing raw p.2).length ≠ 1 := of_decide_eq_true pOK
  have qExit : (incoming raw q.2).length = 1 ∧ (outgoing raw q.2).length ≠ 1 := of_decide_eq_true qOK
  have pSingle := pExit.1
  have qSingle := qExit.1
  refine ⟨fun same => pInfo.2 (same.symm ▸ qSingle), fun same => qInfo.2 (same ▸ pSingle), ?_⟩
  intro same
  have pArc : (p.1,p.2) ∈ raw := (outgoing_mem _ _ _).mp (pInfo.1.symm ▸ List.mem_singleton_self _)
  have qArc : (q.1,q.2) ∈ raw := (outgoing_mem _ _ _).mp (qInfo.1.symm ▸ List.mem_singleton_self _)
  have pIncoming := (incoming_mem _ _ _).mpr pArc
  have qIncoming := (incoming_mem _ _ _).mpr qArc
  exact different (unique_member pSingle pIncoming (same.symm ▸ qIncoming))

private theorem unused {m : Nat} {raw seen : Edges m} {e : Fin m × Fin m}
    (current : seed raw e.1 = some e) (valid : exitOK raw e = true)
    (prior : ∀ p ∈ seen, seed raw p.1 = some p ∧ exitOK raw p = true)
    (distinct : ∀ p ∈ seen, e.1 ≠ p.1) : used seen e.1 = false ∧ used seen e.2 = false := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro busy
    obtain ⟨p, mem, hit⟩ := List.any_eq_true.mp busy
    have apart := distinct_ports current (prior p mem).1 valid (prior p mem).2 (distinct p mem)
    exact (of_decide_eq_true hit).elim (distinct p mem) apart.1
  · apply Bool.eq_false_iff.mpr
    intro busy
    obtain ⟨p, mem, hit⟩ := List.any_eq_true.mp busy
    have apart := distinct_ports current (prior p mem).1 valid (prior p mem).2 (distinct p mem)
    exact (of_decide_eq_true hit).elim apart.2.1 apart.2.2

private theorem step {m : Nat} (raw seen : Edges m) (a : Fin m) :
    initialStep raw (some seen) a =
      match seed raw a with
      | none => some seen
      | some e => if exitOK raw e = true ∧ used seen e.1 = false ∧ used seen e.2 = false then
          some (seen ++ [e]) else none := by
  cases out : outgoing raw a with
  | nil => simp [seed, initialStep, out]
  | cons b tail =>
    cases tail with
    | nil => by_cases count : (incoming raw a).length = 1 <;> simp [seed, initialStep, exitOK, out, count, and_assoc]
    | cons c tail => simp [seed, initialStep, out]

private theorem rejected {m : Nat} (raw : Edges m) (labels : List (Fin m)) :
    labels.foldl (initialStep raw) none = none := by
  induction labels with
  | nil => rfl
  | cons a tail ih => exact ih

def proposals {m : Nat} (raw : Edges m) (labels : List (Fin m)) : Edges m := labels.filterMap (seed raw)

private theorem scan {m : Nat} (raw : Edges m) (labels : List (Fin m)) (distinct : labels.Nodup)
    (seen : Edges m) (prior : ∀ p ∈ seen, seed raw p.1 = some p ∧ exitOK raw p = true)
    (outside : ∀ p ∈ seen, p.1 ∉ labels) :
    labels.foldl (initialStep raw) (some seen) =
      if (proposals raw labels).all (exitOK raw) then some (seen ++ proposals raw labels) else none := by
  induction labels generalizing seen with
  | nil => simp [proposals]
  | cons a tail ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp distinct
    have stays : ∀ p ∈ seen, p.1 ∉ tail := fun p mem v => outside p mem (List.mem_cons_of_mem _ v)
    cases hit : seed raw a with
    | none =>
      simpa [List.foldl_cons, step, hit, proposals] using ih unique seen prior stays
    | some e =>
      have label := (seed_shape hit).1
      have current : seed raw e.1 = some e := label.symm ▸ hit
      by_cases legal : exitOK raw e = true
      · have freshPair := unused current legal prior (fun p mem eq => outside p mem
          (List.mem_cons.mpr (Or.inl (eq.symm.trans label))))
        have nextPrior : ∀ p ∈ seen ++ [e], seed raw p.1 = some p ∧ exitOK raw p = true := by
          intro p mem
          rcases List.mem_append.mp mem with old | new
          · exact prior p old
          · have id := List.mem_singleton.mp new
            subst p
            exact ⟨current,legal⟩
        have nextOutside : ∀ p ∈ seen ++ [e], p.1 ∉ tail := by
          intro p mem
          rcases List.mem_append.mp mem with old | new
          · exact stays p old
          · have id := List.mem_singleton.mp new
            subst p
            exact label.symm ▸ fresh
        simp only [List.foldl_cons, step, hit, legal, freshPair.1, freshPair.2, and_self, ite_true]
        rw [ih unique _ nextPrior nextOutside]
        simp [proposals, hit, legal, List.append_assoc]
      · simp [List.foldl_cons, step, hit, legal, rejected, proposals]

theorem seed_scan {m : Nat} (raw : Edges m) :
    (List.finRange m).foldl (initialStep raw) (some []) =
      if (proposals raw (List.finRange m)).all (exitOK raw) then some (proposals raw (List.finRange m)) else none := by
  simpa using scan raw (List.finRange m) (List.nodup_finRange _) [] (by simp) (by simp)

theorem pairs_from_seeds {m : Nat} (raw : Edges m) :
    pairs raw =
      let seeds := proposals raw (List.finRange m)
      if seeds.all (exitOK raw) then
        (seeds.foldl (fun found (a,b) => (outgoing raw b).foldl (addLeaf raw a) found) seeds).mergeSort
          (fun x y => decide (x.1 ≤ y.1))
      else [] := by
  unfold pairs
  rw [seed_scan]
  by_cases legal : (proposals raw (List.finRange m)).all (exitOK raw) = true <;> simp [legal]

theorem pairs_perm {m : Nat} {raw other : Edges m} (same : raw.Perm other) : pairs raw = pairs other := by
  have ins : incoming raw = incoming other := by
    funext v
    unfold incoming
    apply congrArg (fun test => (List.finRange m).filter test)
    funext u
    by_cases inRaw : (u,v) ∈ raw
    · simp [inRaw, same.mem_iff.mp inRaw]
    · have absent : ¬ (u,v) ∈ other := fun present => inRaw (same.mem_iff.mpr present)
      simp [inRaw, absent]
  have outs : outgoing raw = outgoing other := by
    funext v
    unfold outgoing
    apply congrArg (fun test => (List.finRange m).filter test)
    funext u
    by_cases inRaw : (v,u) ∈ raw
    · simp [inRaw, same.mem_iff.mp inRaw]
    · have absent : ¬ (v,u) ∈ other := fun present => inRaw (same.mem_iff.mpr present)
      simp [inRaw, absent]
  have seedStep : initialStep raw = initialStep other := by
    funext known a
    simp only [initialStep, ins, outs]
  have leafStep : addLeaf raw = addLeaf other := by
    funext a known b
    simp only [addLeaf, ins, outs]
  simp only [pairs, seedStep, leafStep, outs]

end NPFormal.DeletionPortSeeds
