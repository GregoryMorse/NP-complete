import LaminarSupports

/- The ordered support scan used by the laminar Exact Cover ranker. -/

namespace NPFormal.LaminarGreedy

open LaminarSupports

def Live {n : Nat} (columns : List (Support n)) : Prop :=
  ∀ c ∈ columns, ∃ i, c i = true

def Laminar {n : Nat} (columns : List (Support n)) : Prop :=
  ∀ a ∈ columns, ∀ b ∈ columns, below a b ∨ below b a ∨ disjoint a b

/-- Ties may use any order. A strict subset must precede its superset. -/
def Ascending {n : Nat} (columns : List (Support n)) : Prop :=
  columns.Pairwise (fun a b => below b a → a = b)

def belowB {n : Nat} (a b : Support n) : Bool :=
  (List.finRange n).all (fun i => !a i || b i)

theorem below_reflection {n : Nat} (a b : Support n) : belowB a b = true ↔ below a b := by
  constructor
  · intro test i ai
    have hit := List.all_eq_true.mp test i (by simp)
    simpa [ai] using hit
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    cases ai : a i with
    | false => simp [ai]
    | true => simp [ai, h i ai]

def inside {n : Nat} (column : Support n) (blocks : List (Support n)) : List (Support n) :=
  blocks.filter (fun b => belowB b column)

theorem inside_mem {n : Nat} {column b : Support n} {blocks : List (Support n)} :
    b ∈ inside column blocks ↔ b ∈ blocks ∧ below b column := by
  rw [inside, List.mem_filter, below_reflection]

def scan {n : Nat} (blocks : List (Support n)) : List (Support n) → Option (List (Support n))
  | [] => some blocks
  | column :: rest =>
    match inside column blocks with
    | [] => scan (blocks ++ [column]) rest
    | [_] => scan blocks rest
    | _ :: _ :: _ => none

structure Certificate {n : Nat} (seen blocks : List (Support n)) : Prop where
  included : blocks ⊆ seen
  distinct : blocks.Nodup
  apart : ∀ a ∈ blocks, ∀ b ∈ blocks, a ≠ b → disjoint a b
  unique : ∀ c ∈ seen, ∃ b ∈ blocks, below b c ∧ ∀ a ∈ blocks, below a c → a = b

private theorem below_refl {n : Nat} (a : Support n) : below a a := fun _ h => h

private theorem reverse_disjoint {n : Nat} {a b : Support n} (h : disjoint a b) : disjoint b a := by
  intro i bi
  cases ai : a i with
  | false => rfl
  | true =>
    have no := h i ai
    rw [bi] at no
    contradiction

private theorem before {n : Nat} {seen rest : List (Support n)} {c a : Support n}
    (order : Ascending (seen ++ c :: rest)) (member : a ∈ seen) (fits : below c a) : a = c := by
  have pair := (List.pairwise_append.mp order).2.2
  exact pair a member c (by simp) fits

private theorem add_certificate {n : Nat} (seen blocks rest : List (Support n)) (c : Support n)
    (cert : Certificate seen blocks) (laminar : Laminar (seen ++ c :: rest))
    (order : Ascending (seen ++ c :: rest)) (empty : inside c blocks = []) :
    Certificate (seen ++ [c]) (blocks ++ [c]) := by
  have rejects (b : Support n) (member : b ∈ blocks) : ¬ below b c := by
    intro fit
    have hit := inside_mem.mpr ⟨member, fit⟩
    rw [empty] at hit
    exact List.not_mem_nil hit
  have separate (b : Support n) (member : b ∈ blocks) : disjoint b c := by
    have seenB := cert.included member
    have fullB : b ∈ seen ++ c :: rest := List.mem_append.mpr (Or.inl seenB)
    have fullC : c ∈ seen ++ c :: rest := List.mem_append.mpr (Or.inr (by simp))
    rcases laminar b fullB c fullC with fit | reverse | disjointBC
    · exact (rejects b member fit).elim
    · have equal := before order seenB reverse
      exact (rejects b member (by simpa only [equal] using below_refl c)).elim
    · exact disjointBC
  constructor
  · intro b member
    rcases List.mem_append.mp member with old | new
    · exact List.mem_append.mpr (Or.inl (cert.included old))
    · exact List.mem_append.mpr (Or.inr new)
  · apply List.pairwise_append.mpr
    refine ⟨cert.distinct, by simp, ?_⟩
    intro b hb a ha
    have eq : a = c := by simpa using ha
    subst a
    intro eq
    exact rejects b hb (by simpa only [eq] using below_refl c)
  · intro a ha b hb different
    rcases List.mem_append.mp ha with oldA | newA <;>
      rcases List.mem_append.mp hb with oldB | newB
    · exact cert.apart a oldA b oldB different
    · have eq : b = c := by simpa using newB
      subst b
      exact separate a oldA
    · have eq : a = c := by simpa using newA
      subst a
      exact reverse_disjoint (separate b oldB)
    · have eqA : a = c := by simpa using newA
      have eqB : b = c := by simpa using newB
      exact (different (eqA.trans eqB.symm)).elim
  · intro column member
    rcases List.mem_append.mp member with old | new
    · obtain ⟨b, hb, fit, alone⟩ := cert.unique column old
      refine ⟨b, List.mem_append.mpr (Or.inl hb), fit, ?_⟩
      intro a ha ac
      rcases List.mem_append.mp ha with oldA | newA
      · exact alone a oldA ac
      · have eq : a = c := by simpa using newA
        subst a
        have same := before order old ac
        exact (rejects b hb (same ▸ fit)).elim
    · have eq : column = c := by simpa using new
      subst column
      refine ⟨c, List.mem_append.mpr (Or.inr (by simp)), below_refl c, ?_⟩
      intro a ha fit
      rcases List.mem_append.mp ha with old | new
      · exact (rejects a old fit).elim
      · simpa using new

private theorem keep_certificate {n : Nat} (seen blocks : List (Support n)) (c b : Support n)
    (cert : Certificate seen blocks) (one : inside c blocks = [b]) :
    Certificate (seen ++ [c]) blocks := by
  refine ⟨fun _ member => List.mem_append.mpr (Or.inl (cert.included member)),
    cert.distinct, cert.apart, ?_⟩
  intro column member
  rcases List.mem_append.mp member with old | new
  · exact cert.unique column old
  · have eq : column = c := by simpa using new
    subst column
    have hit : b ∈ inside c blocks := by rw [one]; simp
    obtain ⟨hb, fit⟩ := inside_mem.mp hit
    refine ⟨b, hb, fit, ?_⟩
    intro a ha ac
    have matchA := inside_mem.mpr ⟨ha, ac⟩
    rw [one] at matchA
    simpa using matchA

private theorem reject_multiple {n : Nat} (seen blocks rest : List (Support n)) (c a b : Support n)
    (more : List (Support n)) (cert : Certificate seen blocks)
    (two : inside c blocks = a :: b :: more) : ∀ w, ¬ LaminarSupports.holds (seen ++ c :: rest) w := by
  intro w cover
  have am : a ∈ inside c blocks := by rw [two]; simp
  have bm : b ∈ inside c blocks := by rw [two]; simp
  obtain ⟨ha, ac⟩ := inside_mem.mp am
  obtain ⟨hb, bc⟩ := inside_mem.mp bm
  have unique : (inside c blocks).Nodup := cert.distinct.filter _
  rw [two] at unique
  have different : a ≠ b := by
    intro eq
    exact (List.nodup_cons.mp unique).1 (by simp [eq])
  exact split_impossible a b c w ac bc (cert.apart a ha b hb different)
    (cover a (List.mem_append.mpr (Or.inl (cert.included ha))))
    (cover b (List.mem_append.mpr (Or.inl (cert.included hb))))
    (cover c (List.mem_append.mpr (Or.inr (by simp))))

def ScanSpec {n : Nat} (columns : List (Support n)) : Option (List (Support n)) → Prop
  | none => ∀ w, ¬ LaminarSupports.holds columns w
  | some blocks => Certificate columns blocks

private theorem scan_prefix {n : Nat} (rest seen blocks : List (Support n))
    (cert : Certificate seen blocks) (laminar : Laminar (seen ++ rest))
    (order : Ascending (seen ++ rest)) : ScanSpec (seen ++ rest) (scan blocks rest) := by
  induction rest generalizing seen blocks with
  | nil => simpa [scan, ScanSpec] using cert
  | cons c rest ih =>
    have together : (seen ++ [c]) ++ rest = seen ++ c :: rest := by simp [List.append_assoc]
    have nextLaminar : Laminar ((seen ++ [c]) ++ rest) := together.symm ▸ laminar
    have nextOrder : Ascending ((seen ++ [c]) ++ rest) := together.symm ▸ order
    cases cut : inside c blocks with
    | nil =>
      have next := add_certificate seen blocks rest c cert laminar order cut
      simpa only [scan, cut, together] using ih (seen ++ [c]) (blocks ++ [c]) next nextLaminar nextOrder
    | cons b tail =>
      cases tail with
      | nil =>
        have next := keep_certificate seen blocks c b cert cut
        simpa only [scan, cut, together] using ih (seen ++ [c]) blocks next nextLaminar nextOrder
      | cons a more =>
        simpa only [scan, cut, ScanSpec] using reject_multiple seen blocks rest c b a more cert cut

theorem scan_spec {n : Nat} (columns : List (Support n)) (laminar : Laminar columns)
    (order : Ascending columns) : ScanSpec columns (scan [] columns) := by
  have empty : Certificate ([] : List (Support n)) [] := by
    constructor <;> simp
  exact scan_prefix columns [] [] empty laminar order

theorem certified_projects {n : Nat} {columns blocks : List (Support n)}
    (cert : Certificate columns blocks) (live : Live columns) (laminar : Laminar columns) :
    projects columns blocks :=
  laminar_projects columns blocks cert.included laminar cert.apart
    (fun b hb => live b (cert.included hb)) cert.unique

theorem minima_exact {n : Nat} {columns blocks : List (Support n)}
    (cert : Certificate columns blocks) (column : Support n) :
    column ∈ blocks ↔ column ∈ columns ∧ ∀ a ∈ columns, below a column → a = column := by
  constructor
  · intro chosen
    refine ⟨cert.included chosen, ?_⟩
    intro a ha fits
    obtain ⟨b, hb, ba, _⟩ := cert.unique a ha
    obtain ⟨c, _, _, alone⟩ := cert.unique column (cert.included chosen)
    have same := (alone b hb (fun i hit => fits i (ba i hit))).trans
      (alone column chosen (below_refl column)).symm
    have reverse : below column a := same ▸ ba
    funext i
    exact Bool.eq_iff_iff.mpr ⟨fits i, reverse i⟩
  · rintro ⟨member, minimal⟩
    obtain ⟨b, hb, bc, _⟩ := cert.unique column member
    exact (minimal b (cert.included hb) bc) ▸ hb

end NPFormal.LaminarGreedy
