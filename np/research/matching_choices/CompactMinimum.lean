import CompactContracts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace MatchingChoices
open NPFormal NPFormal.ExactOneMatching
open NPFormal.MatchingPorts (Axis Perfect)
open NPFormal.PermutationMatrix (ExactlyOne)
open NPFormal.MatchingOccurrenceCycle (next previous)

namespace Price

/-- Each position and truth value has an arbitrary list of local colors.
The lower bound needs just four patterns of the truth table. -/
structure Table where
  x : Slots
  y : Slots
  z : Slots
  a : Slots
  b : Slots
  c : Slots
  reject : ¬ live x y z
  first : live a y z
  second : live x b z
  third : live x y c

def Table.cost (t : Table) :=
  t.x.length + t.y.length + t.z.length + t.a.length + t.b.length + t.c.length

def Table.counts (t : Table) :=
  [(outcomes t.a t.y t.z).length,(outcomes t.x t.b t.z).length,(outcomes t.x t.y t.c).length]

theorem baseline (t : Table) : 7 ≤ t.cost :=
  minimum _ _ _ _ _ _ t.reject t.first t.second t.third

theorem multiple_of_count (x y z : Slots) (ok : live x y z)
    (many : (outcomes x y z).length ≠ 1) : multiple x y z := by
  obtain ⟨p,hp⟩ := ok
  have mem : p ∈ outcomes x y z :=
    List.mem_filter.mpr ⟨(complete.2 _ _ _).mpr hp.1,decide_eq_true hp⟩
  apply Classical.byContradiction
  intro single
  have subset : outcomes x y z ⊆ [p] := by
    intro q hq
    have hits := of_decide_eq_true (List.mem_filter.mp hq).2
    exact List.mem_singleton.mpr (Classical.byContradiction (fun diff => single ⟨q,p,hits,hp,diff⟩))
  have nodup : (outcomes x y z).Nodup := complete.1.filter _
  have small := nodup.length_le_of_subset subset
  have large := List.length_pos_of_mem mem
  change (outcomes x y z).length ≤ 1 at small
  omega

theorem strict_table (t : Table) (h : 1 ∉ t.counts) : 9 ≤ t.cost :=
  strict_minimum _ _ _ _ _ _
    (multiple_of_count _ _ _ t.first (fun eq => h (by simp [Table.counts,eq])))
    (multiple_of_count _ _ _ t.second (fun eq => h (by simp [Table.counts,eq])))
    (multiple_of_count _ _ _ t.third (fun eq => h (by simp [Table.counts,eq])))

/-- Possible products over independently supplied one-true inputs. -/
inductive Product : List Table → Nat → Prop where
  | empty : Product [] 1
  | more {t : Table} {ts : List Table} {c n : Nat} :
      c ∈ t.counts → Product ts n → Product (t::ts) (c*n)

def rows (ts : List Table) := (ts.map Table.cost).sum

theorem ordinary (ts : List Table) : 7*ts.length ≤ rows ts := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have := baseline t
    simp only [rows,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

/-- No need to choose in advance which clause supplies a tag. If every
independent input has more than one extension, at least one table must pay
for a second permutation on all three accepted inputs. -/
theorem strict_product (ts : List Table) (h : ¬Product ts 1) :
    0 < ts.length ∧ 7*ts.length + 2 ≤ rows ts := by
  induction ts with
  | nil => exact (h .empty).elim
  | cons t ts ih =>
    have low := baseline t
    have other := ordinary ts
    by_cases one : 1 ∈ t.counts
    · have extra := (ih (fun small => h (.more one small))).2
      simp only [rows,List.length_cons,List.map_cons,List.sum_cons] at *
      omega
    · have extra := strict_table t one
      simp only [rows,List.length_cons,List.map_cons,List.sum_cons] at *
      omega

/-- Each retained free bit has an independent two-choice graph. A
separate multiplier, if present, must support at least two matchings. -/
def branches (q : Perfect) :=
  ∃ u v, q.valid u ∧ q.valid v ∧ u ≠ v

theorem branches_minimum (qs : List Perfect) (h : ∀ q ∈ qs, branches q) :
    2*qs.length ≤ (qs.map Perfect.q).sum ∧
    4*qs.length ≤ (qs.map (fun q => q.rows.length)).sum := by
  induction qs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons q qs ih =>
    obtain ⟨u,v,hu,hv,ne⟩ := h q List.mem_cons_self
    have here := MatchingBinaryMinimum.two_matching_lower_bound q u v hu hv ne
    have rest := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- For strict division, a competitor may either use additional detached
components or ensure a non-unit product on the whole interface. No
assumption about which divisor they choose is needed. -/
theorem optimal (p : Input) (d : Mode) (ts : List Table) (qs : List Perfect)
    (length : ts.length = clauseCount p)
    (independent : ∀ q ∈ qs, branches q)
    (retain : d ≠ .decision → (unused p).length ≤ qs.length)
    (extra : d = .strict → qs.length ≤ (unused p).length → ¬Product ts 1) :
    (target p d).q ≤ 3*ts.length + (qs.map Perfect.q).sum ∧
    (target p d).rows.length ≤ rows ts + (qs.map (fun q => q.rows.length)).sum := by
  obtain ⟨v,r⟩ := dimensions p d
  rw [r,v]
  have free := branches_minimum qs independent
  have base := ordinary ts
  cases d with
  | decision => simp [blocks]; omega
  | exact =>
    have enough := retain (by decide)
    have zero : wide .exact (clauseCount p) = false := rfl
    simp [blocks,zero]
    omega
  | strict =>
    have enough := retain (by decide)
    have step := fun h => strict_product ts (extra rfl h)
    by_cases nz : 0 < clauseCount p
    · have nonzero : clauseCount p ≠ 0 := by omega
      simp only [blocks,wide,show (clauseCount p == 0) = false from beq_eq_false_iff_ne.mpr nonzero]
      simp [nz]
      omega
    · have zero : clauseCount p = 0 := by omega
      simp [blocks,wide,zero]
      omega

theorem x3c (p : Input) (d : Mode) (ts : List Table) (qs : List Perfect)
    (length : ts.length = clauseCount p)
    (independent : ∀ q ∈ qs, branches q)
    (retain : d ≠ .decision → (unused p).length ≤ qs.length)
    (extra : d = .strict → qs.length ≤ (unused p).length → ¬Product ts 1) :
    let dst := (MatchingPorts.x3c (target p d)).cover
    let cost := rows ts + (qs.map (fun q => q.rows.length)).sum
    dst.elements ≤ 3*(3*ts.length + (qs.map Perfect.q).sum) ∧
    dst.rows.length ≤ cost ∧ (dst.rows.map List.length).sum ≤ 3*cost := by
  have bounds := optimal p d ts qs length independent retain extra
  have dim := MatchingPorts.x3c_dimensions (target p d)
  dsimp only
  omega

end Price
end MatchingChoices
