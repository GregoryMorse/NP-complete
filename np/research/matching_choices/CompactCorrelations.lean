import CompactMinimum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace MatchingChoices.Joint
open Price

/-- The extension count when position i carries the sole true literal. -/
def ways (t : Table) : Color → Nat
  | 0 => (outcomes t.a t.y t.z).length
  | 1 => (outcomes t.x t.b t.z).length
  | 2 => (outcomes t.x t.y t.c).length

theorem one_extra (t : Table) (i : Color) (hi : ways t i ≠ 1) : 8 ≤ t.cost := by
  have a := positive t.first
  have b := positive t.second
  have c := positive t.third
  unfold Table.cost
  match i with
  | 0 => have := two_ports (multiple_of_count _ _ _ t.first hi); omega
  | 1 => have := two_ports (multiple_of_count _ _ _ t.second hi); omega
  | 2 => have := two_ports (multiple_of_count _ _ _ t.third hi); omega

/-- Distinct one-true patterns share only one port. Two permutations
at each pattern need at least three extra slots above the six ports. -/
theorem one_position (t : Table) (small : t.cost ≤ 8) (i j : Color)
    (hi : ways t i ≠ 1) (hj : ways t j ≠ 1) : i = j := by
  have a := positive t.first
  have b := positive t.second
  have c := positive t.third
  have x := fun h => two_ports (multiple_of_count _ _ _ t.first h)
  have y := fun h => two_ports (multiple_of_count _ _ _ t.second h)
  have z := fun h => two_ports (multiple_of_count _ _ _ t.third h)
  unfold Table.cost at small
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 => have := x hi; have h := y hj; omega
  | 0, 2 => have := x hi; have h := z hj; omega
  | 1, 0 => have := y hi; have h := x hj; omega
  | 1, 2 => have := y hi; have h := z hj; omega
  | 2, 0 => have := z hi; have h := x hj; omega
  | 2, 1 => have := z hi; have h := y hj; omega

variable {W : Type}

/-- W can be the solutions of a single formula. Each column reports
the active position in one clause on each solution, in clause order. -/
abbrev Column (W : Type) := W → Color
abbrev Plan (W : Type) := List (Column W × Table)
def columns (s : Plan W) := s.map Prod.fst
def cost (s : Plan W) := (s.map (fun p => p.2.cost)).sum
def count (s : Plan W) (w : W) := (s.map (fun p => ways p.2 (p.1 w))).prod
def Fixed (cs : List (Column W)) := ∃ f ∈ cs, ∃ i, ∀ w, f w = i

theorem floor (s : Plan W) : 7*s.length ≤ cost s ∧
    (cost s ≤ 7*s.length → ∀ w, count s w = 1) := by
  induction s with
  | nil => simp [cost,count]
  | cons p s ih =>
    have base := baseline p.2
    have low := ih.1
    have step : cost (p::s) = p.2.cost + cost s := rfl
    rw [step,List.length_cons]
    refine ⟨by omega, fun h w => ?_⟩
    have here : ways p.2 (p.1 w) = 1 :=
      Classical.byContradiction fun bad => by have := one_extra _ _ bad; omega
    change ways p.2 (p.1 w) * count s w = 1
    rw [here,ih.2 (by omega) w, Nat.one_mul]

theorem necessary (s : Plan W) (w₀ : W) (strict : ∀ w, count s w ≠ 1) :
    7*(columns s).length+1 ≤ cost s ∧
    (cost s ≤ 7*(columns s).length+1 → Fixed (columns s)) := by
  simp only [columns,List.length_map]
  induction s with
  | nil => exact (strict w₀ rfl).elim
  | cons p s ih =>
    have base := baseline p.2
    have low := (floor s).1
    have step : cost (p::s) = p.2.cost + cost s := rfl
    have jump : ¬ cost (p::s) ≤ 7*(p::s).length :=
      fun small => strict w₀ ((floor _).2 small w₀)
    refine ⟨by omega, fun tight => ?_⟩
    rw [step,List.length_cons] at tight
    by_cases h : p.2.cost ≤ 7
    · have tail : ∀ w, count s w ≠ 1 := by
        intro w eq
        have here : ways p.2 (p.1 w) = 1 :=
          Classical.byContradiction fun bad => by have := one_extra _ _ bad; omega
        apply strict w
        change ways p.2 (p.1 w) * count s w = 1
        rw [here,eq,Nat.one_mul]
      obtain ⟨f,mem,forced⟩ := (ih tail).2 (by omega)
      exact ⟨f,List.mem_cons_of_mem _ mem,forced⟩
    · have here (w : W) : ways p.2 (p.1 w) ≠ 1 := by
        intro eq
        apply strict w
        change ways p.2 (p.1 w) * count s w = 1
        rw [eq,(floor s).2 (by omega) w,Nat.one_mul]
      exact ⟨p.1,List.mem_cons_self,p.1 w₀,fun w =>
        one_position _ (by omega) _ _ (here w) (here w₀)⟩

/-- Local decision correctness includes all five rejected inputs,
even if none of them is reachable in the chosen set of patterns. -/
def rejects (t : Table) : Prop :=
  (outcomes t.a t.b t.z).length = 0 ∧ (outcomes t.a t.y t.c).length = 0 ∧
  (outcomes t.x t.b t.c).length = 0 ∧ (outcomes t.a t.b t.c).length = 0

def clean (t : Table) : Prop :=
  (t.x ++ t.a).Nodup ∧ (t.y ++ t.b).Nodup ∧ (t.z ++ t.c).Nodup

def sound (s : Plan W) := ∀ p ∈ s, rejects p.2 ∧ clean p.2

theorem live_iff (x y z : Slots) : live x y z ↔ 0 < (outcomes x y z).length := by
  constructor
  · rintro ⟨p,h⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr
      ⟨(complete.2 _ _ _).mpr h.1,decide_eq_true h⟩ : p ∈ outcomes x y z)
  · intro h
    obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos h
    exact ⟨p,of_decide_eq_true (List.mem_filter.mp hp).2⟩

/-- All true slots are 0. For a known active position i, give that
position only 1 when false and give the others both 1 and 2. -/
def makeTable (x y z : Slots) (lo : (outcomes x y z).length = 0)
    (u : 0 < (outcomes [0] y z).length)
    (v : 0 < (outcomes x [0] z).length)
    (w : 0 < (outcomes x y [0]).length) : Table :=
  ⟨x,y,z,[0],[0],[0],fun h => by have := (live_iff _ _ _).mp h; omega,
   (live_iff _ _ _).mpr u,(live_iff _ _ _).mpr v,(live_iff _ _ _).mpr w⟩

def plain := makeTable [1] [1,2] [2] (by decide) (by decide) (by decide) (by decide)
def wideTable := makeTable [1,2] [1,2] [1,2] (by decide) (by decide) (by decide) (by decide)
def selective : Color → Table
  | 0 => makeTable [1] [1,2] [1,2] (by decide) (by decide) (by decide) (by decide)
  | 1 => makeTable [1,2] [1] [1,2] (by decide) (by decide) (by decide) (by decide)
  | 2 => makeTable [1,2] [1,2] [1] (by decide) (by decide) (by decide) (by decide)

instance (t : Table) : Decidable (rejects t) := by unfold rejects; infer_instance
instance (t : Table) : Decidable (clean t) := by unfold clean; infer_instance

theorem profiles :
    (plain.cost = 7 ∧ rejects plain ∧ clean plain ∧ ∀ i, ways plain i = 1) ∧
    (wideTable.cost = 9 ∧ rejects wideTable ∧ clean wideTable ∧ ∀ i, ways wideTable i = 2) ∧
    (∀ i, (selective i).cost = 8 ∧ rejects (selective i) ∧ clean (selective i) ∧
      ∀ j, ways (selective i) j = if i = j then 2 else 1) := by decide +kernel

def Attain (cs : List (Column W)) (extra : Nat) :=
  ∃ s : Plan W, columns s = cs ∧ sound s ∧ cost s = 7*cs.length + extra ∧
    ∀ w, count s w = 2

theorem append_plain (cs : List (Column W)) (f : Column W) (t : Table)
    (ht : rejects t ∧ clean t) (two : ∀ w, ways t (f w) = 2) :
    Attain (f :: cs) (t.cost-7) := by
  let tail : Plan W := cs.map fun g => (g,plain)
  have prices : cost tail = 7*cs.length := by
    induction cs with
    | nil => rfl
    | cons g cs ih =>
      simp only [tail, cost, List.map_cons,List.sum_cons,List.length_cons,profiles.1.1] at *
      omega
  have ones (w : W) : count tail w = 1 :=
    (floor tail).2 (by simp [prices,tail]) w
  refine ⟨(f,t)::tail,by simp [columns,tail,Function.comp_def],?_,?_,?_⟩
  · intro p mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ht
    · obtain ⟨g,_,rfl⟩ := List.mem_map.mp m
      exact ⟨profiles.1.2.1,profiles.1.2.2.1⟩
  · have := baseline t
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons] at prices ⊢
    omega
  · intro w
    have h := ones w
    simp only [count,List.map_cons,List.prod_cons,two] at h ⊢
    rw [h,Nat.mul_one]

theorem forced (cs : List (Column W)) (h : Fixed cs) : Attain cs 1 := by
  induction cs with
  | nil => simp [Fixed] at h
  | cons f cs ih =>
    obtain ⟨g,mem,i,eq⟩ := h
    rcases List.mem_cons.mp mem with rfl | mem
    · have good := profiles.2.2 i
      have tag := append_plain cs g (selective i) ⟨good.2.1,good.2.2.1⟩
        (fun w => by simp [eq,good.2.2.2])
      simpa only [good.1] using tag
    · obtain ⟨s,col,ok,size,two⟩ := ih ⟨g,mem,i,eq⟩
      refine ⟨(f,plain)::s,?_,?_,?_,?_⟩
      · simp [columns] at col ⊢
        exact col
      · intro p m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨profiles.1.2.1,profiles.1.2.2.1⟩
        · exact ok p m
      · simp only [cost,List.map_cons,List.sum_cons,List.length_cons,profiles.1.1] at size ⊢
        omega
      · intro w
        simp only [count,List.map_cons,List.prod_cons,profiles.1.2.2.2,Nat.one_mul]
        exact two w

theorem general (cs : List (Column W)) (nonempty : cs ≠ []) : Attain cs 2 := by
  cases cs with
  | nil => contradiction
  | cons f cs =>
    have good := profiles.2.1
    have tag := append_plain cs f wideTable ⟨good.2.1,good.2.2.1⟩ (fun w => good.2.2.2 _)
    simpa only [good.1] using tag

theorem sharp (cs : List (Column W)) (w₀ : W) : Attain cs 1 ↔ Fixed cs := by
  constructor
  · rintro ⟨s,rfl,_,costEq,strict⟩
    exact (necessary s w₀ (fun w => by rw [strict]; decide)).2 (Nat.le_of_eq costEq)
  · exact forced cs

end MatchingChoices.Joint
