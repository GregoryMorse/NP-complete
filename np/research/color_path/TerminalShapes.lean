import TerminalMask
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def inside (e : Nat × Nat) := decide (6 ≤ e.1)
def core (es : Graph) := es.filter inside
def border (es : Graph) := es.filter (fun e => !(inside e))
def pairs : Graph := [(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)]

def subsets : Graph → List Graph
  | [] => [[]]
  | e::t => let ts := subsets t; ts ++ ts.map (e :: ·)

theorem subset_filter (es : Graph) (p : Nat × Nat → Bool) : es.filter p ∈ subsets es := by
  induction es with
  | nil => simp [subsets]
  | cons e t ih =>
    cases h : p e <;> simp [h,subsets,ih]

theorem sum_parts {es : Graph} (h : Simple 4 es) :
    (slots 4 |>.map (degree es)).sum = es.length + (core es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have prev := ih ⟨(List.nodup_cons.mp h.1).2,fun x m => h.2 x (List.mem_cons_of_mem _ m)⟩
    have mem : e ∈ pool 4 := in_pool.mpr (h.2 _ (by simp))
    have step : (slots 4).countP (fun i => touch i e) = 1 + if inside e then 1 else 0 := by
      exact (by decide : ∀ a ∈ pool 4, (slots 4).countP (fun i => touch i a) =
        1 + if inside a then 1 else 0) _ mem
    rw [mass_step,prev,step,List.length_cons]
    unfold core
    cases z : inside e <;> simp [z] <;> omega

theorem degree_parts (es : Graph) (i : Nat) :
    degree (border es) i + degree (core es) i = degree es i := by
  unfold degree border core
  induction es with
  | nil => rfl
  | cons e t ih =>
    cases z : inside e <;> simp [z,List.countP_cons] <;> omega

theorem core_as_subset {es : Graph} (h : Simple 4 es) :
    ∃ g ∈ subsets pairs, g.Perm (core es) := by
  let chosen := fun e => decide (e ∈ core es)
  refine ⟨pairs.filter chosen,subset_filter _ _,?_⟩
  apply (List.perm_ext_iff_of_nodup
    ((by decide : pairs.Nodup).sublist List.filter_sublist) (h.1.sublist List.filter_sublist)).mpr
  intro e
  rw [List.mem_filter]
  simp only [chosen,decide_eq_true_eq,and_iff_right_iff_imp]
  refine ⟨fun z => z.2, fun m => ⟨?_,m⟩⟩
  have yes := List.mem_filter.mp m
  exact (by decide : ∀ x ∈ pool 4, inside x = true → x ∈ pairs)
    _ (in_pool.mpr (h.2 _ yes.1)) yes.2

theorem eight_degrees {es : Graph} {b : Row} (h : Simple 4 es)
    (ok : Decision (slots 4) es b) (cost : es.length ≤ 8) :
    (core es).length = 4 ∧ degree es 2 = 0 ∧ (∀ i ∈ slots 4, degree es i = 3) := by
  have high (i : Nat) (m : i ∈ slots 4) : 3 ≤ degree es i := by
    apply Nat.le_of_not_gt
    intro low
    have ge := vertex_minimum (h.fits.trimmed i) (ok.peel h.fits m (by omega))
    rw [List.length_erase_of_mem m] at ge
    contradiction
  have x := high 6 (by decide)
  have y := high 7 (by decide)
  have z := high 8 (by decide)
  have t := high 9 (by decide)
  have ports := port_bound h.fits ok
  have lower := degree_bound [0,1,2,3,4,5,6,7,8,9] (by decide) es
  have sum := sum_parts h
  change ([6,7,8,9].map (degree es)).sum = _ at sum
  simp only [List.map_cons,List.sum_cons,List.sum_nil] at lower sum
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  have := slot_mem.mp hi
  rcases (show i=6 ∨ i=7 ∨ i=8 ∨ i=9 by omega) with rfl|rfl|rfl|rfl <;> omega

def permitted (g : Graph) (shade : Nat → Bool) (v : Nat) (c : Color) : Bool :=
  c == 2 || degree g v == 3 || (degree g v == 2 && c == bit (shade v))

def palette (a b c d : Bool) (v : Nat) :=
  if v=6 then a else if v=7 then b else if v=8 then c else d

def usable (g : Graph) (shade : Nat → Bool) (f : Word) : Bool :=
  legal g f && (slots 4).all (fun v => permitted g shade v (f v))

theorem four_patterns : ∀ g ∈ subsets pairs, g.length=4 → ∀ a b c d : Bool,
    (extend (slots 4) (base (false,false,false))).any (usable g (palette a b c d)) = true := by
  decide +kernel

theorem paint_inside (g : Graph) (subset : g ∈ subsets pairs) (size : g.length=4)
    (shade : Nat → Bool) : ∃ f : Word, legal g f = true ∧
    ∀ v ∈ slots 4, permitted g shade v (f v) = true := by
  obtain ⟨f,_,yes⟩ := List.any_eq_true.mp (four_patterns _ subset size
    (shade 6) (shade 7) (shade 8) (shade 9))
  obtain ⟨valid,allowed⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨f,valid,?_⟩
  intro v m
  have law := List.all_eq_true.mp allowed v m
  have := slot_mem.mp m
  rcases (show v=6 ∨ v=7 ∨ v=8 ∨ v=9 by omega) with rfl|rfl|rfl|rfl <;> exact law

end TernaryColor
