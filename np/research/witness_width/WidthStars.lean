import WidthRigidity
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.WitnessWidth

/-- A pointwise bound, also for inputs that do not attain capacity. -/
theorem dense {s t : Space} {d : Nat} (a : Plan s t d) (i : s.problem.Instance)
    (many : 2^s.bits i < 2*s.count i) (j : t.problem.Instance)
    (enough : s.count i*2^d≤t.count j) :
    t.bits (a.reduction.map i)=s.bits i+d ∧ s.bits i+d≤t.bits j := by
  have lower (x : t.problem.Instance) (paid : s.count i*2^d≤t.count x) : s.bits i+d≤t.bits x := by
    apply Nat.le_of_not_gt
    intro short
    have le := Nat.pow_le_pow_right (by decide : 1≤2) (show t.bits x+1≤s.bits i+d from short)
    rw [Nat.pow_succ,Nat.pow_add] at le
    have small := Nat.mul_lt_mul_of_pos_right many (Nat.two_pow_pos d)
    rw [Nat.mul_assoc] at small
    have cap := Nat.le_trans paid (t.capacity x)
    omega
  exact ⟨Nat.le_antisymm (a.upper i) (lower _ (Nat.le_of_eq (a.counts i).symm)),lower j enough⟩

/-- A nonpositive independent-set threshold and a vertex incident with every
edge suffice. Clearing the center injects all words into solutions times
one bit. The singleton center gives a further pair outside that image. -/
theorem star (p : SubsetDuality.Instance) (loose : p.bound≤0)
    (v : Fin p.graph.n)
    (center : ∀ a b,a≠b → p.graph.adjacent a b=true → a=v ∨ b=v) :
    2^p.graph.n < 2*(subsets .independent).count p := by
  let W := Fin p.graph.n → Bool
  let S := Solutions (SubsetDuality.problem .independent) p
  let clear (w : W) (u : Fin p.graph.n) := if u=v then false else w u
  have ok (w : W) : SubsetDuality.valid .independent p (clear w) := by
    refine ⟨Int.le_trans loose (Int.natCast_nonneg _),?_⟩
    intro a b ne edge both
    rcases center a b ne edge with rfl|rfl <;> simp [clear] at both
  let code (w : W) : S × Bool := (⟨clear w,ok w⟩,w v)
  have inject (w u : W) (same : code w=code u) : w=u := by
    funext j
    by_cases atV : j=v
    · subst j
      exact congrArg Prod.snd same
    have h : clear w j=clear u j :=
      congrFun (congrArg Subtype.val (congrArg Prod.fst same)) j
    simpa [clear,atV] using h
  let centerOnly := fun j => decide (j=v)
  have valid : SubsetDuality.valid .independent p centerOnly := by
    refine ⟨Int.le_trans loose (Int.natCast_nonneg _),?_⟩
    intro a b ne _ both
    exact ne ((of_decide_eq_true both.1).trans (of_decide_eq_true both.2).symm)
  let extra : S × Bool := (⟨centerOnly,valid⟩,false)
  let words := CanonicalColumns.columns p.graph.n
  have distinct : (extra :: words.values.map code).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,words.nodup.map code (fun x y ne eq => ne (inject x y eq))⟩
    intro used
    obtain ⟨w,_,same⟩ := List.mem_map.mp used
    have h : clear w v=centerOnly v :=
      congrFun (congrArg Subtype.val (congrArg Prod.fst same)) v
    simp [clear,centerOnly] at h
  let all := ((subsets .independent).solutions p).product BooleanGadgets.boolEnumeration
  have cap := distinct.length_le_of_subset (l₂:=all.values) (fun x _ => all.complete x)
  erw [List.length_cons,List.length_map,CanonicalColumns.columns_length,
    Enumeration.product_length] at cap
  rw [Nat.mul_comm]
  exact cap

theorem star_optimal {t : Space} {d : Nat} (a : Plan (subsets .independent) t d)
    (p : SubsetDuality.Instance) (loose : p.bound≤0) (v : Fin p.graph.n)
    (center : ∀ x y,x≠y → p.graph.adjacent x y=true → x=v ∨ y=v)
    (j : t.problem.Instance) (enough : (subsets .independent).count p*2^d≤t.count j) :
    t.bits (a.reduction.map p)=p.graph.n+d ∧ p.graph.n+d≤t.bits j :=
  dense a p (star p loose v center) j enough

end NPFormal.WitnessWidth
