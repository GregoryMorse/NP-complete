import PackFiveChecks
import PackFiveSound
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed

namespace Five
variable {es g : Graph} {b : Row}

theorem split_subsets (p q : Graph) (m : g ∈ subsets (p++q)) :
    ∃ a ∈ subsets p, ∃ t ∈ subsets q, g = a ++ t := by
  induction p generalizing g with
  | nil => exact ⟨[],by simp [subsets],g,m,rfl⟩
  | cons e p ih =>
    rw [List.cons_append,subsets,List.mem_append] at m
    rcases m with k|k
    · obtain ⟨a,u,t,v,rfl⟩ := ih k
      exact ⟨_,List.mem_append_left _ u,t,v,rfl⟩
    · obtain ⟨l,ml,rfl⟩ := List.mem_map.mp k
      obtain ⟨a,u,t,v,rfl⟩ := ih ml
      exact ⟨e::a,List.mem_append_right _ (List.mem_map.mpr ⟨a,u,rfl⟩),t,v,rfl⟩

theorem checked (m : g ∈ subsets links5) : check g = true := by
  obtain ⟨a,p,t,q,rfl⟩ := split_subsets front rear m
  exact List.all_eq_true.mp (List.all_eq_true.mp frontOk _ p) _ q

theorem pick_core (h : Simple 5 es) : ∃ g ∈ subsets links5, g.Perm (core es) := by
  let chosen := fun e => decide (e ∈ core es)
  refine ⟨links5.filter chosen,subset_filter _ _,?_⟩
  apply (List.perm_ext_iff_of_nodup
    ((by decide : links5.Nodup).sublist List.filter_sublist) (h.1.sublist List.filter_sublist)).mpr
  intro e
  rw [List.mem_filter]
  simp only [chosen,decide_eq_true_eq]
  refine ⟨fun z => z.2, fun m => ⟨?_,m⟩⟩
  have yes := List.mem_filter.mp m
  exact (by decide : ∀ x ∈ pool 5, inside x = true → x ∈ links5)
    _ (in_pool.mpr (h.2 _ yes.1)) yes.2

theorem degrees (h : Simple 5 es) :
    ((slots 5).map (degree es)).sum = es.length + (core es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have prev := ih ⟨(List.nodup_cons.mp h.1).2,fun x m => h.2 x (List.mem_cons_of_mem _ m)⟩
    have mem : e ∈ pool 5 := in_pool.mpr (h.2 _ (by simp))
    have step : (slots 5).countP (fun i => touch i e) = 1 + if inside e then 1 else 0 := by
      exact (by decide : ∀ a ∈ pool 5, (slots 5).countP (fun i => touch i a) =
        1 + if inside a then 1 else 0) _ mem
    rw [mass_step,prev,step,List.length_cons]
    unfold core
    cases z : inside e <;> simp [z] <;> omega

theorem profile (h : Simple 5 es) (sat : Decision (slots 5) es b)
    (dense : Dense (slots 5) es) (small : es.length ≤ 10) :
    es.length=10 ∧ ∃ x, ((x=0 ∧ (core es).length=5) ∨ (x ∈ slots 5 ∧ (core es).length=6)) ∧
      ∀ v ∈ slots 5, degree es v = if v=x then 4 else 3 := by
  have a := dense 6 (by decide)
  have c := dense 7 (by decide)
  have d := dense 8 (by decide)
  have e := dense 9 (by decide)
  have f := dense 10 (by decide)
  have ports := port_bound h.fits sat
  have info := degree_bound [0,1,3,4,5,6,7,8,9,10] (by decide) es
  have sum := degrees h
  change ([6,7,8,9,10].map (degree es)).sum = _ at sum
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at info sum
  refine ⟨by omega,?_⟩
  have cases' : (core es).length=5 ∨ degree es 6=4 ∨ degree es 7=4 ∨
      degree es 8=4 ∨ degree es 9=4 ∨ degree es 10=4 := by omega
  rcases cases' with left|six|seven|eight|nine|ten
  · refine ⟨0,Or.inl ⟨rfl,left⟩,?_⟩
    change ∀ v ∈ [6,7,8,9,10], _
    simp [List.forall_mem_cons]; omega
  · refine ⟨6,Or.inr ⟨by decide,by omega⟩,?_⟩
    change ∀ v ∈ [6,7,8,9,10], _
    simp [List.forall_mem_cons]; omega
  · refine ⟨7,Or.inr ⟨by decide,by omega⟩,?_⟩
    change ∀ v ∈ [6,7,8,9,10], _
    simp [List.forall_mem_cons]; omega
  · refine ⟨8,Or.inr ⟨by decide,by omega⟩,?_⟩
    change ∀ v ∈ [6,7,8,9,10], _
    simp [List.forall_mem_cons]; omega
  · refine ⟨9,Or.inr ⟨by decide,by omega⟩,?_⟩
    change ∀ v ∈ [6,7,8,9,10], _
    simp [List.forall_mem_cons]; omega
  · refine ⟨10,Or.inr ⟨by decide,by omega⟩,?_⟩
    change ∀ v ∈ [6,7,8,9,10], _
    simp [List.forall_mem_cons]; omega

def ports (es : Graph) := (slots 5).flatMap (row es)

theorem port_mem (h : Simple 5 es) (a : Nat × Nat) :
    a ∈ ports es ↔ a ∈ es ∧ a.1 < 6 := by
  rw [ports,List.mem_flatMap]
  constructor
  · rintro ⟨v,_,m⟩
    have := row_mem.mp m
    exact ⟨this.1,this.2.1⟩
  · rintro ⟨m,lt⟩
    exact ⟨a.2,slot_mem.mpr (h.2 _ m).2,row_mem.mpr ⟨m,lt,rfl⟩⟩

theorem links_size (h : Simple 5 es) (v : Nat) (m : v ∈ slots 5) :
    (links es v).length = degree (border es) v := by
  let keep := (border es).filter (touch v)
  have same : (row es v).Perm keep := by
    apply (List.perm_ext_iff_of_nodup (row_clean es v)
      ((h.1.sublist List.filter_sublist).sublist List.filter_sublist)).mpr
    intro a
    simp only [row_mem,keep,border,List.mem_filter,inside,Bool.not_eq_true',decide_eq_false_iff_not,
      touch,Bool.or_eq_true,beq_iff_eq]
    have := slot_mem.mp m
    grind
  simpa [row,keep,degree,List.countP_eq_length_filter] using same.length_eq

theorem port_length (h : Simple 5 es) : (ports es).length + (core es).length = es.length := by
  have same : (ports es).Perm (border es) := by
    have nd : (ports es).Nodup := by
      apply List.pairwise_flatMap.mpr
      refine ⟨fun v _ => row_clean es v,?_⟩
      apply List.Pairwise.imp _ h.fits.1
      intro i j ne e me f mf eq
      have left := (row_mem.mp me).2.2
      have right := (row_mem.mp mf).2.2
      exact ne (left.symm.trans ((congrArg Prod.snd eq).trans right))
    apply (List.perm_ext_iff_of_nodup nd (h.1.sublist List.filter_sublist)).mpr
    intro a
    simp [port_mem h,border,inside]
  rw [same.length_eq]
  unfold border core
  clear h same
  induction es with
  | nil => rfl
  | cons a t ih => cases z : inside a <;> simp [z] <;> omega

theorem owners (h : Simple 5 es) (perm : g.Perm (core es)) (x : Nat)
    (eq : ∀ v ∈ slots 5, degree es v = if v=x then 4 else 3) :
    (ports es).map Prod.snd = positions g x := by
  rw [ports,List.map_flatMap,positions]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v m
  have size := links_size h v m
  have degreeSum := degree_parts es v
  have deg : degree g v = degree (core es) v := perm.countP_eq _
  have law := eq v m
  have le : (links es v).length = (if v=x then 4 else 3) - degree g v := by omega
  simp only [row,List.map_map,Function.comp_def,List.map_const',le]

end Five
end TernaryColor.Packed
