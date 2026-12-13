import RankOverlap
import NPFormal.CanonicalColumns
import NPFormal.FiniteModels
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverRank
open NPFormal SteinerBridge FiniteRegions

abbrev Source (p : Cover) := Solutions IndexedExactCover.problem p
abbrev Trees (p : Cover) (c B : Nat) := Solutions problem (net p c B)

def Decides (u d c B : Nat) := ∀ p : Cover,p.elements=u → rank p=d →
    (Nonempty (Source p) ↔ Nonempty (Trees p c B))

/-- The extra component has k independent choices. q is the promised
overall divisor. The correspondence can arbitrarily permute witnesses. -/
def Accounts (u d c B k q : Nat) := ∀ p : Cover,p.elements=u → rank p=d →
    Nonempty (WitnessEquiv (Trees p c B × Fin k) (Source p × Fin q))

variable {u d c B k q : Nat}

theorem impliesDecision (h : Accounts u d c B k q) (hk : 0<k) (hq : 0<q) :
    Decides u d c B := by
  intro p same size
  obtain ⟨eq⟩ := h p same size
  exact ⟨fun ⟨x⟩ => ⟨(eq.decode (x,⟨0,hq⟩)).1⟩,fun ⟨y⟩ => ⟨(eq.encode (y,⟨0,hk⟩)).1⟩⟩

theorem budgetFloor (le : d≤u) (h : Decides u d c B) : cap u d c≤B := by
  unfold cap
  split
  · exact Nat.zero_le _
  · next pos =>
    obtain ⟨w⟩ := (h (Family.table u d u) rfl
      (Family.rankEq _ _ _ (by omega) le (by omega))).mp ⟨⟨_,Family.yes u d⟩⟩
    obtain ⟨eq,high⟩ := Family.allEdges u d w.val w.property.1.1
    have budget : rootCost (p:=Family.table u d u) w.val+incidenceCount w.val*c≤B := w.property.2
    have lower := Nat.add_le_add high (Nat.mul_le_mul_right c (Nat.le_of_eq eq.symm))
    have := Nat.le_trans lower budget
    rw [Nat.mul_add,Nat.mul_one]
    omega

theorem decisionMin (le : d≤u) (h : Decides u d c B) :
    easyPenalty u d≤c ∧ cap u d (easyPenalty u d)≤B := by
  have enough := budgetFloor le h
  have lower : easyPenalty u d≤c := by
    unfold easyPenalty
    split
    · exact Nat.zero_le _
    · next hard =>
      by_cases good : d≤c
      · exact good
      have pos : 0<d := by omega
      have lt : d<u := by omega
      have price : u*(c+1)≤B := by simpa [cap,Nat.ne_of_gt pos] using enough
      have cheap := Family.affordable pos le lt (Nat.lt_of_not_ge good) price
      obtain ⟨x⟩ := (h (Family.table u d d) rfl (Family.rankEq _ _ _ pos le (by omega))).mpr
        ⟨⟨_,cheap⟩⟩
      exact (Family.no u d (by omega) lt x.val x.property).elim
  refine ⟨lower,Nat.le_trans ?_ enough⟩
  unfold cap
  split
  · exact Nat.le_refl _
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right lower _)

def validB (p : Cover) (w : Fin p.rows → Bool) : Bool :=
  (List.finRange p.elements).all (fun e => IndexedExactCover.hits p w e==1)

def allSources (p : Cover) : Enumeration (Source p) :=
  (FiniteModels.filterEnumeration (CanonicalColumns.columns p.rows) (validB p)).map
    ((WitnessEquiv.refl (Fin p.rows → Bool)).restrict _ _ (fun w => by
      change validB p w=true ↔ IndexedExactCover.valid p w
      simp [validB,IndexedExactCover.valid]))

/-- An injection between equally sized finite types must be onto. -/
theorem onto {X Y : Type} (xs : Enumeration X) (ys : Enumeration Y)
    (len : xs.values.length=ys.values.length) (f : X → Y) (inj : ∀ a b,f a=f b → a=b)
    (y : Y) : ∃ x,f x=y := by
  apply Classical.byContradiction
  intro h
  have nd : (y::xs.values.map f).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,xs.nodup.map _ (fun a b ne eq => ne (inj _ _ eq))⟩
    intro m
    obtain ⟨x,_,eq⟩ := List.mem_map.mp m
    exact h ⟨x,eq⟩
  have := nd.length_le_of_subset (l₂:=ys.values) (fun x _ => ys.complete _)
  simp [len] at this
  omega

theorem slotCount {X : Type} (xs : Enumeration X) (x : X)
    (eq : WitnessEquiv (X × Fin k) (X × Fin q)) : k=q := by
  have bound {m n : Nat} (f : WitnessEquiv (X × Fin m) (X × Fin n)) : m≤n := by
    have h := (map_nodup f _ (xs.product (finEnumeration m)).nodup).length_le_of_subset
      (l₂:=(xs.product (finEnumeration n)).values) (fun _ _ => (xs.product (finEnumeration n)).complete _)
    rw [List.length_map,Enumeration.product_length,Enumeration.product_length] at h
    have pos := List.length_pos_of_mem (xs.complete x)
    by_cases small : m≤n
    · exact small
    have := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge small) pos
    simp [finEnumeration] at h
    omega
  exact Nat.le_antisymm (bound eq) (bound eq.symm)

theorem cheapImage {p : Cover} (budget : p.elements*(c+1)≤B) (x : Source p) :
    accepts (net p c B) (encode p x.val) := by
  have h := encode_accepts p c x.val x.property
  exact ⟨h.1,Nat.le_trans h.2 budget⟩

/-- On the disjoint partition all incidence edges are forced. -/
def rigid (u d c B : Nat) (budget : u*(c+1)≤B) :
    WitnessEquiv (Source (Family.table u d u)) (Trees (Family.table u d u) c B) := by
  let p := Family.table u d u
  have fixed (y : Trees p c B) : IndexedExactCover.valid p (decode y.val) ∧ encode p (decode y.val)=y.val := by
    obtain ⟨eq,_⟩ := Family.allEdges u d y.val y.property.1.1
    have up : rootCost (p:=p) y.val≤u := by
      apply Nat.le_trans (Nat.le_of_eq (rootCost_mass (p:=p) y.val))
      have h := mass_le (List.finRange u) (IndexedExactCover.hits p (decode y.val)) (fun _ => 1)
        (by
          intro e _
          rw [← Family.yes u d e]
          apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
          intro r m
          exact List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr
            ⟨(Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1,rfl⟩⟩)
      simpa [mass_const,p] using h
    exact exact_of_tight y.property.1.1 (Nat.le_of_eq eq) up
  exact ⟨fun x => ⟨_,cheapImage (p:=p) budget x⟩,fun y => ⟨_,(fixed y).1⟩,
    fun _ => rfl,fun y => Subtype.ext (fixed y).2⟩

theorem tagMinimum (le : d≤u) (live : d>0 ∨ u=0)
    (h : Accounts u d c B k q) (hk : 0<k) (hq : 0<q) : k=q := by
  have price := budgetFloor le (impliesDecision h hk hq)
  have size : rank (Family.table u d u)=d := by
    rcases live with pos|e
    · exact Family.rankEq _ _ _ pos le (by omega)
    have h' : rank (Family.table u d u)≤u := rankLe _
    omega
  have enough : u*(c+1)≤B := by
    rcases live with pos|e
    · simpa [cap,Nat.ne_of_gt pos] using price
    simp [e]
  obtain ⟨eq⟩ := h _ rfl size
  let iso := rigid u d c B enough
  exact slotCount (allSources _) ⟨_,Family.yes u d⟩
    ((iso.product (WitnessEquiv.refl _)).trans eq)

theorem exactMinimum (le : d≤u) (h : Accounts u d c B k q) (hk : 0<k) (hq : 0<q) :
    d≤c ∧ cap u d d≤B := by
  have price := budgetFloor le (impliesDecision h hk hq)
  have lower : d≤c := by
    by_cases good : d≤c
    · exact good
    have pos : 0<d := by omega
    have available : u*(c+1)≤B := by simpa [cap,Nat.ne_of_gt pos] using price
    have same := tagMinimum le (.inl pos) h hk hq
    subst q
    let p := Family.table u d 0
    have size : rank p=d := Family.rankEq _ _ _ pos le (by omega)
    obtain ⟨eq⟩ := h p rfl size
    let f : Source p × Fin k → Trees p c B × Fin k := fun z =>
      (⟨_,cheapImage (p:=p) available z.1⟩,z.2)
    have inj (a b : Source p × Fin k) (e : f a=f b) : a=b := by
      refine Prod.ext ?_ ?_
      · have fst := congrArg (fun z : Trees p c B × Fin k => decode (p:=p) z.1.val) e
        exact Subtype.ext fst
      have snd := congrArg Prod.snd e
      exact snd
    let ys := (allSources p).product (finEnumeration k)
    let w : Trees p c B := ⟨_,Family.affordable pos le (show 0<u by omega)
      (Nat.lt_of_not_ge good) available⟩
    obtain ⟨z,eq'⟩ := onto ys (ys.map eq.symm) (by simp [Enumeration.map]) f inj (w,⟨0,hk⟩)
    exact (Family.outside (b:=0) pos le z.1.val (congrArg (fun z => z.1.val) eq')).elim
  refine ⟨lower,Nat.le_trans ?_ price⟩
  unfold cap
  split
  · exact Nat.le_refl _
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right lower _)

end CoverRank
