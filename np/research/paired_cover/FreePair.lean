import IndependentBlocks
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover.FreePair
open ClauseFrontier Blocks
variable {n : Nat}

/-- The factor-two bit is a product with one unconstrained Boolean. -/
def free : CNF := ⟨1,[]⟩

theorem point : free.Satisfied (fun _ => false) := by
  apply (MaxSatBridge.all_hits _ _).mpr
  intro r h
  cases h

theorem empty : rows free=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨_,h,_⟩ := (LocalTupleClauses.normalized_member free r).mp ((reduce_spec _).1 hr)
  cases h

theorem unit_price : (supports free).length=1 ∧ ClauseFrontier.occurrences (supports free)=2 ∧
    width (supports free)=2 := by
  unfold supports raw
  rw [empty]
  exact ⟨rfl,rfl,rfl⟩

theorem unit_optimal : Optimal (supports free) := by
  intro ys same
  have cert := unate free (fun _ => false) (by rw [empty]; intro r h; cases h)
  have best := semantic_optimum free ys cert (fun w => (same w).symm)
  exact ⟨best.count,best.mass,best.widest⟩

theorem emitted (p : CNF) : CNFIndependentTag.emit p=formula p free := by
  open GadgetSubstitution in
    have copy (l : Literal p.n) :
        (let t := substLiteral (fun i : Fin p.n => (⟨i.castSucc,true⟩ : Signed (Fin (p.n+1))))
          ⟨l.index,l.positive⟩
         (⟨t.var,t.positive⟩ : Literal (p.n+1)))=left 1 l := by
      rcases l with ⟨i,b⟩
      cases b <;> rfl
    simp [CNFIndependentTag.emit,FiniteCNF.formula,CNFIndependentTag.signed,CNFFreeBit.rows,
      substitute,formula,combine,free,List.map_map,Function.comp_def,copy]
    exact (List.append_nil _).symm

theorem product (p : CNF) (w : Word (p.n+1)) :
    accepts (supports (CNFIndependentTag.emit p)) w ↔
      accepts (combine (supports p) (supports free)) w := by
  have eq : supports (CNFIndependentTag.emit p)=supports (formula p free) := by
    have e := emitted p
    have same {t u : CNF} (h : t=u) : HEq (supports t) (supports u) := by cases h; rfl
    exact eq_of_heq (same e)
  exact (iff_of_eq (congrArg (fun t : Tape (p.n+1) => accepts t w) eq)).trans (transfer p free w)

def attach (xs : Tape n) : Tape (n+1) := combine xs (supports free)

theorem attach_price (xs : Tape n) :
    (attach xs).length=xs.length+1 ∧
    ClauseFrontier.occurrences (attach xs)=ClauseFrontier.occurrences xs+2 ∧
    width (attach xs)=max 2 (width xs) := by
  obtain ⟨a,b,c,_⟩ := price xs (supports free)
  rw [unit_price.1] at a
  rw [unit_price.2.1] at b
  rw [unit_price.2.2] at c
  exact ⟨a,b,c.trans (Nat.max_comm _ _)⟩

theorem attach_spec (p : CNF) (xs : Tape p.n)
    (same : ∀ w,accepts (supports p) w ↔ accepts xs w) (w : Word (p.n+1)) :
    accepts (supports (CNFIndependentTag.emit p)) w ↔ accepts (attach xs) w := by
  apply (product p w).trans
  unfold attach
  change ∀ x : Word p.n, _ at same
  have small := replace_tight (tight p) (other:=xs) (fun x => (same x).symm)
  exact (show ∀ z : Word (p.n+free.n), accepts (combine (supports p) (supports free)) z ↔
    accepts (combine xs (supports free)) z from fun z => by
      rw [←glued z,upper (tight p) (tight free), upper small (tight free), same]) w

/-- On a nonempty predicate any competitor, including one mixing the tag
into its ordinary tests, pays at least the following overhead. -/
theorem project (p : CNF) (a : Fin p.n → Bool) (sat : p.Satisfied a)
    (ys : Tape (p.n+1)) (same : ∀ w,accepts (supports (CNFIndependentTag.emit p)) w ↔ accepts ys w) :
    ∃ xs : Tape p.n, (∀ w, accepts (supports p) w ↔ accepts xs w) ∧
      xs.length+1≤ys.length ∧
      ClauseFrontier.occurrences xs+2+loss p.n ys≤ClauseFrontier.occurrences ys ∧
      max 2 (width xs)≤width ys := by
  obtain ⟨l,r,el,er,_,cost,gap⟩ :=
    separate (tight p) (tight free) ((selected_iff _ _).mpr ⟨_,sat,rfl⟩)
      ((selected_iff _ _).mpr ⟨_,point,rfl⟩) (zs:=ys)
      (fun w => (same w).symm.trans (product p w))
  obtain ⟨cnt,inc,wid⟩ := unit_optimal r er
  rw [unit_price.1] at cnt
  rw [unit_price.2.1] at inc
  rw [unit_price.2.2] at wid
  obtain ⟨a,b,c,_⟩ := price l r
  have h1 := cost.count
  have h2 := cost.widest
  rw [a] at h1
  rw [c] at h2
  rw [b] at gap
  refine ⟨l,fun w => (el w).symm,?_,?_,?_⟩
  · exact Nat.le_trans (Nat.add_le_add_left cnt _) h1
  · exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left inc _) _) gap
  · exact Nat.le_trans (Nat.max_le.mpr
      ⟨Nat.le_trans wid (Nat.le_max_right _ _),Nat.le_max_left _ _⟩) h2

theorem cycle_minimum (large : 2≤n) :
    let t := attach (supports (Cycle.ring n))
    let source := supports (CNFIndependentTag.emit (Cycle.ring n))
    (∀ w,accepts source w ↔ accepts t w) ∧
    t.length=2*n+1 ∧ ClauseFrontier.occurrences t=4*n+2 ∧ width t=2 ∧
    ∀ ys : Tape (n+1), (∀ w,accepts source w ↔ accepts ys w) →
      2*n+1≤ys.length ∧ 4*n+2≤ClauseFrontier.occurrences ys ∧ 2≤width ys := by
  obtain ⟨num,mass,wid,minimal⟩ := Cycle.minimum large
  obtain ⟨a,b,c⟩ := attach_price (supports (Cycle.ring n))
  rw [num] at a
  rw [mass] at b
  rw [wid,Nat.max_self] at c
  refine ⟨attach_spec _ _ (fun _ => Iff.rfl),a,b,c,?_⟩
  intro ys same
  obtain ⟨_,equiv,co,inc,sz⟩ := project (Cycle.ring n) _ (Cycle.constants false) ys same
  obtain ⟨u,v,_⟩ := minimal _ equiv
  exact ⟨Nat.le_trans (Nat.add_le_add_right u 1) co,
    Nat.le_trans (Nat.add_le_add_right v 2) (Nat.le_trans (Nat.le_add_right _ _) inc),Nat.le_trans (Nat.le_max_left _ _) sz⟩

/-- The actual normalized strict emitter also attains the three minima. -/
theorem emitted_cycle (large : 2≤n) :
    let t := supports (CNFIndependentTag.emit (Cycle.ring n))
    t.length=2*n+1 ∧ ClauseFrontier.occurrences t=4*n+2 ∧ width t=2 := by
  let p := CNFIndependentTag.emit (Cycle.ring n)
  have size : p.clauses.length=n := by
    simp [p,CNFIndependentTag.emit,FiniteCNF.formula,(CNFFreeBit.parameters _).1,
      CNFIndependentTag.signed,Cycle.ring]
  have binary (r : Row p.n) (hr : r∈p.clauses) : r.length ≤ 2 := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    apply Nat.le_trans (Nat.le_of_eq (List.length_map _))
    apply CNFFreeBit.width (CNFIndependentTag.signed (Cycle.ring n)) _ q hq
    intro s hs
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact Nat.le_refl _
  have low := (cycle_minimum large).2.2.2.2 (supports p) (fun _ => Iff.rfl)
  obtain ⟨count,cost,wid⟩ := binary_upper p binary
  have vars : p.n=n+1 := rfl
  refine ⟨Nat.le_antisymm ?_ low.1,Nat.le_antisymm ?_ low.2.1,Nat.le_antisymm wid low.2.2⟩
  · exact Nat.le_trans count (by rw [size,vars]; omega)
  · exact Nat.le_trans cost (by rw [size,vars]; omega)

/-- The minimum for an empty solution set, at any number of slots. -/
theorem impossible (xs : Tape n) (no : ∀ w, ¬accepts xs w) :
    (∀ w,accepts xs w ↔ accepts ([[]] : Tape n) w) ∧
    ∀ ys : Tape n, (∀ w,accepts xs w ↔ accepts ys w) → Smaller ([[]] : Tape n) ys := by
  refine ⟨fun w => ⟨fun h => (no w h).elim,fun h => ?_⟩,?_⟩
  · have := h.2 [] List.mem_cons_self
    simp [meets] at this
  intro ys same
  cases ys with
  | nil =>
    let w := encode (fun _ : Fin n => false)
    exact (no w ((same w).mpr ⟨Nat.le_of_eq (count_encode _),by simp⟩)).elim
  | cons q qs =>
    refine ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.zero_le _,Nat.zero_le _,?_⟩
    intro c mono
    change c 0+0 ≤ c q.length+charge c qs
    exact Nat.add_le_add (mono _ _ (Nat.zero_le _)) (Nat.zero_le _)

end NPFormal.PairedCover.FreePair
