import PairedCover
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover
open ClauseFrontier MaxSatBridge
variable {n : Nat}

theorem clean_support (p : CNF) (r : Row p.n) (hr : r∈supports p) : r.Nodup := by
  rcases List.mem_append.mp ((reduce_spec (raw p)).1 hr) with old | guard
  · exact clean p r old
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp guard
  simp [pair]

/-- Every subset of literal slots, including a contradictory or partial one,
has the intended set of labels. -/
def outside (r : Row n) : Fin (n+n) → Bool :=
  Fin.addCases (fun i => decide (⟨i,false⟩ ∉ r)) (fun i => decide (⟨i,true⟩ ∉ r))

theorem outside_iff (r : Row n) (l : Literal n) : read (outside r) l=true ↔ l∉r := by
  rcases l with ⟨i,b⟩
  cases b <;> simp only [outside,read,label,Bool.false_eq_true,ite_true,ite_false,
    Fin.addCases_left,Fin.addCases_right,decide_eq_true_eq]

theorem outside_fails (r s : Row n) : ¬meets (outside r) s ↔ s⊆r := by
  constructor
  · intro no l hl
    exact Classical.byContradiction (fun miss => no ⟨l,hl,(outside_iff _ _).mpr miss⟩)
  · rintro sub ⟨l,hl,on⟩
    exact (outside_iff _ _).mp on (sub hl)

/-- Preserve the monotone coverage predicate before applying the budget.
Competitors may replace the whole matrix on the same labelled slots. -/
theorem predicate_optimum (p : CNF) (ys : Tape p.n)
    (same : ∀ w,(∀ r∈supports p,meets w r) ↔ ∀ s∈ys,meets w s) :
    Smaller (supports p) ys := by
  have apartRows := (reduce_spec (raw p)).2.2
  have force (xs zs : Tape p.n) (impl : ∀ w,(∀ r∈xs,meets w r) → ∀ s∈zs,meets w s)
      (s : Row p.n) (hs : s∈zs) : ∃ r∈xs,r⊆s := by
    apply Classical.byContradiction
    intro no
    apply (outside_fails s s).mpr (fun _ h => h)
    apply impl (outside s) _ s hs
    intro r hr
    exact Classical.byContradiction (fun miss => no ⟨r,hr,(outside_fails _ _).mp miss⟩)
  have f := force _ _ (fun w => (same w).mp)
  have g := force _ _ (fun w => (same w).mpr)
  apply allocation _ _ (fun r q => q⊆r) (clean_support p) apartRows
  · intro r hr
    exact g r hr
  · intro r hr q hq qr
    obtain ⟨s,hs,sq⟩ := f q hq
    have eq := minimal apartRows hs hr (fun _ h => qr (sq h))
    exact eq ▸ sq
  · intro r hr s hs q hq qr qs
    obtain ⟨t,ht,tq⟩ := f q hq
    exact (minimal apartRows ht hr (fun _ h => qr (tq h))).symm.trans
      (minimal apartRows ht hs (fun _ h => qs (tq h)))

/-- A private failure with one repair for each member. Repairing may
turn other slots off, but may add only the specified slot. -/
structure Failure (xs : Tape n) (r : Row n) (w : Fin (n+n) → Bool) : Prop where
  budget : chosen w ≤ n
  miss : ¬meets w r
  other : ∀ s∈xs,s≠r → meets w s
  repair : ∀ l∈r, ∃ v,accepts xs v ∧ ∀ a,read v a=true → read w a=true ∨ a=l

theorem repair_minimum (xs ys : Tape n) (simple : ∀ r∈xs,r.Nodup)
    (apartRows : xs.Pairwise apart)
    (cert : ∀ r∈xs, ∃ w, Failure xs r w)
    (same : ∀ w,accepts xs w ↔ accepts ys w) :
    Smaller xs ys := by
  let rel (r q : Row n) := ∃ w,Failure xs r w ∧ ¬meets w q
  have pays (r : Row n) (_ : r∈xs) (q : Row n) (hq : q∈ys)
      (link : rel r q) : r⊆q := by
    obtain ⟨w,ok,no⟩ := link
    intro l hl
    obtain ⟨v,good,one⟩ := ok.repair l hl
    obtain ⟨a,ha,yes⟩ := ((same v).mp good).2 q hq
    rcases one a yes with old | eq
    · exact (no ⟨a,ha,old⟩).elim
    · exact eq ▸ ha
  refine allocation _ _ rel simple apartRows ?_ pays ?_
  · intro r hr
    obtain ⟨w,ok⟩ := cert r hr
    apply Classical.byContradiction
    intro no
    apply ok.miss
    apply ((same w).mpr ⟨ok.budget,?_⟩).2 r hr
    exact fun q hq => Classical.byContradiction (fun h => no ⟨q,hq,w,ok,h⟩)
  · intro r hr s _ q hq x y
    obtain ⟨w,ok,no⟩ := y
    apply Classical.byContradiction
    intro ne
    obtain ⟨a,ha,on⟩ := ok.other r hr ne
    exact no ⟨a,pays r hr q hq x ha,on⟩

theorem semantic_optimum (p : CNF) (ys : Tape p.n)
    (cert : ∀ r∈supports p, ∃ w, Failure (supports p) r w)
    (same : ∀ w,accepts (supports p) w ↔ accepts ys w) :
    Smaller (supports p) ys :=
  repair_minimum _ _ (clean_support p) (reduce_spec _).2.2 cert same

end NPFormal.PairedCover
