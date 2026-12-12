import CoverPacking
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover
open ClauseFrontier FiniteRegions
variable {n : Nat}

/-- A successful word with no one-bit neighbor gives a private collection
of tests for every chosen slot. If no bit is fixed, each collection needs
two distinct tests, since the first test has another possible member. -/
def Flexible (p : CNF) := ∀ l : Literal p.n,∃ b,p.Satisfied b ∧ l.eval b=false

theorem hole_strict (a : Fin n → Bool) (i : Fin n) : chosen (hole a i)<n := by
  apply Nat.lt_of_le_of_ne (hole_small _ _)
  intro eq
  have tight : mass (List.finRange n) (localSum (hole a i))=1*(List.finRange n).length :=
    by simpa only [←chosen_split,List.length_finRange,Nat.one_mul] using eq
  have bound : ∀ j ∈ List.finRange n,localSum (hole a i) j ≤ 1 := by
    intro j _
    unfold localSum indicator
    simp only [missing]
    cases h : a j <;> by_cases q : j=i <;> simp [Literal.eval,q,h]
  have atI := mass_tight _ _ 1 bound tight i (List.mem_finRange _)
  simp [localSum,indicator,missing] at atI

def put (w : Fin (n+n) → Bool) (l : Literal n) (j : Fin (n+n)) := w j || (j == label l)

theorem put_cost (w : Fin (n+n) → Bool) (l : Literal n) :
    chosen (put w l) ≤ chosen w+1 := by
  have single : card (List.finRange (n+n)) (fun j => j == label l)=1 :=
    SetPackingBridge.singleton_card _
  rw [SetCoverILP.chosen_card,SetCoverILP.chosen_card,←single]
  unfold VertexSubsets.card
  rw [card_mass,card_mass,card_mass,←mass_add]
  apply mass_le
  intro j _
  unfold put
  cases w j <;> cases j == label l <;> decide

theorem selected_iff (p : CNF) (w : Fin (p.n+p.n) → Bool) :
    accepts (supports p) w ↔ ∃ b,p.Satisfied b ∧ encode b=w := by
  constructor
  · intro h
    have eq := rigid p w ((reduced _ _).mp h)
    exact ⟨decode w,(on_source p _).mpr ((interpreted _ _).mpr (by rw [eq]; exact h)),eq⟩
  · rintro ⟨b,hb,rfl⟩
    exact (interpreted _ _).mp ((on_source p b).mp hb)

theorem cannot_replace (p : CNF) (a : Fin p.n → Bool) (i : Fin p.n)
    (iso : ¬p.Satisfied (ClauseFrontier.flip a i)) (l : Literal p.n) (off : l.eval a=false) :
    ¬accepts (supports p) (put (hole a i) l) := by
  intro ok
  obtain ⟨b,hb,eq⟩ := (selected_iff p _).mp ok
  have readEq (q : Literal p.n) : q.eval b=true ↔
      (q.index≠i ∧ q.eval a=true) ∨ label q=label l := by
    rw [←read_encode,eq]
    change (read (hole a i) q || (label q == label l))=true ↔ _
    rw [Bool.or_eq_true,missing,beq_iff_eq]
  have diff : b i ≠ a i := by
    intro same
    have hit := (readEq ⟨i,a i⟩).mp ((sign _ b).mpr same)
    have z := label_inj _ _ (hit.resolve_left (fun h => h.1 rfl))
    rw [←z, (sign ⟨i,a i⟩ a).mpr rfl] at off
    contradiction
  have forced : b=ClauseFrontier.flip a i := by
    funext j
    by_cases same : j=i
    · subst j
      simp only [ClauseFrontier.flip,ite_true]
      cases u : a i <;> cases v : b i <;> simp [u,v] at diff ⊢
    · have kept := (readEq ⟨j,a j⟩).mpr (Or.inl ⟨same,(sign _ a).mpr rfl⟩)
      simpa only [ClauseFrontier.flip,ite_eq_right same] using (sign _ _).mp kept
  exact iso (forced ▸ hb)

theorem isolated_bound (p : CNF) (a : Fin p.n → Bool) (sat : p.Satisfied a)
    (iso : ∀ i,¬p.Satisfied (ClauseFrontier.flip a i)) (flex : Flexible p)
    (ys : Tape p.n) (same : ∀ w,accepts (supports p) w ↔ accepts ys w) :
    2*p.n ≤ ys.length ∧ 4*p.n ≤ ClauseFrontier.occurrences ys ∧
      (0<p.n → 2≤width ys) := by
  have old := (selected_iff p _).mpr ⟨a,sat,rfl⟩
  have valid := (same _).mp old
  let lost (i : Fin p.n) (r : Row p.n) := !(r.any (read (hole a i)))
  have iff (i : Fin p.n) (r : Row p.n) : lost i r=true ↔ ¬meets (hole a i) r := by
    simp [lost,meets]
  have two (i : Fin p.n) : 2≤card ys (lost i) := by
    have first : ∃ r∈ys,¬meets (hole a i) r := by
      apply Classical.byContradiction
      intro no
      have ok := (same _).mpr ⟨hole_small _ _,fun r hr =>
        Classical.byContradiction (fun h => no ⟨r,hr,h⟩)⟩
      obtain ⟨b,_,eq⟩ := (selected_iff p _).mp ok
      exact Nat.ne_of_lt (hole_strict a i) (eq ▸ count_encode b)
    obtain ⟨r,hr,miss⟩ := first
    obtain ⟨q,hq,on⟩ := valid.2 r hr
    obtain ⟨b,hb,diff⟩ := flex q
    obtain ⟨z,hz,yes⟩ := ((same _).mp ((selected_iff p _).mpr ⟨b,hb,rfl⟩)).2 r hr
    have absent : ∃ l∈r,l.eval a=false := by
      by_cases existsOff : ∃ l∈r,l.eval a=false
      · exact existsOff
      have forced (t : Literal p.n) (ht : t∈r) : t.index=i ∧ t.eval a=true := by
        have h : t.eval a=true := by
          cases eq : t.eval a
          · exact (existsOff ⟨t,ht,eq⟩).elim
          · rfl
        exact ⟨Classical.byContradiction (fun ne => miss ⟨t,ht,(missing _ _ _).mpr ⟨ne,h⟩⟩),h⟩
      have eq := unique_sign a ((forced q hq).1.trans (forced z hz).1.symm)
        ((forced q hq).2.trans (forced z hz).2.symm)
      rw [read_encode,←eq,diff] at yes
      contradiction
    obtain ⟨l,hl,off⟩ := absent
    have other : ∃ s∈ys,¬meets (put (hole a i) l) s := by
      apply Classical.byContradiction
      intro no
      apply cannot_replace p a i (iso i) l off
      apply (same _).mpr
      exact ⟨Nat.le_trans (put_cost _ _) (hole_strict a i),fun s hs =>
        Classical.byContradiction (fun h => no ⟨s,hs,h⟩)⟩
    obtain ⟨s,hs,bad⟩ := other
    have ne : r≠s := by
      rintro rfl
      exact bad ⟨l,hl,by simp [read,put]⟩
    have miss2 : ¬meets (hole a i) s := by
      rintro ⟨t,ht,yes⟩
      exact bad ⟨t,ht,Bool.or_eq_true_iff.mpr (Or.inl yes)⟩
    apply (show [r,s].Nodup by simp [ne]).length_le_of_subset
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · exact List.mem_filter.mpr ⟨hr,(iff _ _).mpr miss⟩
    · exact List.mem_filter.mpr ⟨hs,(iff _ _).mpr miss2⟩
  have one (r : Row p.n) (hr : r∈ys) : card (List.finRange p.n) (fun i => lost i r)≤1 := by
    obtain ⟨l,hl,on⟩ := valid.2 r hr
    rw [read_encode] at on
    have nx : ((List.finRange p.n).filter (fun i => lost i r)).Nodup := (List.nodup_finRange _).filter _
    change _ ≤ [l.index].length
    apply nx.length_le_of_subset
    intro j hj
    have miss := (iff j r).mp (List.mem_filter.mp hj).2
    exact List.mem_singleton.mpr (Classical.byContradiction (fun h =>
      miss ⟨l,hl,(missing _ _ _).mpr ⟨Ne.symm h,on⟩⟩))
  have low := mass_le (List.finRange p.n) (fun _ => 2) (fun i => card ys (lost i)) (fun i _ => two i)
  have high := mass_le_const ys _ 1 one
  simp only [mass_const,List.length_finRange,card_mass] at low
  simp only [Nat.one_mul,card_mass] at high
  rw [mass_swap] at low
  have count := Nat.le_trans low high
  have pay := binary_floor ⟨encode a,old⟩ (fun l => by
    obtain ⟨b,hb,off⟩ := flex l
    exact ⟨encode b,(selected_iff p _).mpr ⟨b,hb,rfl⟩,(read_encode b l).trans off⟩) ys same
  refine ⟨count,?_,fun h => (binary_costs ys (by omega) pay).2⟩
  by_cases pos : 0<ys.length
  · have lower := (binary_costs ys pos pay).1
    omega
  · omega

end NPFormal.PairedCover
