import MaxSatBridge
import NPFormal.GraphSubset.LocalTupleClauses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ClauseFrontier
open LocalTupleClauses (clauses normalized_member clause_member tautological)
open MaxSatBridge (hit all_hits)

abbrev Row (n : Nat) := List (Literal n)
abbrev Tape (n : Nat) := List (Row n)

variable {n : Nat}

def below (a b : Row n) : Bool := a.all (fun l => decide (l∈b))

theorem below_iff (a b : Row n) : below a b=true ↔ a⊆b := by
  simp only [below,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h _ mem => h _ mem,fun h _ mem => h mem⟩

/-- Every row of y is implied by one row of x. -/
def covers (x y : Tape n) : Prop := ∀ r∈y, ∃ t∈x, t⊆r

def insert (r : Row n) (xs : Tape n) : Tape n :=
  if xs.any (fun t => below t r) then xs else r::xs.filter (fun t => !below r t)

def reduce (xs : Tape n) := xs.foldr insert []

def rows (p : CNF) : Tape p.n := reduce (clauses p)

def output (p : CNF) : CNF := ⟨p.n,rows p⟩

def apart (r s : Row n) : Prop := ¬r⊆s ∧ ¬s⊆r

theorem reduce_spec (xs : Tape n) : reduce xs⊆xs ∧ covers (reduce xs) xs ∧
    (reduce xs).Pairwise apart := by
  induction xs with
  | nil => exact ⟨fun _ h => h,by simp [reduce,covers],by simp [reduce]⟩
  | cons r xs ih =>
    change (insert r (reduce xs))⊆_ ∧ covers (insert r (reduce xs)) _ ∧
      (insert r (reduce xs)).Pairwise apart
    unfold insert
    split
    · next redundant =>
      refine ⟨fun _ h => List.mem_cons_of_mem _ (ih.1 h),?_,ih.2.2⟩
      intro t member
      rcases List.mem_cons.mp member with rfl | later
      · obtain ⟨q,hq,h⟩ := List.any_eq_true.mp redundant
        exact ⟨q,hq,(below_iff _ _).mp h⟩
      · exact ih.2.1 t later
    · next needed =>
      refine ⟨?_,?_,List.pairwise_cons.mpr ⟨?_,ih.2.2.filter _⟩⟩
      · intro t h
        rcases List.mem_cons.mp h with same | old
        · exact List.mem_cons.mpr (Or.inl same)
        · exact List.mem_cons_of_mem _ (ih.1 (List.mem_filter.mp old).1)
      · intro t h
        rcases List.mem_cons.mp h with rfl | old
        · exact ⟨_,List.mem_cons_self,fun _ h => h⟩
        · obtain ⟨q,mem,sub⟩ := ih.2.1 t old
          by_cases smaller : r⊆q
          · exact ⟨r,List.mem_cons_self,fun _ h => sub (smaller h)⟩
          · have no : below r q=false := Bool.eq_false_iff.mpr (fun yes => smaller ((below_iff _ _).mp yes))
            exact ⟨q,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem,by simp [no]⟩),sub⟩
      · intro t h
        obtain ⟨seen,no⟩ := List.mem_filter.mp h
        exact ⟨fun sub => by simp [(below_iff _ _).mpr sub] at no,
          fun sub => needed (List.any_eq_true.mpr ⟨t,seen,(below_iff _ _).mpr sub⟩)⟩

theorem clean (p : CNF) (r : Row p.n) (mem : r∈rows p) : r.Nodup := by
  have unique := LocalTupleClauses.unique_variables p r ((reduce_spec _).1 mem)
  exact (List.pairwise_map.mp unique).imp (fun diff same => diff (congrArg Literal.index same))

theorem agree (p : CNF) (w : Fin p.n → Bool) : p.Satisfied w ↔ (output p).Satisfied w := by
  apply (LocalTupleClauses.satisfied p w).symm.trans
  apply (all_hits (LocalTupleClauses.output p) w).trans
  apply Iff.trans _ (all_hits (output p) w).symm
  change (∀ r∈clauses p,hit w r=true) ↔ ∀ r∈rows p,hit w r=true
  constructor
  · intro yes r h
    exact yes _ ((reduce_spec _).1 h)
  · intro yes r h
    obtain ⟨t,kept,sub⟩ := (reduce_spec _).2.1 r h
    obtain ⟨l,hl,ok⟩ := List.any_eq_true.mp (yes t kept)
    exact List.any_eq_true.mpr ⟨l,sub hl,ok⟩

def reduction : ParsimoniousReduction satProblem satProblem where
  map := output
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (agree p)

def occurrences (xs : Tape n) := (xs.map List.length).sum
def width (xs : Tape n) := (xs.map List.length).foldr max 0

/-- A nonnegative charge for each row, determined by its arity. -/
def charge (c : Nat → Nat) (xs : Tape n) := (xs.map (fun r => c r.length)).sum

structure Smaller (xs ys : Tape n) : Prop where
  count : xs.length≤ys.length
  mass : occurrences xs≤occurrences ys
  widest : width xs≤width ys
  charges : ∀ c : Nat → Nat, (∀ a b, a≤b → c a≤c b) → charge c xs≤charge c ys

theorem erase_charge (c : Nat → Nat) (ys : Tape n) (q : Row n) (present : q∈ys) :
    charge c ys=c q.length+charge c (ys.erase q) := by
  induction ys with
  | nil => cases present
  | cons y ys ih =>
    by_cases same : y=q
    · subst y
      simp [charge]
    · have step := ih ((List.mem_cons.mp present).resolve_left (Ne.symm same))
      simp only [List.erase_cons_tail (show ¬(q==y)=true by simp [Ne.symm same]),
        List.erase_cons_tail (show ¬(y==q)=true by simp [same])]
      change c y.length+charge c ys=c q.length+(c y.length+charge c (ys.erase q))
      omega

theorem erase_cost (ys : Tape n) (q : Row n) (present : q∈ys) :
    occurrences ys=q.length+occurrences (ys.erase q) ∧ width ys=max q.length (width (ys.erase q)) := by
  induction ys with
  | nil => cases present
  | cons y ys ih =>
    by_cases same : y=q
    · subst y
      simp [occurrences,width]
    · have step := ih ((List.mem_cons.mp present).resolve_left (Ne.symm same))
      simp only [List.erase_cons_tail (show ¬(q==y)=true by simp [Ne.symm same]),
        List.erase_cons_tail (show ¬(y==q)=true by simp [same])]
      change y.length+occurrences ys=q.length+(y.length+occurrences (ys.erase q)) ∧
        max y.length (width ys)=max q.length (max y.length (width (ys.erase q)))
      omega

/-- Disjoint obligations force distinct target rows. Each also pays its full literal cost. -/
theorem allocation (xs ys : Tape n) (rel : Row n → Row n → Prop)
    (simple : ∀ r∈xs,r.Nodup) (separate : xs.Pairwise apart)
    (existsRow : ∀ r∈xs, ∃ q∈ys, rel r q)
    (pays : ∀ r∈xs, ∀ q∈ys, rel r q → r⊆q)
    (single : ∀ r∈xs, ∀ s∈xs, ∀ q∈ys, rel r q → rel s q → r=s) : Smaller xs ys := by
  induction xs generalizing ys with
  | nil =>
    exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
  | cons r xs ih =>
    obtain ⟨q,hq,assigned⟩ := existsRow r List.mem_cons_self
    have cost := (simple r List.mem_cons_self).length_le_of_subset (pays r List.mem_cons_self q hq assigned)
    have left := (List.pairwise_cons.mp separate).1
    have tail : Smaller xs (ys.erase q) := by
      apply ih (ys.erase q) (fun s h => simple s (List.mem_cons_of_mem _ h)) separate.tail
      · intro s hs
        obtain ⟨t,ht,valid⟩ := existsRow s (List.mem_cons_of_mem _ hs)
        have diff : t≠q := by
          intro same
          subst t
          have eq := single r List.mem_cons_self s (List.mem_cons_of_mem _ hs) q hq assigned valid
          exact (left s hs).1 (eq ▸ (fun _ h => h : s⊆s))
        exact ⟨t,(List.mem_erase_of_ne diff).mpr ht,valid⟩
      · exact fun s hs t ht => pays s (List.mem_cons_of_mem _ hs) t (List.mem_of_mem_erase ht)
      · exact fun s hs t ht u hu => single s (List.mem_cons_of_mem _ hs) t (List.mem_cons_of_mem _ ht)
          u (List.mem_of_mem_erase hu)
    have sum := erase_cost ys q hq
    have sub := List.length_erase_of_mem hq
    have positive := List.length_pos_of_mem hq
    obtain ⟨number,mass,widest,charges⟩ := tail
    constructor
    · rw [List.length_cons]; omega
    · change r.length+occurrences xs≤occurrences ys
      omega
    · change max r.length (width xs)≤width ys
      omega
    · intro c mono
      rw [erase_charge c ys q hq]
      exact Nat.add_le_add (mono _ _ cost) (charges c mono)

theorem minimal {xs : Tape n} (distinct : xs.Pairwise apart) {r s : Row n}
    (hr : r∈xs) (hs : s∈xs) (sub : r⊆s) : r=s := by
  induction distinct with
  | nil => cases hr
  | @cons a xs first _ ih =>
    rcases List.mem_cons.mp hr with rfl | later
    · rcases List.mem_cons.mp hs with eq | tail
      · exact eq.symm
      · exact ((first s tail).1 sub).elim
    · rcases List.mem_cons.mp hs with rfl | tail
      · exact ((first r later).2 sub).elim
      · exact ih later tail

/-- Compare tapes using one-row implications in both directions after removing tautologies. -/
theorem local_minimum (p : CNF) (ys : Tape p.n)
    (forward : covers (clauses p) ys) (reverse : covers ys (clauses p)) :
    Smaller (rows p) ys := by
  have spec := reduce_spec (clauses p)
  apply allocation _ _ (fun r q => q⊆r) (clean p) spec.2.2
  · exact fun r hr => reverse r (spec.1 hr)
  · intro r hr q hq sub
    obtain ⟨t,ht,belowQ⟩ := forward q hq
    obtain ⟨u,hu,belowT⟩ := spec.2.1 t ht
    have eq := minimal spec.2.2 hu hr (fun _ h => sub (belowQ (belowT h)))
    exact eq ▸ (fun _ h => belowQ (belowT h) : u⊆q)
  · intro r hr s hs q hq qr qs
    obtain ⟨t,ht,belowQ⟩ := forward q hq
    obtain ⟨u,hu,belowT⟩ := spec.2.1 t ht
    have a := minimal spec.2.2 hu hr (fun _ h => qr (belowQ (belowT h)))
    have b := minimal spec.2.2 hu hs (fun _ h => qs (belowQ (belowT h)))
    exact a.symm.trans b

theorem attained (p : CNF) : covers (clauses p) (rows p) ∧ covers (rows p) (clauses p) :=
  ⟨fun r h => ⟨r,(reduce_spec _).1 h,fun _ l => l⟩,(reduce_spec _).2.1⟩

theorem raw_dominance (p : CNF) : Smaller (rows p) p.clauses := by
  apply allocation _ _ (fun r q => LocalTupleClauses.clause q=r) (clean p) (reduce_spec _).2.2
  · intro r hr
    obtain ⟨q,hq,_,same⟩ := (normalized_member p _).mp ((reduce_spec _).1 hr)
    exact ⟨q,hq,same⟩
  · rintro r _ q _ rfl l hl
    exact (clause_member q l).mp hl
  · exact fun _ _ _ _ _ _ a b => a.symm.trans b

def flip (w : Fin n → Bool) (i j : Fin n) : Bool := if j=i then !(w j) else w j

/-- Every row has a private rejecting assignment. Repairing any one of its
    literals satisfies the entire conjunction. -/
def Critical (xs : Tape n) (point : Row n → Fin n → Bool) : Prop :=
  ∀ r∈xs, hit (point r) r=false ∧
    (∀ s∈xs,s≠r → hit (point r) s=true) ∧
    ∀ l∈r, ∀ s∈xs, hit (flip (point r) l.index) s=true

theorem off (w : Fin n → Bool) {r : Row n} (miss : hit w r=false) {l : Literal n}
    (mem : l∈r) : l.eval w=false := by
  apply Bool.eq_false_iff.mpr
  intro on
  have yes : hit w r=true := List.any_eq_true.mpr ⟨l,mem,on⟩
  rw [miss] at yes
  contradiction

theorem sign (l : Literal n) (w : Fin n → Bool) : l.eval w=true ↔ w l.index=l.positive := by
  cases h : l.positive <;> simp [Literal.eval,h]

theorem unique_sign {a b : Literal n} (w : Fin n → Bool) (idx : a.index=b.index)
    (same : a.eval w=b.eval w) : a=b := by
  have s : a.positive=b.positive := by
    have eq := (sign a w).symm.trans ((iff_of_eq (congrArg (· =true) same)).trans (sign b w))
    rw [idx] at eq
    cases hw : w b.index <;> cases ha : a.positive <;> cases hb : b.positive <;> simp_all
  cases a
  cases b
  simp_all

theorem forced_literal {r q : Row n} {l : Literal n} {w : Fin n → Bool}
    (bad : hit w r=false) (miss : hit w q=false) (mem : l∈r)
    (repaired : hit (flip w l.index) q=true) : l∈q := by
  obtain ⟨a,ha,yes⟩ := List.any_eq_true.mp repaired
  have old := off w miss ha
  have idx : a.index=l.index := by
    by_cases same : a.index=l.index
    · exact same
    · have eq : a.eval (flip w l.index)=a.eval w := by simp [Literal.eval,flip,same]
      rw [eq,old] at yes
      contradiction
  exact (unique_sign w idx (old.trans (off w bad mem).symm)) ▸ ha

theorem semantic_minimum (p : CNF) (ys : Tape p.n) (point : Row p.n → Fin p.n → Bool)
    (critical : Critical (rows p) point)
    (same : ∀ w, p.Satisfied w ↔ ∀ q∈ys,hit w q=true) :
    Smaller (rows p) ys := by
  have pays (r : Row p.n) (hr : r∈rows p) (q : Row p.n) (hq : q∈ys)
      (miss : hit (point r) q=false) : r⊆q := by
    intro l hl
    have sat := (all_hits (output p) (flip (point r) l.index)).mpr ((critical r hr).2.2 l hl)
    exact forced_literal (critical r hr).1 miss hl ((same _).mp ((agree p _).mpr sat) q hq)
  refine allocation _ _ (fun r q => hit (point r) q=false) (clean p) (reduce_spec _).2.2 ?_ pays ?_
  · intro r hr
    apply Classical.byContradiction
    intro no
    have accepted := (same (point r)).mpr (by
      intro q hq
      cases h : hit (point r) q with
      | true => rfl
      | false => exact (no ⟨q,hq,h⟩).elim)
    have yes : hit (point r) r=true := (all_hits (output p) (point r)).mp ((agree p _).mp accepted) r hr
    exact Bool.noConfusion (yes.symm.trans (critical r hr).1)
  · intro r hr s hs q hq miss other
    apply Classical.byContradiction
    intro ne
    obtain ⟨l,hl,on⟩ := List.any_eq_true.mp ((critical s hs).2.1 r hr ne)
    have no := off _ other (pays r hr q hq miss hl)
    rw [on] at no
    contradiction

def pointFor (base : Fin n → Bool) (r : Row n) (i : Fin n) : Bool :=
  if i∈r.map Literal.index then !(base i) else base i

theorem unate_critical (p : CNF) (base : Fin p.n → Bool)
    (unate : ∀ r∈rows p, ∀ l∈r,l.eval base=true) : Critical (rows p) (pointFor base) := by
  intro r hr
  have inside (l : Literal p.n) (hl : l∈r) : pointFor base r l.index= !(base l.index) := by
    simp [pointFor,List.mem_map_of_mem (f:=Literal.index) hl]
  have external (s : Row p.n) (hs : s∈rows p) (ne : s≠r) :
      ∃ l∈s,l.index∉r.map Literal.index := by
    apply Classical.byContradiction
    intro no
    apply ne
    apply minimal (reduce_spec (clauses p)).2.2 hs hr
    intro l hl
    have present : l.index∈r.map Literal.index :=
      Classical.byContradiction (fun h => no ⟨l,hl,h⟩)
    obtain ⟨a,ha,idx⟩ := List.mem_map.mp present
    exact (unique_sign base idx ((unate r hr a ha).trans (unate s hs l hl).symm)) ▸ ha
  refine ⟨?_,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨l,hl,on⟩ := List.any_eq_true.mp yes
    have eq := (sign l _).mp on
    rw [inside l hl, (sign l _).mp (unate r hr l hl)] at eq
    cases h : l.positive <;> simp [h] at eq
  · intro s hs ne
    obtain ⟨l,hl,out⟩ := external s hs ne
    exact List.any_eq_true.mpr ⟨l,hl,(sign l _).mpr
      (by simpa only [pointFor,ite_eq_right out] using (sign l _).mp (unate s hs l hl))⟩
  · intro l hl s hs
    by_cases same : s=r
    · subst s
      exact List.any_eq_true.mpr ⟨l,hl,(sign l _).mpr
        (by simpa [flip,inside l hl] using (sign l _).mp (unate r hr l hl))⟩
    · obtain ⟨a,ha,out⟩ := external s hs same
      have ne : a.index≠l.index := fun eq => out (List.mem_map.mpr ⟨l,hl,eq.symm⟩)
      exact List.any_eq_true.mpr ⟨a,ha,(sign a _).mpr
        (by simpa [flip,ne,pointFor,out] using (sign a _).mp (unate s hs a ha))⟩

end NPFormal.ClauseFrontier
