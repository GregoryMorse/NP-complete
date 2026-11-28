import NPFormal.CNFCubes
namespace NPFormal.ClauseCompatibility
open GadgetSubstitution CountCubes CNFCubes

def Coherent {n : Nat} (row : List (Signed (Fin n))) : Prop :=
  ∀ l ∈ row, ∀ r ∈ row, l.var=r.var → l.positive=r.positive

def counterAssignment {n : Nat} (row : List (Signed (Fin n))) : Fin n → Bool :=
  fun i => !(row.any (fun l => l.var == i && l.positive))

theorem false_literal {n : Nat} (row : List (Signed (Fin n))) (a : Fin n → Bool)
    (ha : clause row a=false) (l : Signed (Fin n)) (hl : l ∈ row) : l.eval a=false := by
  have h := List.any_eq_false.mp ha (l.eval a) (List.mem_map.mpr ⟨l,hl,rfl⟩)
  simpa using h

theorem coherent_of_falsifier {n : Nat} (row : List (Signed (Fin n))) (a : Fin n → Bool)
    (ha : clause row a=false) : Coherent row := by
  intro l hl r hr same
  have left := false_literal row a ha l hl
  have right := false_literal row a ha r hr
  cases l with
  | mk v p =>
    cases r with
    | mk w q =>
      change v=w at same
      subst w
      cases p <;> cases q <;> simp_all [Signed.eval]

/-- The canonical counterassignment works for repetitions and empty rows. -/
theorem counter_falsifies {n : Nat} (row : List (Signed (Fin n))) (coherent : Coherent row) :
    clause row (counterAssignment row)=false := by
  apply List.any_eq_false.mpr
  intro value hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  cases l with
  | mk v positive =>
    cases positive with
    | false =>
      have none : row.any (fun l => l.var == v && l.positive)=false := by
        apply List.any_eq_false.mpr
        intro r hr
        by_cases same : r.var=v
        · have h := coherent r hr ⟨v,false⟩ hl same
          simp [h]
        · have h : (r.var == v)=false := beq_eq_false_iff_ne.mpr same
          simp [h]
      simp [Signed.eval,counterAssignment,none]
    | true =>
      have present : row.any (fun l => l.var == v && l.positive)=true :=
        List.any_eq_true.mpr ⟨⟨v,true⟩,hl,by simp⟩
      simp [Signed.eval,counterAssignment,present]

theorem falsifiable_iff {n : Nat} (row : List (Signed (Fin n))) :
    (∃ a, clause row a=false) ↔ Coherent row :=
  ⟨fun ⟨a,h⟩ => coherent_of_falsifier row a h,fun h => ⟨counterAssignment row,counter_falsifies row h⟩⟩

theorem coherent_subset {n : Nat} (small large : List (Signed (Fin n)))
    (subset : ∀ l ∈ small, l ∈ large) (h : Coherent large) : Coherent small :=
  fun l hl r hr => h l (subset l hl) r (subset r hr)

theorem coherent_append {n : Nat} (left right : List (Signed (Fin n))) :
    Coherent (left++right) ↔ Coherent left ∧ Coherent right ∧
      (∀ l ∈ left, ∀ r ∈ right, l.var=r.var → l.positive=r.positive) := by
  constructor
  · intro h
    exact ⟨fun l hl r hr => h l (by simp [hl]) r (by simp [hr]),
      fun l hl r hr => h l (by simp [hl]) r (by simp [hr]),
      fun l hl r hr => h l (by simp [hl]) r (by simp [hr])⟩
  · rintro ⟨hl,hr,cross⟩ l lm r rm same
    rcases List.mem_append.mp lm with lm | lm <;> rcases List.mem_append.mp rm with rm | rm
    · exact hl l lm r rm same
    · exact cross l lm r rm same
    · exact (cross r rm l lm same.symm).symm
    · exact hr l lm r rm same

/-- Partial assignments have the pairwise consistency property. This closes
    the triple-intersection flag; it is not inferred from aggregate counts. -/
theorem coherent_triple {n : Nat} (a b c : List (Signed (Fin n)))
    (hab : Coherent (a++b)) (hac : Coherent (a++c)) (hbc : Coherent (b++c)) :
    Coherent (a++b++c) := by
  obtain ⟨ha,hb,ab⟩ := coherent_append a b |>.mp hab
  obtain ⟨_,hc,ac⟩ := coherent_append a c |>.mp hac
  have bc := (coherent_append b c).mp hbc |>.2.2
  apply (coherent_append (a++b) c).mpr
  refine ⟨hab,hc,?_⟩
  intro l hl r hr same
  rcases List.mem_append.mp hl with hl | hl
  · exact ac l hl r hr same
  · exact bc l hl r hr same

def falsifiable {n : Nat} (row : List (Signed (Fin n))) : Bool :=
  row.all (fun l => row.all (fun r => if l.var == r.var then l.positive == r.positive else true))

theorem falsifiable_eq_true {n : Nat} (row : List (Signed (Fin n))) :
    falsifiable row=true ↔ Coherent row := by
  constructor
  · intro h l hl r hr same
    have yes := List.all_eq_true.mp (List.all_eq_true.mp h l hl) r hr
    simpa [same] using yes
  · intro h
    apply List.all_eq_true.mpr
    intro l hl
    apply List.all_eq_true.mpr
    intro r hr
    by_cases same : l.var=r.var
    · simp [same,h l hl r hr same]
    · simp [same]

theorem tautology {n : Nat} (row : List (Signed (Fin n))) (no : falsifiable row=false)
    (a : Fin n → Bool) : clause row a=true := by
  cases h : clause row a with
  | true => rfl
  | false =>
    have yes := (falsifiable_eq_true row).mpr (coherent_of_falsifier row a h)
    simp [no] at yes

def essential {n : Nat} (rows : Formula (Fin n)) := rows.filter falsifiable

/-- Tautology removal preserves every declared bit and every model exactly. -/
theorem essential_semantics {n : Nat} (rows : Formula (Fin n)) (a : Fin n → Bool) :
    evaluate .cnf (essential rows) a = evaluate .cnf rows a := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases h : falsifiable row with
    | true =>
      simp only [essential,List.filter_cons,h]
      change (clause row a && evaluate .cnf (essential rows) a) = (clause row a && evaluate .cnf rows a)
      rw [ih]
    | false =>
      simp only [essential,List.filter_cons,h]
      change evaluate .cnf (essential rows) a = (clause row a && evaluate .cnf rows a)
      rw [tautology row h a,ih]; rfl

theorem essential_coherent {n : Nat} (rows : Formula (Fin n)) (row : List (Signed (Fin n)))
    (member : row ∈ essential rows) : Coherent row :=
  (falsifiable_eq_true row).mp (List.mem_filter.mp member).2

/-- Compression renames used coordinates injectively and keeps their signs. -/
theorem compressed_coherent {n : Nat} (p : Fin n → Bool) (ne : 0<SupportCompression.size p)
    (row : List (Signed (Fin n))) (used : ∀ l ∈ row, p l.var=true) (coherent : Coherent row) :
    Coherent (row.map (substLiteral (SupportCompression.rename p ne))) := by
  let rename := SupportCompression.rename p ne
  have var_eq (l : Signed (Fin n)) : (substLiteral rename l).var=(rename l.var).var := by
    cases l with
    | mk v sign => cases sign <;> rfl
  have sign (l : Signed (Fin n)) : (substLiteral rename l).positive=l.positive := by
    cases l with
    | mk v s => cases s <;> rfl
  intro l hl r hr same
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hl
  obtain ⟨other,ht,rfl⟩ := List.mem_map.mp hr
  rw [var_eq,var_eq] at same
  have left := used old ho
  have right := used other ht
  change (SupportCompression.rename p ne old.var).var=(SupportCompression.rename p ne other.var).var at same
  simp only [SupportCompression.rename,left,right,↓reduceDIte] at same
  have original := (SupportCompression.selected p).index.encode_injective same
  have equal := congrArg Subtype.val original
  change (substLiteral rename old).positive=(substLiteral rename other).positive
  rw [sign,sign]
  exact coherent old ho other ht equal

theorem rejected_count {n : Nat} (row : List (Signed (Fin n))) :
    count (fun a => !clause row a) = if falsifiable row then 2^(n-support row) else 0 := by
  cases h : falsifiable row with
  | false =>
    have no : (fun a => !clause row a) = (fun _ => false) := by
      funext a
      cases ha : clause row a with
      | true => rfl
      | false =>
        have coherent := coherent_of_falsifier row a ha
        have yes := (falsifiable_eq_true row).mpr coherent
        simp [h] at yes
    rw [no,count_false]
    rfl
  | true =>
    have coherent := (falsifiable_eq_true row).mp h
    rw [falsifier_cube row (counterAssignment row) (counter_falsifies row coherent),count_agrees]
    have partition := free_required (CNFDensity.pins row (counterAssignment row))
    rw [required_independent] at partition
    simp only [ite_true]
    congr 1
    omega

theorem triple_flag {n : Nat} (a b c : List (Signed (Fin n))) :
    falsifiable (a++b++c) = (falsifiable (a++b) && falsifiable (a++c) && falsifiable (b++c)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,falsifiable_eq_true]
  constructor
  · intro h
    have ab := ((coherent_append (a++b) c).mp h).1
    have ac : Coherent (a++c) := coherent_subset _ _ (by
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact List.mem_append_left _ (List.mem_append_left _ hl)
      · exact List.mem_append_right _ hl) h
    have bc : Coherent (b++c) := coherent_subset _ _ (by
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact List.mem_append_left _ (List.mem_append_right _ hl)
      · exact List.mem_append_right _ hl) h
    exact ⟨⟨ab,ac⟩,bc⟩
  · rintro ⟨⟨ab,ac⟩,bc⟩
    exact coherent_triple a b c ab ac bc

end NPFormal.ClauseCompatibility
