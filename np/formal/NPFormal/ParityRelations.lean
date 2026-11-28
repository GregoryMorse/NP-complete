import NPFormal.ParityCensus
import NPFormal.OrdinaryCNF
import NPFormal.CountCubes
import NPFormal.IsolatedModels
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ParityRelations
open GadgetSubstitution MajorityClosure ParityCensus

def Even (w : Fin 4 → Bool) : Prop := w 3=Bool.xor (Bool.xor (w 0) (w 1)) (w 2)

instance evenDecidable (w : Fin 4 → Bool) : Decidable (Even w) :=
  inferInstanceAs (Decidable (w 3=Bool.xor (Bool.xor (w 0) (w 1)) (w 2)))

theorem even_world : ∀ u : Fin 16,Even (TemplateBridge.world 4 u.val) ↔ u.val∈evenWorlds := by
  decide +kernel

theorem even_encode (w : Fin 4 → Bool) : Even w ↔ BitCodes.encode 4 w∈evenWorlds := by
  have result := even_world ⟨BitCodes.encode 4 w,BitCodes.encode_lt 4 w⟩
  simpa only [BitCodes.decode_encode] using result

theorem encode_combine {n : Nat} (a b c : Fin n → Bool) :
    BitCodes.encode n (combine a b c)=ParityCensus.majority (BitCodes.encode n a) (BitCodes.encode n b) (BitCodes.encode n c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i<n
  · rw [BitCodes.encoded_bit _ ⟨i,low⟩]
    simp only [ParityCensus.majority,Nat.testBit_or,Nat.testBit_and]
    rw [BitCodes.encoded_bit a ⟨i,low⟩,BitCodes.encoded_bit b ⟨i,low⟩,BitCodes.encoded_bit c ⟨i,low⟩]
    rfl
  · have high : n≤i := by omega
    simp only [ParityCensus.majority,Nat.testBit_or,Nat.testBit_and,BitCodes.encoded_high_bit _ i high]
    rfl

def mask (relation : (Fin 4 → Bool) → Bool) : Fin 256 :=
  ⟨BitCodes.encode 8 (fun i => relation (TemplateBridge.world 4 (evenAt i))),BitCodes.encode_lt 8 _⟩

def codes (relation : (Fin 4 → Bool) → Bool) : List Nat := chosen (mask relation).val

theorem codes_mem (relation : (Fin 4 → Bool) → Bool) (u : Nat) :
    u∈codes relation ↔ u∈evenWorlds ∧ relation (TemplateBridge.world 4 u)=true := by
  rw [codes,chosen_mem]
  constructor
  · rintro ⟨i,same,selected⟩
    have accepted : relation (TemplateBridge.world 4 (evenAt i))=true := by
      change (BitCodes.encode 8 (fun j => relation (TemplateBridge.world 4 (evenAt j)))).testBit i.val=true at selected
      exact (BitCodes.encoded_bit (fun j => relation (TemplateBridge.world 4 (evenAt j))) i).symm.trans selected
    exact ⟨same ▸ evenAt_mem i,same ▸ accepted⟩
  · rintro ⟨member,accepted⟩
    obtain ⟨i,same⟩ := evenAt_complete member
    refine ⟨i,same,?_⟩
    change (BitCodes.encode 8 (fun j => relation (TemplateBridge.world 4 (evenAt j)))).testBit i.val=true
    rw [BitCodes.encoded_bit (fun j => relation (TemplateBridge.world 4 (evenAt j))) i]
    simpa only [same] using accepted

theorem codes_closed (relation : (Fin 4 → Bool) → Bool)
    (within : ∀ w,relation w=true → Even w) (stable : Closed (fun w => relation w=true)) :
    closed (codes relation)=true := by
  apply List.all_eq_true.mpr
  intro a am
  apply List.all_eq_true.mpr
  intro b bm
  apply List.all_eq_true.mpr
  intro c cm
  apply List.contains_iff_mem.mpr
  have aa := ((codes_mem relation a).mp am).2
  have bb := ((codes_mem relation b).mp bm).2
  have cc := ((codes_mem relation c).mp cm).2
  let result := combine (TemplateBridge.world 4 a) (TemplateBridge.world 4 b) (TemplateBridge.world 4 c)
  have accepted : relation result=true := stable _ _ _ aa bb cc
  have small (u : Nat) (member : u∈evenWorlds) : u<16 := by
    obtain ⟨i,rfl⟩ := evenAt_complete member
    exact evenAt_small i
  have combined : BitCodes.encode 4 result=ParityCensus.majority a b c := by
    rw [encode_combine,BitCodes.encode_world 4 a (small a ((codes_mem relation a).mp am).1),
      BitCodes.encode_world 4 b (small b ((codes_mem relation b).mp bm).1),
      BitCodes.encode_world 4 c (small c ((codes_mem relation c).mp cm).1)]
  rw [← combined]
  exact (codes_mem relation _).mpr ⟨(even_encode result).mp (within result accepted),
    by simpa only [BitCodes.decode_encode] using accepted⟩

theorem codes_capacity (relation : (Fin 4 → Bool) → Bool)
    (within : ∀ w,relation w=true → Even w) (stable : Closed (fun w => relation w=true)) :
    (codes relation).length≤4 := capacity (mask relation) (codes_closed relation within stable)

theorem count_le_codes (relation : (Fin 4 → Bool) → Bool) (within : ∀ w,relation w=true → Even w) :
    CountCubes.count relation≤(codes relation).length := by
  let accepted := (CanonicalColumns.columns 4).values.filter relation
  have injective (a b : Fin 4 → Bool) (same : BitCodes.encode 4 a=BitCodes.encode 4 b) : a=b :=
    (BitCodes.decode_encode 4 a).symm.trans ((congrArg (TemplateBridge.world 4) same).trans (BitCodes.decode_encode 4 b))
  have unique : (accepted.map (BitCodes.encode 4)).Nodup :=
    ((CanonicalColumns.columns 4).nodup.filter relation).map (BitCodes.encode 4)
      (fun a b different same => different (injective a b same))
  have subset : ∀ u∈accepted.map (BitCodes.encode 4),u∈codes relation := by
    intro u member
    obtain ⟨w,selected,rfl⟩ := List.mem_map.mp member
    have good := (List.mem_filter.mp selected).2
    exact (codes_mem relation _).mpr ⟨(even_encode w).mp (within w good),
      by simpa only [BitCodes.decode_encode] using good⟩
  have bound := unique.length_le_of_subset subset
  simpa only [List.length_map,accepted,CountCubes.count] using bound

theorem count_capacity (relation : (Fin 4 → Bool) → Bool)
    (within : ∀ w,relation w=true → Even w) (stable : Closed (fun w => relation w=true)) :
    CountCubes.count relation≤4 := Nat.le_trans (count_le_codes relation within) (codes_capacity relation within stable)

theorem binary_cnf_capacity (rows : Formula (Fin 4)) (width : ∀ row∈rows,row.length≤2)
    (within : ∀ w,evaluate .cnf rows w=true → Even w) : CountCubes.count (evaluate .cnf rows)≤4 :=
  count_capacity (evaluate .cnf rows) within (formula_closed rows width)

def flip (w : Fin 4 → Bool) (i : Fin 4) : Fin 4 → Bool :=
  fun j => if j=i then !(w j) else w j

theorem flip_even_world : ∀ i : Fin 4,∀ u : Fin 16,
    ¬Even (TemplateBridge.world 4 u.val) → Even (flip (TemplateBridge.world 4 u.val) i) := by
  decide +kernel

theorem flip_even (w : Fin 4 → Bool) (i : Fin 4) (odd : ¬Even w) : Even (flip w i) := by
  have result := flip_even_world i ⟨BitCodes.encode 4 w,BitCodes.encode_lt 4 w⟩
  rw [BitCodes.decode_encode] at result
  exact result odd

theorem flip_row (row : List (Signed (Fin 4))) (w : Fin 4 → Bool) (i : Fin 4)
    (absent : i∉row.map Signed.var) :
    row.any (fun l => l.eval (flip w i))=row.any (fun l => l.eval w) := by
  induction row with
  | nil => rfl
  | cons l rest ih =>
    have different : l.var≠i := by intro same;apply absent;simp [same]
    have later : i∉rest.map Signed.var := fun member => absent (by simp [member])
    simp only [List.any_cons,ih later]
    simp [Signed.eval,flip,different]

/-- A parity implicate on fewer than four ports is a tautology, even with raw repetitions. -/
theorem short_implicate (row : List (Signed (Fin 4))) (width : row.length≤3)
    (valid : ∀ w,Even w → row.any (fun l => l.eval w)=true) :
    ∀ w,row.any (fun l => l.eval w)=true := by
  classical
  have missing : ∃ i : Fin 4,i∉row.map Signed.var := by
    by_cases found : ∃ i : Fin 4,i∉row.map Signed.var
    · exact found
    · have every : ∀ i : Fin 4,i∈row.map Signed.var := by
        intro i
        apply Classical.byContradiction
        intro absent
        exact found ⟨i,absent⟩
      have tooMany := (List.nodup_finRange 4).length_le_of_subset (fun i _ => every i)
      simp only [List.length_finRange,List.length_map] at tooMany
      omega
  obtain ⟨i,absent⟩ := missing
  intro w
  by_cases even : Even w
  · exact valid w even
  · have accepted := valid (flip w i) (flip_even w i even)
    rw [flip_row row w i absent] at accepted
    exact accepted

theorem fixed_capacity (relation : (Fin 4 → Bool) → Bool)
    (within : ∀ w,relation w=true → Even w) (stable : Closed (fun w => relation w=true))
    (i : Fin 4) (sign : Bool) (fixed : ∀ w,relation w=true → w i=sign) : CountCubes.count relation≤2 := by
  apply Nat.le_trans (count_le_codes relation within)
  apply ParityCensus.fixed_capacity (mask relation) (codes_closed relation within stable) i sign
  apply List.all_eq_true.mpr
  intro u member
  have accepted := ((codes_mem relation u).mp member).2
  exact beq_iff_eq.mpr (fixed (TemplateBridge.world 4 u) accepted)

theorem flip_not_even_world : ∀ i : Fin 4,∀ u : Fin 16,
    Even (TemplateBridge.world 4 u.val) → ¬Even (flip (TemplateBridge.world 4 u.val) i) := by
  decide +kernel

theorem flip_not_even (w : Fin 4 → Bool) (i : Fin 4) (even : Even w) : ¬Even (flip w i) := by
  have result := flip_not_even_world i ⟨BitCodes.encode 4 w,BitCodes.encode_lt 4 w⟩
  rw [BitCodes.decode_encode] at result
  exact result even

theorem clause_lower (rows : Formula (Fin 4)) (within : ∀ w,evaluate .cnf rows w=true → Even w)
    (nonempty : ∃ w,evaluate .cnf rows w=true) : 4≤rows.length := by
  obtain ⟨w,accepted⟩ := nonempty
  apply IsolatedModels.clause_lower rows w accepted
  intro i
  cases flag : evaluate .cnf rows (IsolatedModels.flip w i) with
  | false => rfl
  | true => exact False.elim (flip_not_even w i (within w accepted) (within _ flag))

theorem no_short_rows (rows : Formula (Fin 4)) (width : ∀ row∈rows,row.length≤2)
    (within : ∀ w,evaluate .cnf rows w=true → Even w) (large : 4≤CountCubes.count (evaluate .cnf rows)) :
    ∀ row∈rows,2≤row.length := by
  intro row member
  have rowTrue : ∀ w,evaluate .cnf rows w=true → row.any (fun l => l.eval w)=true :=
    fun w accepted => List.all_eq_true.mp ((MajorityClosure.evaluate_eq rows w) ▸ accepted) row member
  cases row with
  | nil =>
    have noModel : (evaluate .cnf rows)=(fun _ => false) := by
      funext w
      cases flag : evaluate .cnf rows w with
      | false => rfl
      | true => exact False.elim (by have bad := rowTrue w flag;simp at bad)
    rw [noModel,CountCubes.count_false] at large
    omega
  | cons l rest =>
    cases rest with
    | nil =>
      have fixed : ∀ w,evaluate .cnf rows w=true → w l.var=l.positive := by
        intro w accepted
        have literal : l.eval w=true := by simpa using rowTrue w accepted
        cases sign : l.positive <;> simp_all [Signed.eval]
      have small := fixed_capacity (evaluate .cnf rows) within (formula_closed rows width) l.var l.positive fixed
      omega
    | cons next rest => simp

theorem not_closed : ¬Closed Even := by
  intro stable
  have accepted := stable (TemplateBridge.world 4 0) (TemplateBridge.world 4 3) (TemplateBridge.world 4 5)
    (by decide) (by decide) (by decide)
  have rejected : ¬Even (combine (TemplateBridge.world 4 0) (TemplateBridge.world 4 3) (TemplateBridge.world 4 5)) := by decide
  exact rejected accepted

end NPFormal.ParityRelations
