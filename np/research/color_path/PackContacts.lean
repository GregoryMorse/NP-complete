import PackFourSound
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed

variable {es : Graph} {b : Row} {v : Nat}

def links (es : Graph) (v : Nat) :=
  (List.range 6).filter (fun u => decide ((u,v) ∈ es))

theorem mem_links {u : Nat} : u ∈ links es v ↔ u<6 ∧ (u,v) ∈ es := by simp [links]

theorem outside (i : Nat) (lt : i<6) : i ∉ slots 4 := by rw [slot_mem]; omega

theorem at_pin (r : Row) (q : Color) : base r q.val = q := by
  rcases (by decide : ∀ c : Color, c=0 ∨ c=1 ∨ c=2) q with rfl|rfl|rfl <;> rfl

/-- If one private vertex always has the same color, substituting
    that pin for it would realize the same relation at order three. -/
theorem variable_color (h : Simple 4 es) (sat : Decision (slots 4) es b)
    (m : v ∈ slots 4) (q : Color) :
    ∃ r : Row, ∃ f ∈ extend (slots 4) (base r), legal es f = true ∧ f v ≠ q := by
  apply Classical.byContradiction
  intro no
  let fix := fun i : Nat => if i = v then q.val else i
  let graph := es.map (fun e => (fix e.1,fix e.2))
  have pin : q.val < 6 := by omega
  have far := (slot_mem.mp m).1
  have realize (r : Row) (diff : r ≠ b) :
      ∃ f : Word, (∀ i, i ∉ (slots 4).erase v → f i = base r i) ∧
        ∀ e ∈ graph, f e.1 ≠ f e.2 := by
    obtain ⟨f,free,good⟩ := (exists_color _ _ _).mp ((sat r).mpr diff)
    have forced : f v=q := Classical.byContradiction fun ne =>
      no ⟨r,f,movable.mpr free,(legal_iff _ _).mpr good,ne⟩
    refine ⟨put f v (base r v),?_,?_⟩
    · intro i hi
      by_cases eq : i=v
      · simp [eq,put]
      rw [List.mem_erase_of_ne eq] at hi
      simp [put,eq,free i hi]
    · have law (i : Nat) : put f v (base r v) (fix i) = f i := by
        by_cases eq : i=v
        · simp [put,fix,eq,show q.val≠v by omega,free q.val (outside _ pin),at_pin,forced]
        · simp [put,fix,eq]
      intro e he
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp he
      change put _ _ _ (fix a.1) ≠ put _ _ _ (fix a.2)
      rw [law,law]
      exact good _ ma
  have fit : Fits ((slots 4).erase v) graph := by
    have diff : opposite b ≠ b := (by rintro ⟨a,c,d⟩; revert a c d; decide : ∀ r, opposite r ≠ r) _
    obtain ⟨f,_,yes⟩ := realize _ diff
    have side (i : Nat) (x : live (slots 4) i) : live ((slots 4).erase v) (fix i) := by
      by_cases eq : i=v
      · exact Or.inl (by simp [fix,eq,pin])
      simp only [live,fix,eq,ite_false,List.mem_erase_of_ne eq]
      exact x
    refine ⟨h.fits.1.erase _,fun i hi => h.fits.2.1 _ (List.mem_of_mem_erase hi),?_⟩
    intro e he
    refine ⟨fun eq => yes _ he (congrArg f eq),?_⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact ⟨side _ (h.fits.2.2 _ ha).2.1,side _ (h.fits.2.2 _ ha).2.2⟩
  have works : Decision ((slots 4).erase v) graph b := by
    intro r
    rw [exists_color]
    refine ⟨?_,realize _⟩
    rintro ⟨f,free,good⟩ same
    apply (sat r).mp _ same
    apply (exists_color _ _ _).mpr
    refine ⟨fun i => f (fix i),?_,?_⟩
    · intro i hi
      have ne : i≠v := fun eq => hi (eq.symm ▸ m)
      simpa only [fix,ne,ite_false] using free i (by rw [List.mem_erase_of_ne ne]; assumption)
    · intro e he
      exact good _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  exact impossible_three fit works (by rw [List.length_erase_of_mem m]; rfl)

def options : List Nat → List (List Nat)
  | [] => [[]]
  | a::xs => let t := options xs; t ++ t.map (a :: ·)

theorem possibilities (xs : List Nat) (p : Nat → Bool) : xs.filter p ∈ options xs := by
  induction xs with
  | nil => simp [options]
  | cons a xs ih =>
    cases h : p a <;> simp [h,options,ih]

def allows (xs : List Nat) (r : Row) (c : Color) := xs.all (fun i => base r i != c)

theorem classify : ∀ t ∈ options (List.range 6), ∀ b ∈ rows,
    (∀ r ∈ rows, r ≠ b → ∃ c : Color, allows t r c = true) →
    (∀ q : Color, ∃ r ∈ rows, ∃ c : Color, allows t r c = true ∧ c ≠ q) →
    t ∈ ext := by decide +kernel

theorem open_color (t : List Nat) (m : t ∈ ext) (r : Row) :
    ∃ c : Color, allows t r c = true :=
  (by decide +kernel : ∀ s ∈ ext, ∀ row ∈ rows, ∃ c : Color, allows s row c = true) t m r (listed _)

theorem allowed (h : Simple 4 es) (sat : Decision (slots 4) es b) (m : v ∈ slots 4) :
    links es v ∈ ext := by
  have good (r : Row) (f : Word) (mem : f ∈ extend (slots 4) (base r)) (ok : legal es f = true) :
      allows (links es v) r (f v) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨lt,e⟩ := mem_links.mp hi
    have ne : f i ≠ f v := (legal_iff _ _).mp ok _ e
    simpa [movable.mp mem _ (outside _ lt)] using ne
  apply classify _ (possibilities _ _) _ (listed b)
  · intro r _ diff
    obtain ⟨f,hf,valid⟩ := List.countP_pos_iff.mp ((sat r).mpr diff)
    exact ⟨_,good _ _ hf valid⟩
  · intro q
    obtain ⟨r,f,hf,valid,ne⟩ := variable_color h sat m q
    exact ⟨r,listed _,_,good _ _ hf valid,ne⟩

end TernaryColor.Packed
