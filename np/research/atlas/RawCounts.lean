import NPFormal.ColorObstruction

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RawCounts

/-- Pair the elements of any duplicate-free list closed under a free involution. -/
theorem paired {α : Type} (f : α → α) (inv : ∀ a, f (f a) = a)
    (xs : List α) (unique : xs.Nodup) (closed : ∀ x ∈ xs, f x ∈ xs)
    (free : ∀ x ∈ xs, f x ≠ x) : xs.length % 2 = 0 := by
  classical
  cases xs with
  | nil => rfl
  | cons a xs =>
    have no := (List.nodup_cons.mp unique).1
    have ne := free a (by simp)
    have mem : f a ∈ xs := (List.mem_cons.mp (closed a (by simp))).resolve_left ne
    have sub : ∀ x ∈ xs.erase (f a), x ∈ a :: xs :=
      fun x h => List.mem_cons_of_mem _ (List.mem_of_mem_erase h)
    have next : ∀ x ∈ xs.erase (f a), f x ∈ xs.erase (f a) := by
      intro x hx
      have nx : x ≠ a := fun e => no (e ▸ List.mem_of_mem_erase hx)
      have nf : f x ≠ f a := by
        intro e
        have h := congrArg f e
        simp only [inv] at h
        exact nx h
      have na : f x ≠ a := by
        intro e
        have h : x = f a := (inv x).symm.trans (congrArg f e)
        exact (List.nodup_cons.mp unique).2.not_mem_erase (h ▸ hx)
      exact (List.mem_erase_of_ne nf).mpr ((List.mem_cons.mp (closed _ (sub x hx))).resolve_left na)
    have ih := paired f inv _ ((List.nodup_cons.mp unique).2.erase _) next
      (fun x hx => free x (sub x hx))
    have len := (List.perm_cons_erase mem).length_eq
    simp only [List.length_cons] at len ⊢
    omega
termination_by xs.length
decreasing_by
  classical
  subst_vars
  have len := (List.perm_cons_erase mem).length_eq
  simp only [List.length_cons] at len ⊢
  omega

abbrev Lit (V : Type) := V × Bool

def read {V : Type} (x : V → Bool) (a : Lit V) := x a.1 == a.2

def accepts {V : Type} (rows : List (Lit V × Lit V × Lit V)) (x : V → Bool) : Prop :=
  ∀ r ∈ rows, ¬(read x r.1 = read x r.2.1 ∧ read x r.1 = read x r.2.2)

theorem nae_even {V : Type} (v : V) (rows : List (Lit V × Lit V × Lit V))
    (xs : List (V → Bool)) (unique : xs.Nodup) (spec : ∀ x, x ∈ xs ↔ accepts rows x) :
    xs.length % 2 = 0 := by
  let f (x : V → Bool) := fun j => !x j
  have inv : ∀ x, f (f x) = x := by intro x; funext j; simp [f]
  apply paired f inv xs unique
  · intro x hx
    have flip (a : Lit V) : read (f x) a = !read x a := by
      unfold read f
      cases x a.1 <;> cases a.2 <;> decide
    apply (spec _).mpr
    intro r hr
    simp only [flip]
    exact fun h => (spec x).mp hx r hr ⟨Bool.not_inj h.1, Bool.not_inj h.2⟩
  · intro x _ h
    have bad : (!x v) = x v := congrFun h v
    cases hv : x v <;> simp [hv] at bad

/-- Reverse a finite palette. At most one color is fixed. With any edge
    the proper colorings therefore form pairs, including for odd palettes. -/
def mirror {k : Nat} (c : Fin k) : Fin k := ⟨k-1-c.val, by omega⟩

theorem mirror_inv {k : Nat} (c : Fin k) : mirror (mirror c) = c := by
  apply Fin.ext
  simp only [mirror]
  omega

theorem edge_even {V : Type} {k : Nat} (edges : List (V × V))
    (e : V × V) (he : e ∈ edges) (xs : List (V → Fin k)) (unique : xs.Nodup)
    (spec : ∀ x, x ∈ xs ↔ ∀ a ∈ edges, x a.1 ≠ x a.2) : xs.length % 2 = 0 := by
  let f (x : V → Fin k) := fun v => mirror (x v)
  have inv : ∀ x, f (f x) = x := fun x => funext fun _ => mirror_inv _
  apply paired f inv xs unique
  · intro x hx
    apply (spec _).mpr
    intro a ha same
    have h := congrArg mirror same
    apply (spec _).mp hx a ha
    simpa only [f,mirror_inv] using h
  · intro x hx same
    apply (spec _).mp hx e he
    have left := congrArg Fin.val (congrFun same e.1)
    have right := congrArg Fin.val (congrFun same e.2)
    simp only [f,mirror] at left right
    apply Fin.ext
    omega

theorem odd_readout (models k n : Nat) (edgeless : k^n = 1+2*models) :
    (k^n-1)/2 = models := by omega

theorem phase_test (models : Nat) : 2*(1+2*models) = 2 ↔ models = 0 := by omega

/-- A nontrivial palette dividing twice an odd count supplies a divisor of
    the odd part. The two-color case is excluded separately by bipartiteness. -/
theorem palette_divisor {k a : Nat} (large : 3 ≤ k) (h : k ∣ 2 * a) :
    let d := if k % 2 = 0 then k / 2 else k
    2 ≤ d ∧ d ∣ a := by
  dsimp
  split
  · next even =>
    have eq : k = 2 * (k / 2) := by omega
    exact ⟨by omega, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (eq ▸ h)⟩
  · next odd =>
    have cop : k.Coprime 2 := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, show k % 2 = 1 by omega]
      decide
    exact ⟨by omega, cop.dvd_of_dvd_mul_left h⟩

/-- After an offset M-r, the divisor is automatically coprime to 2M. -/
theorem digit_coprime {d b q : Nat} (hq : d ∣ 1 + b * (q+1)) : d.Coprime b := by
  apply Nat.gcd_eq_one_iff.mpr
  intro c cd cb
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd cb (q+1))).mpr
    (Nat.dvd_trans cd hq))

private theorem digit_sub {d b q z : Nat}
    (hq : d ∣ 1 + b * (q+1)) (hz : d ∣ 1 + b * (z+1)) : d ∣ q-z := by
  apply (digit_coprime hq).dvd_of_dvd_mul_left
  rw [Nat.mul_sub]
  rw [Nat.mul_succ] at hq hz
  have eq : b*q - b*z = (1 + (b*q+b)) - (1 + (b*z+b)) := by omega
  rw [eq]
  exact Nat.dvd_sub hq hz

/-- One step of the adaptive reconstruction. z is the modular-inverse
    answer in [0,d). No factorization or access to a coloring is assumed. -/
theorem palette_step {m M r q d z : Nat}
    (known : m = r + M*q) (small : r < M) (growth : 2 ≤ d)
    (obs : d ∣ 1 + 2 * (m + (M-r))) (hz : z < d)
    (digit : d ∣ 1 + 2*M*(z+1)) :
    2*M ≤ M*d ∧ r+M*z < M*d ∧ ∃ q', m = r+M*z + (M*d)*q' := by
  have lookup : d ∣ 1 + 2*M*(q+1) := by
    rw [Nat.mul_assoc, Nat.mul_succ]
    have eq : M*q + M = m + (M-r) := by omega
    rwa [eq]
  have zq : z ≤ q := by
    apply Classical.byContradiction
    intro h
    have := Nat.le_of_dvd (show 0 < z-q by omega) (digit_sub digit lookup)
    omega
  obtain ⟨w, hw⟩ := digit_sub lookup digit
  have eq : q = z + d*w := by omega
  refine ⟨?_, ?_, w, ?_⟩
  · rw [Nat.mul_comm 2 M]
    exact Nat.mul_le_mul_left M growth
  · have := Nat.mul_le_mul_left M hz
    rw [Nat.mul_succ] at this
    omega
  · rw [known, eq, Nat.mul_add, Nat.mul_assoc M d w, Nat.add_assoc]

/-- On crossing the known assignment bound, the residue is the answer. -/
theorem palette_finish {m M r q n : Nat} (known : m = r + M*q)
    (bound : m ≤ 2^n) (done : 2^n < M) : m = r := by
  cases q with
  | zero => simpa using known
  | succ q => rw [Nat.mul_succ] at known; omega

private theorem equal_counts {k : Nat} (labels : List (Fin k)) (nd : labels.Nodup)
    (ys : List (Fin k)) (all : ∀ c ∈ ys, c ∈ labels) (b : Nat)
    (same : ∀ c ∈ labels, ys.count c = b) : ys.length = labels.length * b := by
  induction labels generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons c ys => exact False.elim (List.not_mem_nil (all c (by simp)))
  | cons c cs ih =>
    let drop := fun x => decide (¬ (x == c) = true)
    have rest : (ys.filter drop).length = cs.length * b := by
      apply ih (List.nodup_cons.mp nd).2
      · intro x hx
        obtain ⟨mem, ne⟩ := List.mem_filter.mp hx
        exact (List.mem_cons.mp (all x mem)).resolve_left (by simpa [drop] using ne)
      · intro x hx
        have ne : x ≠ c := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hx)
        rw [List.count_filter (show drop x by simp [drop,ne])]
        exact same x (by simp [hx])
    have split := List.length_eq_countP_add_countP (fun x => x == c) (l := ys)
    rw [List.countP_eq_length_filter, ← List.count_eq_length_filter,
        List.countP_eq_length_filter, same c (by simp)] at split
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, ← rest]
    exact split

/-- On a nonempty vertex set the color at v is uniform under relabeling. -/
theorem palette_dvd {V : Type} {k : Nat} (v : V) (edges : List (V × V))
    (xs : List (V → Fin k)) (unique : xs.Nodup)
    (spec : ∀ x, x ∈ xs ↔ ∀ a ∈ edges, x a.1 ≠ x a.2) : k ∣ xs.length := by
  cases k with
  | zero =>
    cases xs with
    | nil => exact Nat.dvd_refl 0
    | cons x _ => exact Fin.elim0 (x v)
  | succ k =>
    let ys := xs.map (fun x => x v)
    have le (a b : Fin (k+1)) : ys.count a ≤ ys.count b := by
      let swap := fun c => if c = a then b else if c = b then a else c
      have twice (c : Fin (k+1)) : swap (swap c) = c := by
        unfold swap
        split <;> grind
      let f := fun (x : V → Fin (k+1)) j => swap (x j)
      have inv (x) : f (f x) = x := funext fun _ => twice _
      have perm : (xs.map f).Perm xs := by
        have nd : (xs.map f).Nodup := List.Pairwise.map f
          (fun x y ne eq => ne (by simpa only [inv] using congrArg f eq)) unique
        have closed (x) (hx : x ∈ xs) : f x ∈ xs := by
          apply (spec _).mpr
          intro e he eq
          apply (spec x).mp hx e he
          simpa only [f,twice] using congrArg swap eq
        apply (List.perm_ext_iff_of_nodup nd unique).mpr
        intro x
        constructor
        · intro hx
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          exact closed y hy
        · exact fun hx => List.mem_map.mpr ⟨f x, closed x hx, inv x⟩
      have mem : ys.map swap = (xs.map f).map (fun x => x v) := by simp [ys,f,Function.comp_def]
      have h := List.count_le_count_map (l:=ys) (x:=a) (f:=swap)
      rw [mem, (perm.map (fun x => x v)).count_eq, show swap a = b by simp [swap]] at h
      exact h
    have eq := equal_counts (List.finRange (k+1)) (List.nodup_finRange _) ys
      (fun c _ => List.mem_finRange c) (ys.count 0)
      (fun c _ => Nat.le_antisymm (le c 0) (le 0 c))
    rw [List.length_finRange] at eq
    exact ⟨ys.count 0, by simpa [ys] using eq⟩

end NPFormal.RawCounts
