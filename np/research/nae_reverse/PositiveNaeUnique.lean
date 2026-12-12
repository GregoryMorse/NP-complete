import PositiveNaeAnchor

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PositiveNaeUnique
open PositiveNaeAnchor

def flip {n : Nat} (w : Fin n → Bool) (i j : Fin n) : Bool := if j = i then !(w j) else w j

def minority {n : Nat} (w : Fin n → Bool) (e : Edge n) : Fin n :=
  if w e.2.1 = w e.2.2 then e.1 else if w e.1 = w e.2.2 then e.2.1 else e.2.2

def Locked {n : Nat} (rows : List (Edge n)) (w : Fin n → Bool) : Prop :=
  rows.all (eval w) = true ∧
    ∀ x, rows.all (eval x) = true → x = w ∨ x = (fun j => !(w j))

theorem flipped_mono {n : Nat} (w : Fin n → Bool) (i : Fin n) (e : Edge n)
    (simple : Simple e) (allowed : eval w e = true) (thenFalse : eval (flip w i) e = false) :
    minority w e = i := by
  obtain ⟨a,b,c⟩ := e
  obtain ⟨ab,ac,bc⟩ := simple
  change a ≠ b at ab
  change a ≠ c at ac
  change b ≠ c at bc
  by_cases ia : a = i
  · subst i
    cases hA : w a <;> cases hB : w b <;> cases hC : w c <;>
      simp [minority,eval,flip,hA,hB,hC,ab,Ne.symm ab,ac,Ne.symm ac,
        TripleBridge.truth,FiniteRegions.indicator] at allowed thenFalse ⊢
  · by_cases ib : b = i
    · subst i
      cases hA : w a <;> cases hB : w b <;> cases hC : w c <;>
        simp [minority,eval,flip,hA,hB,hC,ab,bc,Ne.symm bc,
          TripleBridge.truth,FiniteRegions.indicator] at allowed thenFalse ⊢
    · by_cases ic : c = i
      · subst i
        cases hA : w a <;> cases hB : w b <;> cases hC : w c <;>
          simp [minority,eval,flip,hA,hB,hC,ac,bc,
            TripleBridge.truth,FiniteRegions.indicator] at allowed thenFalse ⊢
      · have same : eval (flip w i) (a,b,c) = eval w (a,b,c) := by
          simp [eval,flip,ia,ib,ic]
        rw [same,allowed] at thenFalse
        contradiction

theorem variable_lower {n : Nat} (two : 2 ≤ n) (rows : List (Edge n)) (w : Fin n → Bool)
    (simple : ∀ e ∈ rows, Simple e) (locked : Locked rows w) : n ≤ rows.length := by
  have hit (i : Fin n) : ∃ e ∈ rows, eval (flip w i) e = false := by
    apply Classical.byContradiction
    intro absent
    have sat : rows.all (eval (flip w i)) = true := List.all_eq_true.mpr (fun x mem => by
      cases h : eval (flip w i) x
      · exact False.elim (absent ⟨x,mem,h⟩)
      · rfl)
    rcases locked.2 _ sat with same | twisted
    · have eq := congrFun same i
      cases h : w i <;> simp [flip,h] at eq
    · let j : Fin n := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have ne : j ≠ i := by
        intro same
        have eq := congrArg Fin.val same
        by_cases index : i.val = 0 <;> simp [j,index] at eq <;> omega
      have eq := congrFun twisted j
      cases h : w j <;> simp [flip,ne,h] at eq
  have included : List.finRange n ⊆ rows.map (minority w) := by
    intro i _
    obtain ⟨e,mem,rejected⟩ := hit i
    exact List.mem_map.mpr ⟨e,mem,flipped_mono w i e (simple e mem)
      (List.all_eq_true.mp locked.1 e mem) rejected⟩
  simpa using (List.nodup_finRange n).length_le_of_subset included

theorem phase_locked (b : Bool) : Locked phase (phaseWord b) := by
  refine ⟨phase_word b,?_⟩
  intro w sat
  have eq := (phase_semantics w).mp sat
  have same : w = phaseWord (w 0) := by
    funext j
    have opts : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by
      have := j.isLt
      omega
    rcases opts with v | v | v | v | v
    · rw [show j = 0 from Fin.ext v]; rfl
    · rw [show j = 1 from Fin.ext v]; exact eq.1
    · rw [show j = 2 from Fin.ext v]; exact eq.2.1
    · rw [show j = 3 from Fin.ext v]; exact eq.2.2.1
    · rw [show j = 4 from Fin.ext v]; exact eq.2.2.2
  by_cases h : w 0 = b
  · exact Or.inl (h ▸ same)
  · have opposite : w 0 = !b := by
      cases hb : b <;> cases hw : w 0 <;> simp [hb,hw] at h ⊢
    refine Or.inr (same.trans ?_)
    rw [opposite]
    funext j
    simp [phaseWord]
    split <;> simp

end NPFormal.PositiveNaeUnique
