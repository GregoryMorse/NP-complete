import RankFamily
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverRank
open NPFormal SteinerBridge FiniteRegions

namespace Family
variable {u d b : Nat}

def extra (u d b : Nat) : Edge (table u d b) → Bool
  | .root r => decide (r.val≠0)
  | .incidence _ _ _ => true

theorem on (r : Fin (u+1)) (e : Fin u) :
    incidence (extra u d b) r e=(table u d b).has r e := by
  unfold incidence
  split
  · next h => exact h.symm
  · next h => exact (Bool.eq_false_iff.mpr h).symm

theorem touches (pos : 0<d) (le : d≤u) (r : Fin (u+1)) :
    active (extra u d b) r=true := by
  by_cases zero : r.val=0
  · let e : Fin u := ⟨0,by omega⟩
    exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨e,List.mem_finRange _,
      by rw [on]; simp [table,zero,e]; omega⟩))
  exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true zero))

theorem reach (pos : 0<d) (_le : d≤u) (link : b<u) : connected (extra u d b) := by
  let e : Fin u := ⟨0,by omega⟩
  let r : Fin (u+1) := ⟨b+1,by omega⟩
  have bridge : Reach (extra u d b) (.element e) :=
    Reach.toElement (r:=r) (Reach.fromRoot (by simp [extra,r])) (by rw [on]; simp [table,e,r])
  have all : ∀ i,Reach (extra u d b) (.row i) := by
    intro i
    by_cases zero : i.val=0
    · exact Reach.toRow bridge (by rw [on]; simp [table,e,zero]; omega)
    exact Reach.fromRoot (by simp [extra,zero])
  exact ⟨fun a => Reach.toElement (all (owner d a)) (by rw [on,mem]; exact Or.inl rfl),
    fun i _ => all i⟩

theorem degrees (pos : 0<d) (link : b<u) (e : Fin u) :
    elementDegree (extra u d b) e=1+indicator (decide (e.val=0)) := by
  let r : Fin (u+1) := ⟨b+1,by omega⟩
  change card (List.finRange (u+1)) (fun i => incidence (extra u d b) i e)=_
  by_cases eq : e.val=0
  · have neg : r≠owner d e := by simp [r,owner,eq,pos]
    have per (i : Fin (u+1)) :
        indicator (incidence (extra u d b) i e)=
          indicator (decide (i=owner d e))+indicator (decide (i=r)) := by
      have m : incidence (extra u d b) i e=true ↔ i=owner d e ∨ i=r := by
        rw [on,mem]
        simp only [eq,and_true,Fin.ext_iff,r]
      by_cases a : i=r
      · subst i
        simp [indicator,neg,m]
      simp only [indicator,m,decide_eq_true_eq,a,or_false,↓reduceIte,Nat.add_zero]
    rw [card_mass,mass_congr _ _ _ per,mass_add,← card_mass,← card_mass,one,one]
    simp [eq,indicator]
  · have per (i : Fin (u+1)) : incidence (extra u d b) i e=decide (i=owner d e) := by
      apply Bool.eq_iff_iff.mpr
      rw [on,mem]
      simp [eq]
    rw [funext per,one]
    simp [eq,indicator]

theorem incidenceTotal (pos : 0<d) (link : b<u) :
    incidenceCount (extra u d b)=u+1 := by
  let e : Fin u := ⟨0,by omega⟩
  have eq (a : Fin u) : elementDegree (extra u d b) a=1+indicator (decide (a=e)) := by
    rw [degrees pos link]
    simp only [Fin.ext_iff,e]
  change mass (List.finRange u) (elementDegree (extra u d b))=_
  rw [mass_congr _ _ _ eq,mass_add,mass_const,List.length_finRange,← card_mass,one,Nat.one_mul]

theorem rootTotal (pos : 0<d) (le : d≤u) (link : b<u) :
    rootCost (extra u d b)+d=u+1 := by
  have per (i : Fin (u+1)) :
      degree (extra u d b) i=(if extra u d b (.root i) then rowSize (table u d b) i else 0)+
        d*indicator (decide (i=0)) := by
    have same : degree (extra u d b) i=rowSize (table u d b) i := by
      unfold degree rowSize
      rw [show incidence (extra u d b) i=(table u d b).has i from funext (on i)]
    by_cases h : i=0
    · subst i
      rw [same,firstSize u d b le]
      simp [extra,indicator]
    simp [same,h,extra,indicator]
  have sum := (total (extra u d b)).symm.trans (incidenceTotal pos link)
  rw [mass_congr _ _ _ per,mass_add,mass_mul,← card_mass,one,Nat.mul_one] at sum
  exact sum

theorem spanning (pos : 0<d) (le : d≤u) (link : b<u) :
    tree (extra u d b) := by
  refine ⟨reach pos le link,?_⟩
  have roots : card (List.finRange (u+1)) (fun i => extra u d b (.root i))+1=u+1 := by
    have budget := card_complement (List.finRange (u+1)) (fun i => decide (i=0))
    rw [one,List.length_finRange] at budget
    simpa [extra] using budget
  have eq : active (extra u d b)=(fun _ => true) := funext (touches pos le)
  rw [eq,incidenceTotal pos link]
  change card (List.finRange (u+1)) (fun i => extra u d b (.root i))+(u+1)=
    card (List.finRange (u+1)) (fun _ => true)+u
  rw [show card (List.finRange (u+1)) (fun _ => true)=u+1 by simp [card,List.filter_eq_self.mpr]]
  omega

theorem affordable (pos : 0<d) (le : d≤u) (link : b<u) {c B : Nat}
    (cheap : c<d) (enough : u*(c+1)≤B) : accepts (net (table u d b) c B) (extra u d b) := by
  refine ⟨spanning pos le link,?_⟩
  change rootCost (extra u d b)+incidenceCount (extra u d b)*c≤B
  have := rootTotal pos le link
  rw [incidenceTotal pos link,Nat.add_mul,Nat.one_mul]
  rw [Nat.mul_add,Nat.mul_one] at enough
  omega

theorem outside (pos : 0<d) (le : d≤u) (x : Fin (u+1) → Bool) :
    encode (table u d b) x ≠ extra u d b := by
  intro eq
  let e : Fin u := ⟨0,by omega⟩
  have off : x 0=false := congrFun eq (.root 0)
  have on' : x 0=true := congrFun eq (.incidence 0 e (by simp [table,e]; omega))
  exact Bool.false_ne_true (off.symm.trans on')

end Family
end CoverRank
