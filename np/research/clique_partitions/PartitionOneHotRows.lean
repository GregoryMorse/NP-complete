import PartitionOneHotDomains
import PartitionBinaryPlan
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionOneHotRows
open CliquePartitionWords PartitionDomains PartitionOneHotDomains GadgetSubstitution

abbrev tapeBits {n k : Nat} (w : DomainWord n k) : Bits n k :=
  ((OneHotTables.words (table n k)).encode w).val

def earlier {n : Nat} (k : Nat) (i : Fin n) (a : Nat) : List (Signed (Fin (fields n k))) :=
  (List.finRange n).filterMap fun j =>
    if h : j.val<i.val ∧ a<labels k j then some (lit j a h.2) else none

theorem earlier_true {n k : Nat} (w : DomainWord n k) (i : Fin n) (a : Nat) :
    (earlier k i a).any (fun b => b.eval (tapeBits w))=true ↔ ∃ j : Fin n,j.val<i.val ∧ w.val j=a := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b,belongs,hit⟩
    obtain ⟨j,_,code⟩ := List.mem_filterMap.mp belongs
    by_cases h : j.val<i.val ∧ a<labels k j
    · rw [dite_eq_left h] at code
      obtain rfl := Option.some.inj code
      exact ⟨j,h.1,(beq_iff_eq.mp ((read w j a h.2).symm.trans hit)).symm⟩
    · rw [dite_eq_right h] at code
      cases code
  · rintro ⟨j,before,eq⟩
    have fit : a<labels k j := List.mem_range.mp (eq ▸ w.property j)
    refine ⟨lit j a fit,List.mem_filterMap.mpr ⟨j,List.mem_finRange j,dite_eq_left ⟨before,fit⟩⟩,?_⟩
    exact (read w j a fit).trans (beq_iff_eq.mpr eq.symm)

def introduce {n k : Nat} (i : Fin n) (a : Fin (labels k i)) : List (Signed (Fin (fields n k))) :=
  (lit i a.val a.isLt).neg :: earlier k i (a.val-1)

def growth {n : Nat} (k : Nat) : Formula (Fin (fields n k)) :=
  (List.finRange n).flatMap fun i => ((List.finRange (labels k i)).filter fun a => 0<a.val).map (introduce i)

theorem growth_member {n k : Nat} (row : List (Signed (Fin (fields n k)))) : row∈growth k ↔
    ∃ (i : Fin n) (a : Fin (labels k i)),0<a.val ∧ introduce i a=row := by
  simp [growth,List.mem_flatMap,List.mem_map]

theorem grow {n k : Nat} (w : DomainWord n k) :
    evaluate .cnf (growth k) (tapeBits w)=true ↔ Growth w.val := by
  simp only [evaluate,rowTruth,List.any_map,Function.comp_def,id]
  rw [List.all_eq_true,predecessor]
  constructor
  · intro h i
    by_cases zero : w.val i=0
    · exact .inl zero
    · let a : Fin (labels k i) := ⟨w.val i,List.mem_range.mp (w.property i)⟩
      have member := (growth_member (introduce i a)).mpr ⟨i,a,by change 0<w.val i; omega,rfl⟩
      have accepted := h _ member
      change (!(lit i a.val a.isLt).eval (tapeBits w) || (earlier k i (a.val-1)).any _)=true at accepted
      rw [read w i a.val a.isLt] at accepted
      have witnesses := (earlier_true w i (a.val-1)).mp (by simpa [a] using accepted)
      obtain ⟨j,prior,eq⟩ := witnesses
      exact .inr ⟨j,prior,by change w.val j=w.val i-1 at eq; omega⟩
  · intro localRule row member
    obtain ⟨i,a,positive,rfl⟩ := (growth_member row).mp member
    change (!(lit i a.val a.isLt).eval (tapeBits w) || (earlier k i (a.val-1)).any _)=true
    rw [read w i a.val a.isLt,Bool.or_eq_true_iff]
    by_cases same : a.val=w.val i
    · right
      apply (earlier_true w i (a.val-1)).mpr
      rcases localRule i with zero|⟨j,prior,eq⟩
      · omega
      · exact ⟨j,prior,by omega⟩
    · exact .inl (by simp [same])

def mismatch {n k : Nat} (i j : Fin n) (a : Fin (labels k i)) : Option (List (Signed (Fin (fields n k)))) :=
  if h : a.val<labels k j then some [(lit i a.val a.isLt).neg,(lit j a.val h).neg] else none

def edgeRows (p : CliquePartitionWords.Instance) (k : Nat) : Formula (Fin (fields p.graph.n k)) :=
  (PartitionBinaryPlan.nonedges p.graph).flatMap fun (i,j) =>
    (List.finRange (labels k i)).filterMap (mismatch i j)

theorem edge_member (p : CliquePartitionWords.Instance) (k : Nat) (row : List (Signed (Fin (fields p.graph.n k)))) :
    row∈edgeRows p k ↔ ∃ (i j : Fin p.graph.n) (a : Nat) (first : a<labels k i) (second : a<labels k j),
      i.val<j.val ∧ p.graph.adjacent i j=false ∧ row=[(lit i a first).neg,(lit j a second).neg] := by
  simp only [edgeRows,List.mem_flatMap,List.mem_filterMap,Prod.exists,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,j,missing,a,code⟩
    obtain ⟨prior,off⟩ := (PartitionBinaryPlan.mem_nonedges _ i j).mp missing
    by_cases fit : a.val<labels k j
    · rw [mismatch,dite_eq_left fit] at code
      exact ⟨i,j,a.val,a.isLt,fit,prior,off,(Option.some.inj code).symm⟩
    · rw [mismatch,dite_eq_right fit] at code
      cases code
  · rintro ⟨i,j,a,first,second,prior,off,rfl⟩
    exact ⟨i,j,(PartitionBinaryPlan.mem_nonedges _ i j).mpr ⟨prior,off⟩,⟨a,first⟩,
      by rw [mismatch,dite_eq_left second]⟩

theorem compatible (p : CliquePartitionWords.Instance) (k : Nat) (w : DomainWord p.graph.n k) :
    evaluate .cnf (edgeRows p k) (tapeBits w)=true ↔ Compatible p.graph w.val := by
  simp only [evaluate,rowTruth,List.any_map,Function.comp_def,id]
  rw [List.all_eq_true]
  constructor
  · intro h i j prior equal
    cases edge : p.graph.adjacent i j
    · let a := w.val i
      have first : a<labels k i := List.mem_range.mp (w.property i)
      have second : a<labels k j := by
        change w.val i<labels k j
        rw [equal]
        exact List.mem_range.mp (w.property j)
      have bad := h _ ((edge_member p k _).mpr ⟨i,j,a,first,second,prior,edge,rfl⟩)
      simp only [List.any_cons,eval_neg,List.any_nil,Bool.or_false] at bad
      rw [read w i a first,read w j a second] at bad
      simp [a,equal] at bad
    · rfl
  · intro correct row listed
    obtain ⟨i,j,a,first,second,prior,off,rfl⟩ := (edge_member p k row).mp listed
    simp only [List.any_cons,eval_neg,List.any_nil,Bool.or_false]
    rw [read w i a first,read w j a second]
    by_cases matchI : a=w.val i
    · have diff : a≠w.val j := fun matchJ => Bool.noConfusion (off.symm.trans (correct i j prior (matchI.symm.trans matchJ)))
      rw [matchI] at diff
      simp [matchI,diff]
    · simp [matchI]

end NPFormal.PartitionOneHotRows
