import NPFormal.GraphMap.TableIncidence
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.IncidenceDecisions
open FiniteDomainTables HiddenTableCodec TableIncidence

def variableSlot (p : Instance) (i : Fin (order p)) : Option {v // i=variableId p v} :=
  if inside : i.val<p.n then some ⟨⟨i.val,inside⟩,Fin.ext rfl⟩ else none

def tableSlot (p : Instance) (i : Fin (order p)) : Option {t // i=tableId p t} :=
  if inside : p.n≤i.val then
    let t : Fin p.tables.length := ⟨i.val-p.n,by
      have h : i.val < p.n+p.tables.length := i.isLt
      omega⟩
    some ⟨t,Fin.ext (by change i.val=p.n+(i.val-p.n); omega)⟩
  else none

theorem variableSlot_at (p : Instance) (v : Fin p.n) :
    variableSlot p (variableId p v)=some ⟨v,rfl⟩ := by
  unfold variableSlot
  rw [dite_eq_left (show (variableId p v).val<p.n from v.isLt)]
  exact congrArg some (Subtype.ext (Fin.ext rfl))

theorem tableSlot_at (p : Instance) (t : Fin p.tables.length) :
    tableSlot p (tableId p t)=some ⟨t,rfl⟩ := by
  unfold tableSlot
  rw [dite_eq_left (show p.n≤(tableId p t).val from Nat.le_add_right _ _)]
  apply congrArg some
  apply Subtype.ext
  apply Fin.ext
  change p.n+t.val-p.n=t.val
  omega

def neededBit (p : Instance) (i j : Fin (order p)) : Bool :=
  match variableSlot p i,tableSlot p j with
  | some v,some t => (p.tables.get t.val).scope.contains v.val
  | _,_ => false

theorem needed_iff (p : Instance) (i j : Fin (order p)) :
    neededBit p i j=true ↔ needed p i j := by
  constructor
  · intro yes
    cases vCase : variableSlot p i <;> cases tCase : tableSlot p j <;>
      simp [neededBit,vCase,tCase] at yes
    next v t => exact ⟨v.val,t.val,v.property,t.property,yes⟩
  · rintro ⟨v,t,iv,jt,scope⟩
    subst i j
    rw [neededBit,variableSlot_at,tableSlot_at]
    exact List.contains_iff_mem.mpr scope

def localBit (p : Instance) (v : Fin p.n) (t : Fin p.tables.length)
    (a : labelType p (variableId p v)) (b : labelType p (tableId p t)) : Bool :=
  let block := p.tables.get t
  let label := (p.domain v).get (readVariable p v a)
  let selected := block.tuples.get (readTable p t b)
  block.scope.contains v &&
    (List.finRange block.scope.length).all (fun c =>
      if block.scope.get c=v then selected[c.val]? == some label else true)

theorem local_iff (p : Instance) (v : Fin p.n) (t : Fin p.tables.length)
    (a : labelType p (variableId p v)) (b : labelType p (tableId p t)) :
    localBit p v t a b=true ↔
      v∈(p.tables.get t).scope ∧ ∀ c : Fin (p.tables.get t).scope.length,
        (p.tables.get t).scope.get c=v →
          ((p.domain v).get (readVariable p v a),(readTable p t b).val) ∈ tuplesAt (p.tables.get t) c := by
  simp only [localBit,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    List.contains_iff_mem]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro c
  split
  · next matched =>
    let location := (coordinate (p.tables.get t) c (readTable p t b)
      ((p.domain v).get (readVariable p v a)))
    exact ⟨fun present _ => location.mpr (beq_iff_eq.mp present),
      fun verified => beq_iff_eq.mpr (location.mp (verified matched))⟩
  · next different =>
    exact ⟨fun _ same => (different same).elim,fun _ => rfl⟩

def linksBit (p : Instance) (i j : Fin (order p)) (a : labelType p i) (b : labelType p j) : Bool :=
  match variableSlot p i,tableSlot p j with
  | some v,some t => localBit p v.val t.val (v.property ▸ a) (t.property ▸ b)
  | _,_ => false

theorem links_iff (p : Instance) (i j : Fin (order p)) (a : labelType p i) (b : labelType p j) :
    linksBit p i j a b=true ↔ links p i j a b := by
  constructor
  · intro good
    cases vCase : variableSlot p i <;> cases tCase : tableSlot p j <;>
      simp [linksBit,vCase,tCase] at good
    next v t =>
      obtain ⟨scope,rows⟩ := (local_iff p v.val t.val (v.property ▸ a) (t.property ▸ b)).mp good
      exact ⟨v.val,t.val,v.property,t.property,scope,rows⟩
  · rintro ⟨v,t,iv,jt,scope,rows⟩
    subst i j
    rw [linksBit,variableSlot_at,tableSlot_at]
    exact (local_iff p v t a b).mpr ⟨scope,rows⟩

end NPFormal.IncidenceDecisions
