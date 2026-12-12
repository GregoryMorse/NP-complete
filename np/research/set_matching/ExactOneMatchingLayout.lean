import TripleBridge
import MatchingBinaryMinimum
import MatchingOccurrenceCycle
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOneMatching
open MatchingPorts (Axis coordinate)
open MatchingOccurrenceCycle (next previous)

abbrev Input := TripleBridge.Input
abbrev clauseCount (p : Input) := p.tape.length
abbrev occurrenceCount (p : Input) := 3 * clauseCount p

def clauseOf {p : Input} (i : Fin (occurrenceCount p)) : Fin (clauseCount p) :=
  ⟨i.val / 3,by have := i.isLt; change _ < 3 * clauseCount p at this; omega⟩

def positionInClause {p : Input} (i : Fin (occurrenceCount p)) : Fin 3 :=
  ⟨i.val % 3,by omega⟩

def occurrence {p : Input} (c : Fin (clauseCount p)) (k : Fin 3) : Fin (occurrenceCount p) :=
  ⟨3*c.val+k.val,by have := c.isLt; have := k.isLt; change 3*c.val+k.val < 3*clauseCount p; omega⟩

@[simp] theorem clause_occurrence {p : Input} (c : Fin (clauseCount p)) (k : Fin 3) :
    clauseOf (occurrence c k) = c := by
  apply Fin.ext
  change (3*c.val+k.val)/3 = c.val
  have := k.isLt
  omega

@[simp] theorem position_occurrence {p : Input} (c : Fin (clauseCount p)) (k : Fin 3) :
    positionInClause (occurrence c k) = k := by
  apply Fin.ext
  change (3*c.val+k.val)%3 = k.val
  have := k.isLt
  omega

@[simp] theorem occurrence_split {p : Input} (i : Fin (occurrenceCount p)) :
    occurrence (clauseOf i) (positionInClause i) = i := by
  apply Fin.ext
  change 3*(i.val/3) + i.val%3 = i.val
  omega

def literal (p : Input) (i : Fin (occurrenceCount p)) : Literal p.n :=
  let c := p.tape.get (clauseOf i)
  match (positionInClause i).val with
  | 0 => c.first
  | 1 => c.second
  | _ => c.third

def owner (p : Input) (i : Fin (occurrenceCount p)) := (literal p i).index

def sign (p : Input) (i : Fin (occurrenceCount p)) := (literal p i).positive

def unused (p : Input) : List (Fin p.n) :=
  (List.finRange p.n).filter (fun v => (MatchingOccurrenceCycle.occurrences (owner p) v).isEmpty)

@[simp] theorem unused_iff (p : Input) (v : Fin p.n) :
    v ∈ unused p ↔ (MatchingOccurrenceCycle.occurrences (owner p) v).length = 0 := by
  simp [unused,List.length_eq_zero_iff]

theorem unused_nodup (p : Input) : (unused p).Nodup := (List.nodup_finRange _).filter _

inductive Row (p : Input) where
  | pick (i : Fin (occurrenceCount p)) (value : Bool)
  | filler (i : Fin (occurrenceCount p))
  | privateRow (g : Fin (unused p).length) (r : Fin 4)
  deriving DecidableEq

inductive Vertex (p : Input) where
  | occ (i : Fin (occurrenceCount p))
  | clause (j : Fin (clauseCount p))
  | privateVertex (g : Fin (unused p).length) (j : Fin 2)
  deriving DecidableEq

def privateCoordinate (a : Axis) (r : Fin 4) : Fin 2 :=
  let t := MatchingBinaryMinimum.binaryPort.rows.get r
  match a with
  | .x => t.1
  | .y => t.2.1
  | .z => t.2.2

def vertex (p : Input) : Axis → Row p → Vertex p
  | .x,.pick i b => if b = sign p i then .clause (clauseOf i) else .occ i
  | .y,.pick i _ => .occ i
  | .z,.pick i b => .occ (if b then i else next (owner p) i)
  | .x,.filler i => .occ i
  | .y,.filler i | .z,.filler i => .clause (clauseOf i)
  | a,.privateRow g r => .privateVertex g (privateCoordinate a r)

abbrev partSize (p : Input) := occurrenceCount p + clauseCount p + 2*(unused p).length
abbrev rowCount (p : Input) := 3*occurrenceCount p + 4*(unused p).length

def label {p : Input} (a : Axis) (v : Vertex p) : Fin (partSize p) :=
  match a,v with
  | .x,.clause c => ⟨c.val,by have := c.isLt; simp only [partSize]; omega⟩
  | .x,.occ i => ⟨clauseCount p+i.val,by have := i.isLt; simp only [partSize]; omega⟩
  | .y,.clause c | .z,.clause c => ⟨occurrenceCount p+c.val,by have := c.isLt; simp only [partSize]; omega⟩
  | .y,.occ i | .z,.occ i => ⟨i.val,by have := i.isLt; simp only [partSize]; omega⟩
  | _,.privateVertex g j => ⟨occurrenceCount p+clauseCount p+2*g.val+j.val,by
      have := g.isLt; have := j.isLt; simp only [partSize]; omega⟩

theorem label_inj {p : Input} (a : Axis) (v w : Vertex p) (h : label a v = label a w) : v = w := by
  have eq := congrArg Fin.val h
  cases a <;> cases v <;> cases w <;> simp only [label] at eq
  all_goals
    first
    | apply congrArg Vertex.occ; apply Fin.ext; omega
    | apply congrArg Vertex.clause; apply Fin.ext; omega
    | rename_i g r h k; have := r.isLt; have := k.isLt
      simp only [Vertex.privateVertex.injEq]
      exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
    | rename_i i j; have := i.isLt; have := j.isLt; exact False.elim (by omega)
    | rename_i i g j; have := i.isLt; have := j.isLt; exact False.elim (by omega)
    | rename_i g j i; have := i.isLt; have := j.isLt; exact False.elim (by omega)

theorem label_onto {p : Input} (a : Axis) (i : Fin (partSize p)) : ∃ v, label a v = i := by
  have bound : i.val < occurrenceCount p + clauseCount p + 2*(unused p).length := i.isLt
  by_cases core : i.val < occurrenceCount p+clauseCount p
  · cases a with
    | x =>
      by_cases first : i.val < clauseCount p
      · exact ⟨.clause ⟨i.val,first⟩,rfl⟩
      · refine ⟨.occ ⟨i.val-clauseCount p,by omega⟩,Fin.ext ?_⟩
        change clauseCount p + (i.val-clauseCount p) = i.val; omega
    | y | z =>
      by_cases first : i.val < occurrenceCount p
      · exact ⟨.occ ⟨i.val,first⟩,rfl⟩
      · refine ⟨.clause ⟨i.val-occurrenceCount p,by omega⟩,Fin.ext ?_⟩
        change occurrenceCount p + (i.val-occurrenceCount p) = i.val; omega
  · let extra := i.val-(occurrenceCount p+clauseCount p)
    refine ⟨.privateVertex ⟨extra/2,by dsimp [extra]; omega⟩ ⟨extra%2,by omega⟩,Fin.ext ?_⟩
    cases a <;> change occurrenceCount p+clauseCount p+2*(extra/2)+extra%2 = i.val <;> dsimp [extra] <;> omega

abbrev index {p : Input} : Row p → Fin (rowCount p)
  | .pick i b => ⟨2*i.val+(if b then 0 else 1),by have := i.isLt; cases b <;> simp [rowCount] <;> omega⟩
  | .filler i => ⟨2*occurrenceCount p+i.val,by have := i.isLt; simp only [rowCount]; omega⟩
  | .privateRow g r => ⟨3*occurrenceCount p+4*g.val+r.val,by
      have := g.isLt; have := r.isLt; simp only [rowCount]; omega⟩

def rowAt (p : Input) (i : Fin (rowCount p)) : Row p :=
  if val : i.val < 2*occurrenceCount p then .pick ⟨i.val/2,by omega⟩ (i.val%2 == 0)
  else if fill : i.val < 3*occurrenceCount p then .filler ⟨i.val-2*occurrenceCount p,by omega⟩
  else .privateRow ⟨(i.val-3*occurrenceCount p)/4,by have := i.isLt; simp only [rowCount] at this; omega⟩
    ⟨(i.val-3*occurrenceCount p)%4,by omega⟩

@[simp] theorem index_rowAt (p : Input) (i : Fin (rowCount p)) : index (rowAt p i) = i := by
  apply Fin.ext
  unfold rowAt
  split
  · change 2*(i.val/2)+(if i.val%2 == 0 then 0 else 1) = i.val
    by_cases zero : i.val%2=0 <;> simp [zero] <;> omega
  · split
    · change 2*occurrenceCount p+(i.val-2*occurrenceCount p) = i.val; omega
    · change 3*occurrenceCount p+4*((i.val-3*occurrenceCount p)/4)+(i.val-3*occurrenceCount p)%4 = i.val
      omega

@[simp] theorem rowAt_index (p : Input) (r : Row p) : rowAt p (index r) = r := by
  cases r with
  | pick i b =>
    have bound := i.isLt
    have live : (index (Row.pick i b)).val < 2*occurrenceCount p := by
      cases b <;> simp [index,Bool.false_eq_true] <;> omega
    unfold rowAt
    rw [dite_eq_left live]
    have idx : ((index (Row.pick i b)).val/2) = i.val := by
      cases b <;> simp [index,Bool.false_eq_true] <;> omega
    have value : ((index (Row.pick i b)).val%2 == 0) = b := by
      cases b with
      | true =>
        have h : (index (Row.pick i true)).val%2 = 0 := by change (2*i.val+0)%2=0; omega
        rw [h]; rfl
      | false =>
        have h : (index (Row.pick i false)).val%2 = 1 := by change (2*i.val+1)%2=1; omega
        rw [h]; rfl
    rw [Row.pick.injEq]
    exact ⟨Fin.ext idx,value⟩
  | filler i =>
    have bound := i.isLt
    unfold rowAt
    have first : ¬ (index (Row.filler i)).val < 2*occurrenceCount p := by change ¬ 2*occurrenceCount p+i.val < _; omega
    have second : (index (Row.filler i)).val < 3*occurrenceCount p := by change 2*occurrenceCount p+i.val < _; omega
    rw [dite_eq_right first,dite_eq_left second]
    congr 1
    apply Fin.ext
    change 2*occurrenceCount p+i.val-2*occurrenceCount p = i.val
    omega
  | privateRow g r =>
    have bound := r.isLt
    unfold rowAt
    have first : ¬ (index (Row.privateRow g r)).val < 2*occurrenceCount p := by
      change ¬ 3*occurrenceCount p+4*g.val+r.val < _; omega
    have second : ¬ (index (Row.privateRow g r)).val < 3*occurrenceCount p := by
      change ¬ 3*occurrenceCount p+4*g.val+r.val < _; omega
    rw [dite_eq_right first,dite_eq_right second]
    rw [Row.privateRow.injEq]
    constructor <;> apply Fin.ext <;> simp only [index] <;> omega

def emit (p : Input) (r : Row p) : MatchingPorts.Triple (partSize p) (partSize p) (partSize p) :=
  (label .x (vertex p .x r),label .y (vertex p .y r),label .z (vertex p .z r))

theorem emit_injective (p : Input) (r s : Row p) (same : emit p r = emit p s) : r = s := by
  have hx := label_inj .x _ _ (congrArg Prod.fst same)
  have hy := label_inj .y _ _ (congrArg (fun t => t.2.1) same)
  have hz := label_inj .z _ _ (congrArg (fun t => t.2.2) same)
  cases r <;> cases s <;> simp only [vertex,Vertex.occ.injEq,Vertex.clause.injEq,
    Vertex.privateVertex.injEq,Vertex.noConfusion] at hx hy hz
  · rename_i i b j c
    subst j
    cases b <;> cases c <;> cases sx : sign p i <;> simp [sx] at hx ⊢
  · contradiction
  · contradiction
  · contradiction
  · exact congrArg Row.filler hx
  · contradiction
  · contradiction
  · contradiction
  · rename_i g r h s
    obtain ⟨rfl,_⟩ := hy
    have row : MatchingBinaryMinimum.binaryPort.rows.get r = MatchingBinaryMinimum.binaryPort.rows.get s :=
      Prod.ext hx.2 (Prod.ext (by assumption) hz.2)
    exact congrArg (Row.privateRow g) (Fin.ext (MatchingBinaryMinimum.binaryPort.distinct.getElem_inj.mp row))

abbrev rows (p : Input) : List (MatchingPorts.Triple (partSize p) (partSize p) (partSize p)) :=
  (List.finRange (rowCount p)).map (fun i => emit p (rowAt p i))

abbrev output (p : Input) : MatchingPorts.Perfect where
  q := partSize p
  rows := rows p
  distinct := by
    apply (List.nodup_finRange _).map
    intro i j different eq
    have a := congrArg index (emit_injective p _ _ eq)
    exact different (by simpa only [index_rowAt] using a)

theorem dimensions (p : Input) :
    (output p).q = 4*clauseCount p+2*(unused p).length ∧
      (output p).rows.length = 9*clauseCount p+4*(unused p).length := by
  change partSize p = _ ∧ (rows p).length = _
  simp only [rows,List.length_map,List.length_finRange,partSize,rowCount,occurrenceCount]
  constructor <;> omega

end NPFormal.ExactOneMatching
