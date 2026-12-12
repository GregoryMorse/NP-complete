import PortArcEmission
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortTape
open PortGraph GuardedClauses PermutationMatrix

abbrev Occurrence (f : CNF) := Position f.clauses.length (fun c => (f.clauses.get c).length)
abbrev RowOrder (f : CNF) := WitnessEquiv (Fin f.n) (Fin f.n)

def literal (f : CNF) (x : Occurrence f) : Literal f.n := (f.clauses.get x.1).get x.2

def occurrences (f : CNF) : List (Occurrence f) :=
  (List.finRange f.clauses.length).flatMap (slotsForRow fun c => (f.clauses.get c).length)

theorem listed (f : CNF) (x : Occurrence f) : x ∈ occurrences f :=
  List.mem_flatMap.mpr ⟨x.1,List.mem_finRange _,List.mem_map.mpr ⟨x.2,List.mem_finRange _,by cases x; rfl⟩⟩

private theorem occurrence_nodup (f : CNF) : (occurrences f).Nodup := by
  exact slots_nodup _ _ (List.nodup_finRange _)

def slots (f : CNF) (k : Fin f.n) : List (Occurrence f) :=
  (occurrences f).filter (fun x => (literal f x).index==k)

theorem mem_slots (f : CNF) (k : Fin f.n) (x : Occurrence f) : x ∈ slots f k ↔ (literal f x).index=k := by
  simp [slots,listed]

def widths (f : CNF) (order : RowOrder f) : List Nat :=
  List.ofFn (fun j => (slots f (order.encode j)).length)

theorem widths_length (f : CNF) (order : RowOrder f) : (widths f order).length=f.n := List.length_ofFn

def coordinate (f : CNF) (order : RowOrder f) (j : Fin (widths f order).length) : Fin f.n :=
  order.encode (Fin.cast (widths_length f order) j)

theorem coordinate_injective (f : CNF) (order : RowOrder f) {i j : Fin (widths f order).length}
    (same : coordinate f order i=coordinate f order j) : i=j := by
  have h := congrArg order.decode same
  simp only [coordinate,order.decode_encode] at h
  exact Fin.ext (congrArg (fun x : Fin f.n => x.val) h)

theorem width_at (f : CNF) (order : RowOrder f) (j : Fin (widths f order).length) :
    PortNumbering.Width (widths f order) j = (slots f (coordinate f order j)).length := by
  exact List.getElem_ofFn j.isLt

abbrev Slot (f : CNF) (order : RowOrder f) := Position (widths f order).length (PortNumbering.Width (widths f order))

def readSlot (f : CNF) (order : RowOrder f) (p : Slot f order) : Occurrence f :=
  (slots f (coordinate f order p.1)).get (Fin.cast (width_at f order p.1) p.2)

theorem readSlot_coordinate (f : CNF) (order : RowOrder f) (p : Slot f order) :
    (literal f (readSlot f order p)).index=coordinate f order p.1 :=
  (mem_slots ..).mp (List.get_mem ..)

theorem readSlot_injective (f : CNF) (order : RowOrder f) {p q : Slot f order}
    (same : readSlot f order p=readSlot f order q) : p=q := by
  have labels := congrArg (fun x => (literal f x).index) same
  simp only [readSlot_coordinate] at labels
  have rowEq := coordinate_injective f order labels
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  change i=j at rowEq
  subst j
  have list : (slots f (coordinate f order i)).Nodup :=
    (occurrence_nodup f).filter (fun x => (literal f x).index==coordinate f order i)
  have index := list.getElem_inj.mp same
  exact congrArg (Sigma.mk i) (Fin.ext index)

theorem readSlot_surjective (f : CNF) (order : RowOrder f) (x : Occurrence f) :
    ∃ p,readSlot f order p=x := by
  let k := (literal f x).index
  let j := Fin.cast (widths_length f order).symm (order.decode k)
  have atRow : coordinate f order j=k := by
    change order.encode (Fin.cast (widths_length f order) (Fin.cast _ (order.decode k)))=k
    exact order.encode_decode k
  have member : x ∈ slots f (coordinate f order j) := (mem_slots ..).mpr atRow.symm
  obtain ⟨i,fit,value⟩ := List.mem_iff_getElem.mp member
  let p : Fin (PortNumbering.Width (widths f order) j) := Fin.cast (width_at f order j).symm ⟨i,fit⟩
  exact ⟨⟨j,p⟩,value⟩

def tape (f : CNF) (order : RowOrder f) : Tape (PortNumbering.Width (widths f order)) f.clauses.length where
  positive j i := (literal f (readSlot f order ⟨j,i⟩)).positive
  owner j i := (readSlot f order ⟨j,i⟩).1

def rowBits (f : CNF) (order : RowOrder f) (bits : Fin f.n → Bool) : Fin (widths f order).length → Bool :=
  fun j => bits (coordinate f order j)

def sourceBits (f : CNF) (order : RowOrder f) (bits : Fin (widths f order).length → Bool) : Fin f.n → Bool :=
  fun x => bits (Fin.cast (widths_length f order).symm (order.decode x))

def bitOrder (f : CNF) (order : RowOrder f) : WitnessEquiv (Fin f.n → Bool) (Fin (widths f order).length → Bool) where
  encode := rowBits f order
  decode := sourceBits f order
  decode_encode bits := by
    funext j
    change bits (order.encode (order.decode j))=bits j
    rw [order.encode_decode]
  encode_decode bits := by
    funext j
    change bits (Fin.cast (widths_length f order).symm (order.decode (order.encode (Fin.cast (widths_length f order) j))))=bits j
    rw [order.decode_encode]
    rfl

def literal_at (f : CNF) (c : Fin f.clauses.length) (i : Fin ((f.clauses.get c).length)) : Literal f.n :=
  (f.clauses.get c).get i

private theorem literal_beq {n : Nat} (x : Literal n) (bits : Fin n → Bool) :
    (bits x.index == x.positive)=x.eval bits := by
  cases p : x.positive <;> cases b : bits x.index <;> simp [Literal.eval,p,b]

theorem lit_eval (f : CNF) (order : RowOrder f) (bits : Fin f.n → Bool) (mandatory : Bool)
    (c : Fin f.clauses.length) (i : Fin (owned (tape f order) c).length) :
    (clauseLayout (tape f order) mandatory).lit (rowBits f order bits) c i=
      (literal f (readSlot f order ((owned (tape f order) c).get i))).eval bits := by
  let p := (owned (tape f order) c).get i
  have label := readSlot_coordinate f order p
  change (bits (coordinate f order p.1) == (literal f (readSlot f order p)).positive)=_
  rw [← label]
  exact literal_beq _ _

def clauseOccurrences (f : CNF) (order : RowOrder f) (c : Fin f.clauses.length) :
    Fin (owned (tape f order) c).length → Fin ((f.clauses.get c).length) := fun i =>
  let p := (owned (tape f order) c).get i
  let x := readSlot f order p
  have same : x.1=c := (mem_owned (tape f order) c p).mp (List.get_mem ..)
  Fin.cast (congrArg (fun a => (f.clauses.get a).length) same) x.2

private theorem finCast_heq {n k : Nat} (a : Fin n) (h : n=k) : HEq a (Fin.cast h a) := by
  cases h
  rfl

theorem occurrences_at (f : CNF) (order : RowOrder f) (c : Fin f.clauses.length)
    (i : Fin (owned (tape f order) c).length) :
    readSlot f order ((owned (tape f order) c).get i)=⟨c,clauseOccurrences f order c i⟩ := by
  let p := (owned (tape f order) c).get i
  let x := readSlot f order p
  have same : x.1=c := (mem_owned (tape f order) c p).mp (List.get_mem ..)
  exact Sigma.ext same (finCast_heq x.2 (congrArg (fun a => (f.clauses.get a).length) same))

theorem clauseOccurrences_injective (f : CNF) (order : RowOrder f) (c : Fin f.clauses.length)
    {i j : Fin (owned (tape f order) c).length} (h : clauseOccurrences f order c i=clauseOccurrences f order c j) :
    i=j := by
  have same := (occurrences_at f order c i).trans ((congrArg (Sigma.mk c) h).trans (occurrences_at f order c j).symm)
  exact Fin.ext ((owned_nodup (tape f order) c).getElem_inj.mp (readSlot_injective f order same))

theorem clauseOccurrences_surjective (f : CNF) (order : RowOrder f) (c : Fin f.clauses.length)
    (i : Fin ((f.clauses.get c).length)) : ∃ j,clauseOccurrences f order c j=i := by
  obtain ⟨p,seen⟩ := readSlot_surjective f order (⟨c,i⟩ : Occurrence f)
  have atClause : (tape f order).owner p.1 p.2=c := congrArg Sigma.fst seen
  obtain ⟨j,hq,atSlot⟩ := List.mem_iff_getElem.mp ((mem_owned ..).mpr atClause)
  let q : Fin (owned (tape f order) c).length := ⟨j,hq⟩
  have position := (occurrences_at f order c q).symm.trans ((congrArg (readSlot f order) atSlot).trans seen)
  exact ⟨q,eq_of_heq (Sigma.mk.inj position).2⟩

theorem lit_at (f : CNF) (order : RowOrder f) (bits : Fin f.n → Bool) (mandatory : Bool)
    (c : Fin f.clauses.length) (i : Fin (owned (tape f order) c).length) :
    (clauseLayout (tape f order) mandatory).lit (rowBits f order bits) c i=
      (literal_at f c (clauseOccurrences f order c i)).eval bits := by
  rw [lit_eval,occurrences_at]
  rfl

theorem clause_exact (f : CNF) (order : RowOrder f) (bits : Fin f.n → Bool)
    (c : Fin f.clauses.length) :
    ExactlyOne ((clauseLayout (tape f order) true).lit (rowBits f order bits) c) ↔
      ExactlyOne (fun i => (literal_at f c i).eval bits) := by
  constructor
  · intro h
    obtain ⟨j,good⟩ := h.1
    refine ⟨⟨clauseOccurrences f order c j,by rwa [lit_at f order bits true c j] at good⟩,?_⟩
    intro a b ha hb
    obtain ⟨i,first⟩ := clauseOccurrences_surjective f order c a
    obtain ⟨j,second⟩ := clauseOccurrences_surjective f order c b
    have eq := h.2 i j (by rwa [lit_at f order bits true c i,first]) (by rwa [lit_at f order bits true c j,second])
    exact first.symm.trans ((congrArg _ eq).trans second)
  · intro h
    obtain ⟨i,good⟩ := h.1
    obtain ⟨j,atClause⟩ := clauseOccurrences_surjective f order c i
    refine ⟨⟨j,by rwa [lit_at f order bits true c j,atClause]⟩,?_⟩
    intro a b ha hb
    rw [lit_at f order bits true c a] at ha
    rw [lit_at f order bits true c b] at hb
    exact clauseOccurrences_injective f order c (h.2 _ _ ha hb)

theorem clauses_decision (f : CNF) (order : RowOrder f) (bits : Fin f.n → Bool) :
    (∀ c,∃ i,(clauseLayout (tape f order) false).lit (rowBits f order bits) c i=true) ↔ f.Satisfied bits := by
  rw [PalomarBridge.satisfied_iff_all,List.all_eq_true]
  constructor
  · intro h clause seen
    obtain ⟨c,inRange,atClause⟩ := List.mem_iff_getElem.mp seen
    obtain ⟨i,good⟩ := h ⟨c,inRange⟩
    rw [lit_at f order bits false ⟨c,inRange⟩ i] at good
    have part : literal_at f ⟨c,inRange⟩ (clauseOccurrences f order ⟨c,inRange⟩ i) ∈ clause := by
      rw [← atClause]
      exact List.get_mem ..
    exact List.any_eq_true.mpr ⟨_,part,good⟩
  · intro h c
    obtain ⟨l,member,good⟩ := List.any_eq_true.mp (h (f.clauses.get c) (List.get_mem ..))
    obtain ⟨i,fit,seen⟩ := List.mem_iff_getElem.mp member
    obtain ⟨j,found⟩ := clauseOccurrences_surjective f order c ⟨i,fit⟩
    refine ⟨j,?_⟩
    rw [lit_at f order bits false c j,found,literal_at,show (f.clauses.get c).get ⟨i,fit⟩=l from seen]
    exact good

end NPFormal.PortTape
