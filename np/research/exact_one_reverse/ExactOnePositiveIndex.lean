import ExactOnePositiveWires
import ExactOneTape
import TripleBridge
import NPFormal.TemplateBridge

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOnePositiveIndex
open GadgetSubstitution TripleBridge ExactOnePositiveWires

private def rawLiteral {n : Nat} (l : Literal n) : Signed (Fin n) := ⟨l.index,l.positive⟩

def inputRows (p : Input) : Formula (Fin p.n) := p.tape.map (fun t => t.literals.map rawLiteral)

def negativeLabels (p : Input) : List (Fin p.n) :=
  (List.finRange p.n).filter (fun i =>
    (inputRows p).any (fun row => row.any (fun l => !l.positive && (l.var == i))))

def slots (p : Input) : Slots p.n (negativeLabels p).length where
  find i := if h : (negativeLabels p).idxOf i < (negativeLabels p).length
    then some ⟨(negativeLabels p).idxOf i,h⟩ else none
  owner j := (negativeLabels p)[j.val]
  agreement i j h := by
    split at h
    · have eq := Option.some.inj h
      rw [← eq]
      exact List.getElem_idxOf _
    · contradiction

theorem covered (p : Input) : Covered (slots p) (inputRows p) := by
  intro row present l member sign
  have hit : l.var ∈ negativeLabels p := List.mem_filter.mpr
    ⟨List.mem_finRange _,List.any_eq_true.mpr ⟨row,present,List.any_eq_true.mpr
      ⟨l,member,by simp [sign]⟩⟩⟩
  have h := List.idxOf_lt_length_of_mem hit
  exact ⟨⟨(negativeLabels p).idxOf l.var,h⟩,by simp [slots,h]⟩

def index {n r : Nat} : Wire n r → Fin (n+r+2)
  | .input i => ⟨i.val,by have h := i.isLt; omega⟩
  | .complement j => ⟨n+j.val,by have h := j.isLt; omega⟩
  | .off => ⟨n+r,by omega⟩
  | .on => ⟨n+r+1,by omega⟩

def wire {n r : Nat} (i : Fin (n+r+2)) : Wire n r :=
  if h : i.val < n then .input ⟨i.val,h⟩
  else if h' : i.val < n+r then .complement ⟨i.val-n,by omega⟩
  else if i.val = n+r then .off else .on

theorem wire_index {n r : Nat} (v : Wire n r) : wire (index v) = v := by
  cases v with
  | input i => simp [wire,index,i.isLt]
  | complement j =>
    have a : ¬ n+j.val < n := by omega
    have b : n+j.val < n+r := Nat.add_lt_add_left j.isLt n
    simp [wire,index,a,b]
  | off =>
    have a : ¬ n+r<n := by omega
    simp [wire,index,a]
  | on =>
    have a : ¬ n+r+1<n := by omega
    have b : ¬ n+r+1<n+r := by omega
    simp [wire,index,a,b]

theorem index_wire {n r : Nat} (i : Fin (n+r+2)) : index (wire i) = i := by
  unfold wire
  split
  · exact Fin.ext rfl
  · split
    · apply Fin.ext
      change n+(i.val-n)=i.val
      omega
    · split
      · apply Fin.ext
        change n+r=i.val
        omega
      · apply Fin.ext
        have h := i.isLt
        change n+r+1=i.val
        omega

private def triple {n r : Nat} (row : List (Signed (Wire n r))) (h : row.length = 3) : Triple (n+r+2) :=
  let lit := fun (i : Nat) (inside : i < row.length) =>
    let l := row[i]'inside
    (⟨index l.var,l.positive⟩ : Literal (n+r+2))
  ⟨lit 0 (by omega),lit 1 (by omega),lit 2 (by omega)⟩

private theorem triple_semantics {n r : Nat} (row : List (Signed (Wire n r))) (h : row.length = 3)
    (w : Fin (n+r+2) → Bool) :
    TripleBridge.holds true w (triple row h) =
      rowTruth .exactOne (row.map (fun l => l.eval (w ∘ index))) := by
  obtain ⟨a,b,c,rfl⟩ := TemplateBridge.triple_of_length row h
  simp [triple,TripleBridge.holds,ExactOneTape.terminal_truth,ExactOneTerminals.triple,
    Literal.eval,Signed.eval,Function.comp_def]
  rfl

private theorem input_semantics (p : Input) (w : Fin p.n → Bool) :
    evaluate .exactOne (inputRows p) w = TripleBridge.accepts .exactOne p w := by
  have localEq (t : Triple p.n) :
      rowTruth .exactOne ((t.literals.map rawLiteral).map (fun l => l.eval w)) =
        TripleBridge.holds true w t := by
    rw [TripleBridge.holds,ExactOneTape.terminal_truth]
    simp [ExactOneTerminals.triple,Triple.literals,rawLiteral,Literal.eval,Signed.eval]
  have noPin : satisfied p.n w (pin p.n false) = true := by simp [pin,satisfied]
  simp only [evaluate,inputRows,List.all_map,Function.comp_def,TripleBridge.accepts,Kind.exact,
    Kind.normalized,noPin,Bool.and_true]
  exact congrArg p.tape.all (funext localEq)

private abbrev packed {n r : Nat} (rows : Formula (Wire n r)) (arity : ∀ row ∈ rows, row.length = 3) : Input :=
  ⟨n+r+2,rows.pmap triple arity⟩

private theorem packed_semantics {n r : Nat} (rows : Formula (Wire n r)) (arity : ∀ row ∈ rows, row.length = 3)
    (w : Fin (n+r+2) → Bool) :
    TripleBridge.accepts .positiveExactOne (packed rows arity) w = evaluate .exactOne rows (w ∘ index) := by
  have all : (packed rows arity).tape.all (TripleBridge.holds true w) = evaluate .exactOne rows (w ∘ index) := by
    induction rows with
    | nil => rfl
    | cons h t ih =>
      have tail := ih (fun row mem => arity row (List.mem_cons_of_mem _ mem))
      change (TripleBridge.holds true w (triple h (arity _ (by simp))) &&
        (packed t (fun row mem => arity row (List.mem_cons_of_mem _ mem))).tape.all (TripleBridge.holds true w)) = _
      rw [triple_semantics,tail]
      rfl
  simp [TripleBridge.accepts,Kind.exact,Kind.normalized,pin,TripleBridge.satisfied,all]

private theorem arity (p : Input) : ∀ row ∈ tape (slots p) (inputRows p), row.length = 3 := by
  apply tape_width
  intro row mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  simp [Triple.literals]

abbrev populated (p : Input) : Input := packed (tape (slots p) (inputRows p)) (arity p)

private theorem populated_positive (p : Input) : Kind.wellFormed .positiveExactOne (populated p) = true := by
  unfold Kind.wellFormed
  simp only [Kind.positive,Bool.not_true,Bool.false_or,Kind.exact,Bool.true_or,Bool.and_true]
  apply List.all_eq_true.mpr
  intro t mem
  unfold populated at mem
  obtain ⟨row,existsMem,eq⟩ := List.mem_pmap.mp mem
  subst t
  obtain ⟨a,b,c,shape⟩ := TemplateBridge.triple_of_length row (arity p row existsMem)
  have pa := tape_positive (slots p) (inputRows p) row existsMem a (by simp [shape])
  have pb := tape_positive (slots p) (inputRows p) row existsMem b (by simp [shape])
  have pc := tape_positive (slots p) (inputRows p) row existsMem c (by simp [shape])
  subst row
  apply List.all_eq_true.mpr
  intro l present
  simp only [triple,Triple.literals,List.mem_cons,List.mem_nil_iff,or_false] at present
  rcases present with rfl | rfl | rfl
  · exact pa
  · exact pb
  · exact pc

private theorem empty_positive (p : Input) (h : (negativeLabels p).length = 0) :
    Kind.wellFormed .positiveExactOne p = true := by
  simp only [Kind.wellFormed,Kind.positive,Bool.not_true,Bool.false_or,Kind.exact,Bool.true_or,Bool.and_true]
  apply List.all_eq_true.mpr
  intro t mem
  apply List.all_eq_true.mpr
  intro l present
  cases sign : l.positive with
  | true => rfl
  | false =>
    have ht : t.literals.map rawLiteral ∈ inputRows p := List.mem_map.mpr ⟨t,mem,rfl⟩
    have hl : rawLiteral l ∈ t.literals.map rawLiteral := List.mem_map.mpr ⟨l,present,rfl⟩
    obtain ⟨i,_⟩ := covered p _ ht _ hl sign
    exact False.elim (Nat.not_lt_zero i.val (h ▸ i.isLt))

def target (p : Input) : (sourceProblem .positiveExactOne).Instance :=
  if h : (negativeLabels p).length = 0 then ⟨p,empty_positive p h⟩
  else ⟨populated p,populated_positive p⟩

def populated_witness (p : Input) :
    WitnessEquiv {w : Fin p.n → Bool // TripleBridge.accepts .exactOne p w = true}
      {w : Fin (populated p).n → Bool // TripleBridge.accepts .positiveExactOne (populated p) w = true} := by
  let inner := witnessed (slots p) (inputRows p) (covered p)
  let project : WitnessEquiv {w : Fin p.n → Bool // TripleBridge.accepts .exactOne p w = true}
      {w : Fin p.n → Bool // evaluate .exactOne (inputRows p) w = true} :=
    { encode := fun s => ⟨s.val,(input_semantics p s.val).trans s.property⟩,
      decode := fun s => ⟨s.val,(input_semantics p s.val).symm.trans s.property⟩,
      decode_encode := fun _ => rfl,
      encode_decode := fun _ => rfl }
  have emit (a : Wire p.n (negativeLabels p).length → Bool) :
      TripleBridge.accepts .positiveExactOne (populated p) (a ∘ wire) =
        evaluate .exactOne (tape (slots p) (inputRows p)) a := by
    unfold populated
    rw [packed_semantics]
    simp [Function.comp_def,wire_index]
  refine {
    encode := fun s => let t := inner.encode (project.encode s)
                       ⟨t.val ∘ wire,(emit t.val).trans t.property⟩
    decode := fun t => project.decode (inner.decode ⟨t.val ∘ index,(packed_semantics _ _ _).symm.trans t.property⟩)
    decode_encode := fun s => ?_
    encode_decode := fun t => ?_ }
  · have eq : ((inner.encode (project.encode s)).val ∘ wire) ∘ index = (inner.encode (project.encode s)).val := by
      funext a
      simp [Function.comp_def,wire_index]
    have subEq :
        (⟨((inner.encode (project.encode s)).val ∘ wire) ∘ index,
            (packed_semantics _ _ _).symm.trans ((emit _).trans (inner.encode (project.encode s)).property)⟩ :
            {w // evaluate .exactOne (tape (slots p) (inputRows p)) w = true}) = inner.encode (project.encode s) :=
      Subtype.ext eq
    dsimp only
    rw [subEq,inner.decode_encode,project.decode_encode]
  · let theWord : {w // evaluate .exactOne (tape (slots p) (inputRows p)) w = true} :=
      ⟨t.val ∘ index,(packed_semantics _ _ _).symm.trans t.property⟩
    change (⟨(inner.encode (project.encode (project.decode (inner.decode theWord)))).val ∘ wire,_⟩ :
      {w : Fin (populated p).n → Bool // TripleBridge.accepts .positiveExactOne (populated p) w = true}) = t
    rw [project.encode_decode,inner.encode_decode]
    apply Subtype.ext
    funext j
    change t.val (index (wire j)) = t.val j
    rw [index_wire]

def exact : ParsimoniousReduction (sourceProblem .exactOne) (sourceProblem .positiveExactOne) where
  map s := target s.val
  witnesses s := by
    change WitnessEquiv {w : Fin s.val.n → Bool // TripleBridge.accepts .exactOne s.val w = true}
      {w : Fin (target s.val).val.n → Bool // TripleBridge.accepts .positiveExactOne (target s.val).val w = true}
    by_cases h : (negativeLabels s.val).length = 0
    · rw [show (target s.val).val = s.val by simp [target,h]]
      exact WitnessEquiv.refl _
    · rw [show (target s.val).val = populated s.val by simp [target,h]]
      exact populated_witness s.val

theorem target_size (p : Input) :
    ((target p).val.n,(target p).val.tape.length) =
      if (negativeLabels p).length = 0 then (p.n,p.tape.length)
      else (p.n + (negativeLabels p).length + 2,p.tape.length + (negativeLabels p).length + 1) := by
  by_cases h : (negativeLabels p).length = 0
  · rw [show (target p).val = p by simp [target,h]]
    simp [h]
  · rw [show (target p).val = populated p by simp [target,h]]
    have rows : (populated p).tape.length = p.tape.length + (negativeLabels p).length + 1 := by
      change (List.pmap triple (tape (slots p) (inputRows p)) (arity p)).length = _
      rw [List.length_pmap,emitted_size]
      simp [inputRows]
    rw [rows]
    simp [h]

end NPFormal.ExactOnePositiveIndex
