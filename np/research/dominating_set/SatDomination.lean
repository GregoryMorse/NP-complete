import DominatingCover
import NPFormal.FiniteCNFSlices
import NPFormal.ModelSuccessor
import NPFormal.Numeric.NumericRoutes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatDomination
open FiniteRegions DominatingCover

abbrev Variable (p : CNF) := Fin p.n × Fin 4
abbrev Vertex (p : CNF) := Variable p ⊕ Fin p.clauses.length
abbrev order (p : CNF) := p.n * 4 + p.clauses.length
abbrev mixed (p : CNF) := WitnessEquiv.finProduct p.n 4 (by decide)

def codec (p : CNF) : WitnessEquiv (Vertex p) (Fin (order p)) where
  encode := Sum.elim (fun v => ((mixed p).encode v).castAdd _) (Fin.natAdd _)
  decode := Fin.addCases (fun v => .inl ((mixed p).decode v)) Sum.inr
  decode_encode v := by
    cases v <;> simp only [Sum.elim_inl,Sum.elim_inr,Fin.addCases_left,Fin.addCases_right,
      WitnessEquiv.decode_encode]
  encode_decode v := by
    refine Fin.addCases (motive := fun v =>
      Sum.elim (fun z => ((mixed p).encode z).castAdd _) (Fin.natAdd _)
        (Fin.addCases (fun z => Sum.inl ((mixed p).decode z)) Sum.inr v)=v)
      (fun z => ?_) (fun z => ?_) v
    · simp only [Fin.addCases_left,Sum.elim_inl,WitnessEquiv.encode_decode]
    · simp only [Fin.addCases_right,Sum.elim_inr]

def slot (b : Bool) : Fin 4 := if b then 1 else 0

def block (u v : Fin 4) : Bool := (u != v) && (decide (u.val < 2) || decide (v.val < 2))
def attach (p : CNF) (u : Variable p) (j : Fin p.clauses.length) : Bool :=
  (p.clauses.get j).any fun l => (l.index == u.1) && (slot l.positive == u.2)

def adjacent (p : CNF) : Vertex p → Vertex p → Bool
  | .inl u, .inl v => (u.1 == v.1) && block u.2 v.2
  | .inl u, .inr j => attach p u j
  | .inr j, .inl u => attach p u j
  | .inr _, .inr _ => false

theorem beq_swap {n : Nat} (u v : Fin n) : (u == v)=(v == u) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq]
  exact ⟨Eq.symm,Eq.symm⟩

theorem adjacent_sym (p : CNF) (u v : Vertex p) : adjacent p u v = adjacent p v u := by
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      simp only [adjacent,block,bne]
      rw [beq_swap a.1 b.1,beq_swap a.2 b.2,Bool.or_comm]
    | inr _ => rfl
  | inr _ => cases v <;> rfl

abbrev output (p : CNF) : SubsetDuality.Instance :=
  ⟨⟨order p,fun u v => adjacent p ((codec p).decode u) ((codec p).decode v),
    fun u v => adjacent_sym p ((codec p).decode u) ((codec p).decode v)⟩,p.n⟩

def typedClosed (p : CNF) (u v : Vertex p) : Bool := decide (u=v) || adjacent p u v

theorem closed_layout (p : CNF) (u v : Vertex p) :
    closed (output p).graph.adjacent ((codec p).encode u) ((codec p).encode v) = typedClosed p u v := by
  change (((codec p).encode u == (codec p).encode v) ||
      adjacent p ((codec p).decode ((codec p).encode u)) ((codec p).decode ((codec p).encode v))) = _
  rw [(codec p).decode_encode,(codec p).decode_encode]
  unfold typedClosed
  have equivalent : ((codec p).encode u == (codec p).encode v)=decide (u=v) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq]
    exact ⟨fun h => ((codec p).decode_encode u).symm.trans
      ((congrArg (codec p).decode h).trans ((codec p).decode_encode v)),congrArg (codec p).encode⟩
  rw [equivalent]

def lift (p : CNF) (a : Fin p.n → Bool) : Fin (order p) → Bool :=
  fun v => match (codec p).decode v with
    | .inl (i,d) => d == slot (a i)
    | .inr _ => false

def decode (p : CNF) (w : Fin (order p) → Bool) : Fin p.n → Bool :=
  fun i => w ((codec p).encode (.inl (i,1)))

def localWord (p : CNF) (w : Fin (order p) → Bool) (i : Fin p.n) (d : Fin 4) : Bool :=
  w ((codec p).encode (.inl (i,d)))

def localCount (p : CNF) (w : Fin (order p) → Bool) (i : Fin p.n) : Nat :=
  card (List.finRange 4) (localWord p w i)

def clauseCount (p : CNF) (w : Fin (order p) → Bool) : Nat :=
  card (List.finRange p.clauses.length) (fun j => w ((codec p).encode (.inr j)))

theorem card_split (p : CNF) (w : Fin (order p) → Bool) :
    VertexSubsets.card w = mass (List.finRange p.n) (localCount p w) + clauseCount p w := by
  let e := (((finEnumeration p.n).product (finEnumeration 4)).sum
    (finEnumeration p.clauses.length)).map (codec p)
  have perm : (List.finRange (order p)).Perm e.values :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange _) e.nodup).mpr
      (fun _ => ⟨fun _ => e.complete _,fun _ => List.mem_finRange _⟩)
  have same := (perm.filter w).length_eq
  change VertexSubsets.card w = ((List.finRange p.n).map (fun i =>
    ((List.finRange 4).filter (fun d => w ((codec p).encode (.inl (i,d))))).length)).sum +
      ((List.finRange p.clauses.length).filter (fun j => w ((codec p).encode (.inr j)))).length
  simpa only [e,VertexSubsets.card,card,
    Enumeration.map,Enumeration.sum,Enumeration.product,finEnumeration,
    List.map_append,List.map_flatMap,List.map_map,List.filter_append,List.filter_flatMap,
    List.filter_map,List.length_append,List.length_map,List.length_flatMap,Function.comp_def] using same

def bits (a b c d : Bool) (j : Fin 4) : Bool :=
  if j=0 then a else if j=1 then b else if j=2 then c else d

theorem bits_self (w : Fin 4 → Bool) : bits (w 0) (w 1) (w 2) (w 3) = w := by
  funext j
  have all : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide +revert
  rcases all with rfl | rfl | rfl | rfl <;> rfl

def inside (w : Fin 4 → Bool) (d : Fin 4) : Prop :=
  ∃ v, w v = true ∧ closed block d v = true

theorem bounded_block : ∀ a b c d : Bool,
    inside (bits a b c d) 2 → inside (bits a b c d) 3 →
      1 ≤ card (List.finRange 4) (bits a b c d) ∧
      (card (List.finRange 4) (bits a b c d)=1 →
        ∀ j, bits a b c d j = (j == slot b)) := by
  unfold inside
  decide

theorem full_block (w : Fin 4 → Bool) (first : inside w 2) (second : inside w 3) :
    1 ≤ card (List.finRange 4) w ∧
      (card (List.finRange 4) w=1 → ∀ j, w j = (j == slot (w 1))) := by
  have props := bounded_block (w 0) (w 1) (w 2) (w 3)
  rw [bits_self] at props
  exact props first second

theorem state_covers : ∀ (b : Bool) (d : Fin 4), closed block d (slot b)=true := by
  decide

theorem own_block (p : CNF) (i : Fin p.n) (a b : Fin 4) :
    typedClosed p (.inl (i,a)) (.inl (i,b)) = closed block a b := by
  simp [typedClosed,adjacent,closed]
  by_cases same : a=b <;> simp [same]

theorem slot_small : ∀ b : Bool, (slot b).val < 2 := by decide

theorem free_inside (p : CNF) (w : Fin (order p) → Bool)
    (dom : dominates (output p).graph.adjacent w) (i : Fin p.n) (a : Fin 4) (privateSlot : 2 ≤ a.val) :
    inside (localWord p w i) a := by
  obtain ⟨v,picked,close⟩ := dom ((codec p).encode (.inl (i,a)))
  let z := (codec p).decode v
  have index : (codec p).encode z = v := (codec p).encode_decode v
  rw [← index,closed_layout] at close
  cases h : z with
  | inr j =>
    rw [h] at close
    have impossible : attach p (i,a) j = false := by
      apply List.any_eq_false.mpr
      intro l _
      have ne : slot l.positive ≠ a := fun eq => by
        exact (Nat.not_lt_of_ge privateSlot) (eq ▸ slot_small l.positive)
      simp [ne]
    simp [typedClosed,adjacent,impossible] at close
  | inl point =>
    obtain ⟨j,b⟩ := point
    rw [h] at close
    have same : i=j := by
      by_cases same : i=j
      · exact same
      · simp [typedClosed,adjacent,same] at close
    subst j
    have moved := (congrArg (codec p).encode h).symm.trans index
    exact ⟨b,by rw [localWord,moved]; exact picked,
      by simpa only [own_block] using close⟩

theorem rigid (p : CNF) (w : Fin (order p) → Bool) (isValid : valid (output p) w) :
    (∀ i d, localWord p w i d = (d == slot (decode p w i))) ∧
      (∀ j, w ((codec p).encode (.inr j))=false) := by
  have blockFacts i := full_block (localWord p w i)
    (free_inside p w isValid.2 i 2 (by decide)) (free_inside p w isValid.2 i 3 (by decide))
  have card := isValid.1
  change (VertexSubsets.card w : Int) ≤ p.n at card
  rw [card_split] at card
  have massOne : mass (List.finRange p.n) (fun _ => 1)=p.n := by simp [mass_const]
  have bounds := mass_le (List.finRange p.n) (fun _ => 1) (localCount p w)
    (fun i _ => (blockFacts i).1)
  rw [massOne] at bounds
  have exactCount : mass (List.finRange p.n) (localCount p w)=p.n := by omega
  have zero : clauseCount p w=0 := by omega
  constructor
  · intro i d
    have countAt := mass_equal (List.finRange p.n) (fun _ => 1) (localCount p w)
      (fun i _ => (blockFacts i).1) (massOne.trans exactCount.symm) i (List.mem_finRange i)
    exact (blockFacts i).2 countAt.symm d
  · intro j
    exact zero_at _ _ zero j (List.mem_finRange j)

theorem eval_iff {n : Nat} (a : Fin n → Bool) (l : Literal n) :
    l.eval a=true ↔ slot l.positive=slot (a l.index) := by
  cases s : l.positive <;> cases b : a l.index <;> simp [Literal.eval,slot,s,b] <;> decide

theorem satisfied_iff (p : CNF) (a : Fin p.n → Bool) (j : Fin p.clauses.length) :
    (clauseValues p a j).any id=true ↔ ∃ l ∈ p.clauses.get j, l.eval a=true := by
  simp [clauseValues,List.any_map,List.any_eq_true]

theorem builds (p : CNF) (a : Fin p.n → Bool) (sat : p.Satisfied a) : valid (output p) (lift p a) := by
  have pick (i : Fin p.n) : localWord p (lift p a) i = (fun d => d == slot (a i)) := by
    funext d
    simp [lift,localWord,(codec p).decode_encode]
  refine ⟨?_,?_⟩
  · change (VertexSubsets.card (lift p a) : Int) ≤ p.n
    rw [card_split]
    have counts : mass (List.finRange p.n) (localCount p (lift p a)) = p.n := by
      rw [mass_congr _ _ (fun _ => 1) (fun i => by
        change card (List.finRange 4) (localWord p (lift p a) i)=1
        rw [pick]
        exact SetPackingBridge.singleton_card _)]
      simp [mass_const]
    have none : clauseCount p (lift p a)=0 := by
      simp [clauseCount,card,lift,(codec p).decode_encode]
    simp [counts,none]
  · intro v
    change Fin (order p) at v
    rw [← (codec p).encode_decode v]
    generalize (codec p).decode v = c
    cases c with
    | inl point =>
      obtain ⟨i,d⟩ := point
      refine ⟨(codec p).encode (.inl (i,slot (a i))),?_,?_⟩
      · simp [lift,(codec p).decode_encode]
      · rw [closed_layout,own_block]
        exact state_covers _ _
    | inr j =>
      obtain ⟨l,member,hit⟩ := (satisfied_iff p a j).mp (sat j)
      refine ⟨(codec p).encode (.inl (l.index,slot l.positive)),?_,?_⟩
      · simp [lift,(codec p).decode_encode,(eval_iff a l).mp hit]
      · rw [closed_layout]
        simp only [typedClosed,Sum.inr_ne_inl,decide_false,Bool.false_or,adjacent,attach]
        exact List.any_eq_true.mpr ⟨l,member,Bool.and_eq_true_iff.mpr ⟨BEq.rfl,BEq.rfl⟩⟩

theorem recovers (p : CNF) (w : Fin (order p) → Bool) (isValid : valid (output p) w) :
    p.Satisfied (decode p w) := by
  intro j
  obtain ⟨u,selected,neighbor⟩ := isValid.2 ((codec p).encode (.inr j))
  change Fin (order p) at u
  rw [← (codec p).encode_decode u,closed_layout] at neighbor
  generalize eq : (codec p).decode u = c at neighbor
  have selected' : w ((codec p).encode c)=true := by
    rw [← eq,(codec p).encode_decode]
    exact selected
  obtain ⟨states,noClauses⟩ := rigid p w isValid
  cases c with
  | inr k => rw [noClauses] at selected'; contradiction
  | inl point =>
    obtain ⟨i,d⟩ := point
    simp only [typedClosed,Sum.inr_ne_inl,decide_false,Bool.false_or,adjacent,attach] at neighbor
    obtain ⟨l,member,edge⟩ := List.any_eq_true.mp neighbor
    have atVariable : l.index=i := eq_of_beq (Bool.and_eq_true_iff.mp edge).1
    have atSlot : slot l.positive=d := eq_of_beq (Bool.and_eq_true_iff.mp edge).2
    have chosenSlot : d=slot (decode p w i) := by
      apply eq_of_beq
      exact (states i d).symm.trans selected'
    exact (satisfied_iff p _ j).mpr ⟨l,member,(eval_iff _ l).mpr
      (atSlot.trans (by simpa only [atVariable] using chosenSlot))⟩

def witnesses (p : CNF) : WitnessEquiv (Solutions satProblem p) (Solutions problem (output p)) where
  encode s := ⟨lift p s.val,builds p s.val s.property⟩
  decode w := ⟨decode p w.val,recovers p w.val w.property⟩
  decode_encode s := by
    apply Subtype.ext
    funext i
    change decode p (lift p s.val) i = s.val i
    simp only [decode,lift,(codec p).decode_encode]
    cases s.val i <;> decide
  encode_decode w := by
    apply Subtype.ext
    funext u
    obtain ⟨states,noClauses⟩ := rigid p w.val w.property
    change lift p (decode p w.val) u = w.val u
    rw [← (codec p).encode_decode u]
    cases (codec p).decode u with
    | inl point =>
      simpa only [lift,(codec p).decode_encode,localWord] using (states point.1 point.2).symm
    | inr clause =>
      simpa only [lift,(codec p).decode_encode] using (noClauses clause).symm

def reduction : ParsimoniousReduction satProblem problem where
  map := output
  witnesses := witnesses

def three : ParsimoniousReduction NumericRoutes.threeSatProblem problem where
  map p := output p.val
  witnesses p := witnesses p.val

end NPFormal.SatDomination
