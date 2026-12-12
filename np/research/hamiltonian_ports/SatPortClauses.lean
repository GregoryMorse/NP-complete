import PortGraphs
import ExactOneWitnesses
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatPortClauses
open PortGraphs PermutationMatrix

abbrev ofTriples (p : TripleBridge.Input) : CNF := ⟨p.n,p.tape.map TripleBridge.Triple.literals⟩

def rowExact {n : Nat} (bits : Fin n → Bool) (row : List (Literal n)) : Prop :=
  ExactlyOne (fun i => (row.get i).eval bits)

theorem row_exact_list (f : CNF) (bits : Fin f.n → Bool) :
    PreciselyOne f bits ↔ ∀ row∈f.clauses,rowExact bits row := by
  constructor
  · intro h row member
    obtain ⟨i,fit,same⟩ := List.mem_iff_getElem.mp member
    rw [← same]
    exact h ⟨i,fit⟩
  · intro h c
    exact h (f.clauses.get c) (List.get_mem ..)

def tripleWord (a b c : Bool) (i : Fin 3) : Bool := [a,b,c].get i

theorem word_iff (a b c : Bool) : TripleBridge.truth true a b c=true ↔ ExactlyOne (tripleWord a b c) := by
  cases a <;> cases b <;> cases c <;> unfold ExactlyOne <;> decide

theorem triple_word {n : Nat} (t : TripleBridge.Triple n) (bits : Fin n → Bool) :
    TripleBridge.holds true bits t=true ↔ rowExact bits t.literals := by
  have view : (fun i : Fin t.literals.length => (t.literals.get i).eval bits)=
      tripleWord (t.first.eval bits) (t.second.eval bits) (t.third.eval bits) := by
    funext i
    change (t.literals.get i).eval bits=[t.first.eval bits,t.second.eval bits,t.third.eval bits].get i
    have atMost : i.val<3 := i.isLt
    rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega) with z|o|w
    · have h : i=⟨0,by change 0<3; decide⟩ := Fin.ext z
      subst i
      rfl
    · have h : i=⟨1,by change 1<3; decide⟩ := Fin.ext o
      subst i
      rfl
    · have h : i=⟨2,by change 2<3; decide⟩ := Fin.ext w
      subst i
      rfl
  change TripleBridge.truth true _ _ _ = true ↔ ExactlyOne _
  rw [view]
  exact word_iff _ _ _

theorem triples_exact (p : TripleBridge.Input) (bits : Fin p.n → Bool) :
    PreciselyOne (ofTriples p) bits ↔ TripleBridge.accepts .exactOne p bits=true := by
  rw [row_exact_list (ofTriples p) bits]
  simp only [ofTriples,TripleBridge.accepts,TripleBridge.Kind.exact,TripleBridge.Kind.normalized]
  have pinEmpty : TripleBridge.pin p.n false=[] := by unfold TripleBridge.pin; split <;> rfl
  rw [pinEmpty]
  change (∀ row∈p.tape.map TripleBridge.Triple.literals,rowExact bits row) ↔
    (p.tape.all (TripleBridge.holds true bits) && true)=true
  rw [Bool.and_true,List.all_eq_true]
  constructor
  · intro h triple seen
    exact (triple_word triple bits).mpr (h triple.literals (List.mem_map_of_mem seen))
  · intro h row seen
    obtain ⟨triple,there,rfl⟩ := List.mem_map.mp seen
    exact (triple_word triple bits).mp (h triple there)

def pinFirst (n i : Nat) : Nat := if i<2 then n+i else if i<n+2 then i-2 else i
def restore (n i : Nat) : Nat := if i<n then i+2 else if i<n+2 then i-n else i

theorem pinFirst_inverse (n i : Nat) : restore n (pinFirst n i)=i := by
  unfold pinFirst
  split
  · rename_i h
    rw [restore,ite_eq_right (by omega : ¬n+i<n),ite_eq_left (by omega : n+i<n+2)]
    omega
  · rename_i a
    split
    · rename_i b
      rw [restore,ite_eq_left (by omega : i-2<n)]
      omega
    · rename_i b
      rw [restore,ite_eq_right (by omega : ¬i<n),ite_eq_right b]

theorem restore_inverse (n i : Nat) : pinFirst n (restore n i)=i := by
  unfold restore
  split
  · rename_i h
    rw [pinFirst,ite_eq_right (by omega : ¬i+2<2),ite_eq_left (by omega : i+2<n+2)]
    omega
  · rename_i a
    split
    · rename_i b
      rw [pinFirst,ite_eq_left (by omega : i-n<2)]
      omega
    · rename_i b
      rw [pinFirst,ite_eq_right (by omega : ¬i<2),ite_eq_right b]

def pinsFirst (n dim : Nat) (fit : n+2≤dim) : WitnessEquiv (Fin dim) (Fin dim) where
  encode i := ⟨pinFirst n i.val,by
    have bound := i.isLt
    unfold pinFirst
    split
    · omega
    · split <;> omega⟩
  decode i := ⟨restore n i.val,by
    have bound := i.isLt
    unfold restore
    split
    · omega
    · split <;> omega⟩
  decode_encode i := Fin.ext (pinFirst_inverse n i.val)
  encode_decode i := Fin.ext (restore_inverse n i.val)

def tripleInput (f : CNF) (ok : ExactOneEmission.bad f=false) : CNF :=
  ofTriples (ExactOneEmission.live false f ok)

theorem dimension_at_least (f : CNF) (ok : ExactOneEmission.bad f=false) :
    f.n≤(tripleInput f ok).n := by
  change f.n≤ExactOneEmission.dimension false f
  unfold ExactOneEmission.dimension ExactOneEmission.start
  omega

theorem room_for_pins (f : CNF) (ok : ExactOneEmission.bad f=false) (nonempty : f.clauses≠[]) :
    f.n+2≤(tripleInput f ok).n := by
  have h : f.clauses.isEmpty=false := List.isEmpty_eq_false_iff.mpr nonempty
  change f.n+2≤ExactOneEmission.dimension false f
  simp only [ExactOneEmission.dimension,ExactOneEmission.start,ExactOneEmission.anchorBits,
    ExactOneEmission.anchored,Bool.not_false,h,Bool.and_self,ite_true,List.length_cons,List.length_nil]
  omega

def rowOrder (f : CNF) (ok : ExactOneEmission.bad f=false) : PortTape.RowOrder (tripleInput f ok) :=
  if empty : f.clauses=[] then WitnessEquiv.refl _ else pinsFirst f.n _ (room_for_pins f ok empty)

def exactInputWitnesses (f : CNF) (ok : ExactOneEmission.bad f=false) :
    WitnessEquiv (Solutions satProblem f) {bits // PreciselyOne (tripleInput f ok) bits} := by
  let e := (ExactOneWitnesses.exact false).witnesses f
  have law : ExactOneEmission.output false f=ExactOneEmission.live false f ok := by
    simp only [ExactOneEmission.output,ok,dite_true]
  change WitnessEquiv (Solutions satProblem f)
    {bits : Fin (ExactOneEmission.output false f).n → Bool //
      TripleBridge.accepts .exactOne (ExactOneEmission.output false f) bits=true} at e
  rw [law] at e
  exact e.trans ((WitnessEquiv.refl _).restrict _ _ (fun b => (triples_exact _ b).symm))

end NPFormal.SatPortClauses
