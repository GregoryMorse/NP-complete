import ClauseMaxSat
import DominationBlock
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover
open ClauseFrontier FiniteRegions MaxSatBridge
variable {n : Nat}

/-- False slots first, then true slots. The rows are positive coverage
requirements over literal labels. In particular a pair is not a tautology. -/
def label (l : Literal n) : Fin (n+n) :=
  if l.positive then Fin.natAdd n l.index else l.index.castAdd n

def read (w : Fin (n+n) → Bool) (l : Literal n) := w (label l)

def encode (a : Fin n → Bool) : Fin (n+n) → Bool :=
  Fin.addCases (fun i => !(a i)) a

def decode (w : Fin (n+n) → Bool) (i : Fin n) := w (i.natAdd n)

theorem read_encode (a : Fin n → Bool) (l : Literal n) :
    read (encode a) l=l.eval a := by
  cases h : l.positive <;> simp only [read,encode,label,Literal.eval,h,Bool.false_eq_true,ite_false,ite_true,Fin.addCases_left,Fin.addCases_right]

theorem back (a : Fin n → Bool) : decode (encode a)=a := by
  funext i
  simp only [decode,encode,Fin.addCases_right]

theorem ext_read {w v : Fin (n+n) → Bool} (eq : ∀ l,read w l=read v l) : w=v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact eq ⟨j,false⟩
  · exact eq ⟨j,true⟩

def pair (i : Fin n) : Row n := [⟨i,false⟩,⟨i,true⟩]
def raw (p : CNF) : Tape p.n := rows p ++ (List.finRange p.n).map pair
def supports (p : CNF) : Tape p.n := reduce (raw p)

def meets (w : Fin (n+n) → Bool) (r : Row n) := ∃ l∈r, read w l=true
def accepts (t : Tape n) (w : Fin (n+n) → Bool) := chosen w ≤ n ∧ ∀ r∈t,meets w r

def instanceOf (t : Tape n) : SetInstance :=
  ⟨t.length,n+n,fun j i => decide (i∈(t.get j).map label),n⟩

theorem interpreted (t : Tape n) (w : Fin (n+n) → Bool) :
    Covers (instanceOf t) w ↔ accepts t w := by
  change ((chosen w : Int) ≤ (n : Int) ∧ ∀ j : Fin t.length,
    ∃ i,w i=true ∧ decide (i∈(t.get j).map label)=true) ↔ _
  simp only [Int.ofNat_le,decide_eq_true_eq,List.mem_map,accepts]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h r hr
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
    obtain ⟨_,yes,l,hl,rfl⟩ := h j
    exact ⟨l,hl,yes⟩
  · intro h j
    obtain ⟨l,hl,on⟩ := h _ (List.get_mem t j)
    exact ⟨label l,on,l,hl,rfl⟩

theorem reduced (p : CNF) (w : Fin (p.n+p.n) → Bool) :
    accepts (supports p) w ↔ accepts (raw p) w := by
  have spec := reduce_spec (raw p)
  refine and_congr_right (fun _ => ⟨?_,fun h r hr => h r (spec.1 hr)⟩)
  intro h r hr
  obtain ⟨q,hq,sub⟩ := spec.2.1 r hr
  obtain ⟨l,hl,on⟩ := h q hq
  exact ⟨l,sub hl,on⟩

def localSum (w : Fin (n+n) → Bool) (i : Fin n) :=
  indicator (read w ⟨i,false⟩) + indicator (read w ⟨i,true⟩)

theorem chosen_split (w : Fin (n+n) → Bool) :
    chosen w = mass (List.finRange n) (localSum w) := by
  unfold chosen
  rw [List.ofFn_add]
  unfold localSum
  rw [mass_add,←card_mass,←card_mass]
  have map (f : Fin n → Bool) : List.ofFn f=(List.finRange n).map f := by
    rw [List.finRange, List.map_ofFn]
    rfl
  simp only [List.countP_eq_length_filter,List.filter_append,List.length_append,map,card,List.filter_map,
    List.length_map,Function.comp_def,id_eq]
  rfl

theorem count_encode (a : Fin n → Bool) : chosen (encode a)=n := by
  rw [chosen_split,mass_congr _ _ (fun _ => 1),mass_const]
  · simp
  · intro i
    cases h : a i <;> simp [localSum,read_encode,Literal.eval,h,indicator]

theorem rigid (p : CNF) (w : Fin (p.n+p.n) → Bool) (ok : accepts (raw p) w) :
    encode (decode w)=w := by
  have each (i : Fin p.n) : 1 ≤ localSum w i := by
    have mem : pair i ∈ raw p := List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))
    have h := ok.2 _ mem
    simp [meets,pair] at h
    rcases h with yes | yes <;> simp [localSum,indicator,yes]
  have total : mass (List.finRange p.n) (fun _ => 1)=p.n := by simp [mass_const]
  have eq := mass_equal (List.finRange p.n) (fun _ => 1) (localSum w)
    (fun i _ => each i) (Nat.le_antisymm (mass_le _ _ _ (fun i _ => each i))
      (by rw [←chosen_split,total]; exact ok.1))
  apply ext_read
  rintro ⟨i,b⟩
  have h := eq i (List.mem_finRange i)
  rw [read_encode]
  change (if b then read w ⟨i,true⟩ else !(read w ⟨i,true⟩))=_
  cases t : read w ⟨i,true⟩ <;> cases f : read w ⟨i,false⟩ <;> cases b <;>
    simp [localSum,indicator,t,f] at h ⊢

theorem on_word (t : Tape n) (a : Fin n → Bool) :
    accepts t (encode a) ↔ ∀ r∈t,hit a r=true := by
  simp only [accepts,count_encode,Nat.le_refl,true_and,meets,read_encode,hit,List.any_eq_true]

theorem on_source (p : CNF) (a : Fin p.n → Bool) :
    p.Satisfied a ↔ Covers (instanceOf (supports p)) (encode a) := by
  rw [interpreted,reduced,on_word]
  apply (agree p a).trans
  apply (all_hits (output p) a).trans
  change (∀ r∈rows p,hit a r=true) ↔ ∀ r∈raw p,hit a r=true
  refine ⟨?_,fun h r hr => h r (List.mem_append_left _ hr)⟩
  intro h r hr
  rcases List.mem_append.mp hr with old | guard
  · exact h r old
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp guard
  cases v : a i <;> simp [pair,hit,Literal.eval,v]

def direct : ParsimoniousReduction satProblem coverProblem where
  map p := instanceOf (supports p)
  witnesses p := {
    encode a := ⟨encode a.val,(on_source p a.val).mp a.property⟩
    decode w := ⟨decode w.val,(on_source p _).mpr (by
      rw [rigid p w.val ((reduced p w.val).mp ((interpreted _ _).mp w.property))]
      exact w.property)⟩
    decode_encode a := Subtype.ext (back a.val)
    encode_decode w := Subtype.ext (rigid p w.val ((reduced p w.val).mp ((interpreted _ _).mp w.property))) }

def hitting : ParsimoniousReduction satProblem hittingProblem := direct.trans coverToHitting

end NPFormal.PairedCover
