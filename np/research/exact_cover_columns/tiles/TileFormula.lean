import TileClause
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

open NPFormal LocalTupleClauses FiniteRegions
abbrev Input := {p : CNF // ∀ r∈p.clauses,r.length≤3}
variable {n : Nat}
def narrow (cs : List (Row n)) :=
  ∀ c∈cs,c.length≤3 ∧ (c.map Literal.index).Nodup

theorem normalized (p : Input) : narrow (clauses p.val) := by
  intro c mem
  have distinct := unique_variables p.val c mem
  refine ⟨?_,distinct⟩
  obtain ⟨r,h,_,eq⟩ := (normalized_member p.val c).mp mem
  have sub : c.map Literal.index ⊆ r.map Literal.index := by
    intro i hi
    obtain ⟨l,inC,rfl⟩ := List.mem_map.mp hi
    rw [← eq,clause_member] at inC
    exact List.mem_map.mpr ⟨l,inC,rfl⟩
  have len := distinct.length_le_of_subset sub
  simp at len
  exact Nat.le_trans len (p.property r h)

theorem trueClauses (p : Input) (x : Mask p.val.n) :
    NumericRoutes.threeSatProblem.valid p x ↔ ∀ r∈clauses p.val, hot r x := by
  apply (satisfied p.val x).symm.trans
  apply (PalomarBridge.satisfied_iff_all (output p.val) x).trans
  exact List.all_eq_true

def make (e : Bool) (j : Nat) : List (Row n) → Cols
  | [] => []
  | r::rs => block e j r ++ make e (j+amount e r.length) rs

def code (e : Bool) (rs : List (Row n)) (x : Mask n) :=
  rs.flatMap (localBits e x)

def slots (e : Bool) (rs : List (Row n)) := mass rs (fun r => amount e r.length)

theorem codeSize (e : Bool) (rs : List (Row n)) (x : Mask n) :
    (code e rs x).length=slots e rs := by
  simp [code,slots,mass,List.length_flatMap,Function.comp_def,wordSize]

theorem makeClean (e : Bool) (j k : Nat) (rs : List (Row n)) (h : narrow rs)
    (start : 2*n≤j) (stop : j+slots e rs≤k) : clean k (make e j rs) := by
  induction rs generalizing j with
  | nil => simp [clean,make]
  | cons r rs ih =>
    change j+(amount e r.length+slots e rs)≤k at stop
    rw [make,appendGood]
    exact ⟨blockClean e j k r (h _ (by simp)).2 start (by omega),
      ih _ (fun t m => h _ (List.mem_cons_of_mem _ m)) (by omega) (by omega)⟩

theorem makeCodec (e : Bool) (j : Nat) (rs : List (Row n)) (width : narrow rs)
    (x : Mask n) (w : Bits) (h : coded x w) :
    (accepts (make e j rs) w → (∀ r∈rs,hot r x) ∧ (e=true → fits w j (code e rs x))) ∧
    ((∀ r∈rs,hot r x) → fits w j (code e rs x) → accepts (make e j rs) w) := by
  induction rs generalizing j with
  | nil => simp [make,code,accepts,fits]
  | cons r rs ih =>
    have a := localCodec e j r (width r (by simp)).1 x w h
    have b := ih (j+amount e r.length) (fun t m => width _ (List.mem_cons_of_mem _ m))
    rw [make,appendOK,show code e (r::rs) x=localBits e x r++code e rs x from rfl,
      fits_append,wordSize]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨first,tail⟩
      exact ⟨⟨(a.1 first).1,(b.1 tail).1⟩,fun eq => ⟨(a.1 first).2 eq,(b.1 tail).2 eq⟩⟩
    · rintro ⟨first,tail⟩ ⟨l,r'⟩
      exact ⟨a.2 first l,b.2 tail r'⟩

def markers (n : Nat) : Cols := (List.finRange n).map (fun i => [2*i.val,2*i.val+1])

def read (n : Nat) (w : Bits) : Mask n := fun i => w (2*i.val+1)

theorem markersClean (k : Nat) (h : 2*n≤k) : clean k (markers n) := by
  simp [clean,markers]
  intro i
  omega

theorem markersOK (n : Nat) (w : Bits) : accepts (markers n) w ↔ coded (read n w) w := by
  simp [accepts,markers,read,coded]
  apply forall_congr'
  intro i
  simp [Bool.forall_bool,bit]
  cases w (2*i.val) <;> cases w (2*i.val+1) <;> decide

def rows (p : Input) (e t : Bool) :=
  2*p.val.n+slots e (clauses p.val)+bit t
def cols (p : Input) (e : Bool) := markers p.val.n++make e (2*p.val.n) (clauses p.val)
def emit (p : Input) (e t : Bool) := matrix (rows p e t) (cols p e)

theorem allClean (p : Input) (e t : Bool) : clean (rows p e t) (cols p e) := by
  rw [cols,appendGood]
  unfold rows
  exact ⟨markersClean _ (by omega),makeClean e _ _ _ (normalized p) (by omega) (by omega)⟩

def pull (p : Input) (e t : Bool) (w : Mask (rows p e t)) := read p.val.n (expand w)
def tag (p : Input) (e t : Bool) (w : Mask (rows p e t)) :=
  expand w (2*p.val.n+slots e (clauses p.val))

theorem sound (p : Input) (e t : Bool) (w : Mask (rows p e t))
    (ok : IndexedExactCover.valid (emit p e t) w) :
    NumericRoutes.threeSatProblem.valid p (pull p e t w) ∧
    coded (pull p e t w) (expand w) ∧
    (e=true → fits (expand w) (2*p.val.n) (code e (clauses p.val) (pull p e t w))) := by
  have a := (actual _ _ (allClean p e t) w).mp ok
  rw [cols,appendOK,markersOK] at a
  have out := (makeCodec _ _ _ (normalized p) _ _ a.1).1 a.2
  exact ⟨(trueClauses p _).mpr out.1,a.1,out.2⟩

end CoverTiles
