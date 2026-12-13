import ShiftTape
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace ColorPath
open NPFormal
open PaletteOR (Color bit)

open PaletteLayout
open PaletteTape (lookup base negativeIndices literal_value)
open PaletteSizes (gates)

variable {n : Nat}

/-- The first literal is compared against the accumulated tail. -/
def flipHead : List (Literal n) → List (Literal n)
  | [] => []
  | l::ls => ⟨l.index,!l.positive⟩ :: ls

abbrev ports (p : CNF) : CNF := ⟨p.n,p.clauses.map flipHead⟩
def change (f b : Bool) := if f then !b else b
def convert (f : Fin n → Bool) (l : Literal n) : Literal n :=
  ⟨l.index,change (f l.index) l.positive⟩
def switch (f x : Fin n → Bool) := fun i => change (f i) (x i)
abbrev recode (p : CNF) (f : Fin p.n → Bool) : CNF :=
  ⟨p.n,p.clauses.map (List.map (convert f))⟩

def occurs (p : CNF) (i : Fin p.n) (b : Bool) :=
  p.clauses.any (fun r => r.any (fun l => l.index==i && l.positive==b))

def flips (p : CNF) := fun i => occurs p i false && !occurs p i true
def mixed (p : CNF) := (List.finRange p.n).filter (fun i => occurs p i true && occurs p i false)

theorem labels (p : CNF) (f : Fin p.n → Bool) :
    negativeIndices (recode p f)=(List.finRange p.n).filter (fun i => occurs p i (f i)) := by
  have eq (i : Fin p.n) (l : Literal p.n) :
      (((convert f l).index==i) && !(convert f l).positive)=((l.index==i) && (l.positive==f i)) := by
    by_cases h : l.index=i
    · cases h1 : f i <;> cases h2 : l.positive <;> simp [convert,change,h,h1,h2]
    · simp [convert,show (l.index==i)=false from beq_eq_false_iff_ne.mpr h]
  simp only [negativeIndices,recode,List.any_map,Function.comp_def,occurs]
  apply congrArg (List.filter · (List.finRange p.n))
  funext i
  exact congrArg p.clauses.any (funext fun r => congrArg r.any (funext (eq i)))

theorem attained (p : CNF) : negativeIndices (recode p (flips p))=mixed p := by
  rw [labels]
  unfold mixed
  apply congrArg (List.filter · (List.finRange p.n))
  funext i
  cases a : occurs p i false <;> cases b : occurs p i true <;> simp [flips,a,b]

theorem phaseMinimum (p : CNF) (f : Fin p.n → Bool) :
    (mixed p).length≤(negativeIndices (recode p f)).length := by
  rw [labels]
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro i h
  obtain ⟨inside,both⟩ := List.mem_filter.mp h
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp both
  exact List.mem_filter.mpr ⟨inside,by cases f i <;> assumption⟩

theorem involution (f x : Fin n → Bool) : switch f (switch f x)=x := by
  funext i
  cases h : f i <;> simp [switch,change,h]

theorem converted (f x : Fin n → Bool) (l : Literal n) :
    (convert f l).eval (switch f x)=l.eval x := by
  cases a : f l.index <;> cases b : l.positive <;> simp [convert,switch,Literal.eval,change,a,b]

abbrev phase (p : CNF) := flips (ports p)
abbrev inputTape (p : CNF) := recode (ports p) (phase p)
def plan (p : CNF) : Plan p.n := (emit (base (inputTape p)) (inputTape p).clauses).plan

theorem noEmpty (p : CNF) (live : []∉p.clauses) : []∉(inputTape p).clauses := by
  intro mem
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp hx
  cases r with
  | nil => exact live h
  | cons l ls => simp [flipHead] at eq

theorem hitRow (p : CNF) (row : List (Literal p.n)) (w : Fin p.n → Bool) (h : row∈p.clauses) :
    testRow (base (inputTape p)) (switch (phase p) w) ((flipHead row).map (convert (phase p))) =
    row.any (fun l => l.eval w) := by
  have read (l : Literal p.n) (hl : l∈flipHead row) :
      (lookup (base (inputTape p)) (convert (phase p) l)).evaluate (switch (phase p) w)=l.eval w := by
    have mem : ((flipHead row).map (convert (phase p)))∈(inputTape p).clauses :=
      List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,rfl⟩
    exact (literal_value _ _ _ _ mem (List.mem_map.mpr ⟨l,hl,rfl⟩)).trans (converted _ _ _)
  cases row with
  | nil => rfl
  | cons l ls =>
    let k : Literal p.n := ⟨l.index,!l.positive⟩
    have rev : (!(k.eval w))=l.eval w := by cases b : l.positive <;> simp [k,Literal.eval,b]
    have first := read k List.mem_cons_self
    change testRow _ _ ((k::ls).map _) = _
    rw [List.map_cons,testRow,first,rev,List.any_cons,PaletteTape.hit,List.any_map]
    apply congrArg (l.eval w || ·)
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,List.any_eq_true]
    exact exists_congr (fun i => and_congr_right (fun hi => by
      simp only [Function.comp_def,read i (List.mem_cons_of_mem k hi)]))

theorem semantics (p : CNF) (live : []∉p.clauses) (w : Fin p.n → Bool) :
    p.Satisfied w ↔ (plan p).valid (switch (phase p) w)=true := by
  unfold plan
  rw [emit_spec _ _ _ (noEmpty p live)]
  have first : (base (inputTape p)).plan.valid (switch (phase p) w)=true :=
    PaletteTape.bank_valid _ _ _
  rw [first,Bool.true_and,PalomarBridge.satisfied_iff_all]
  simp only [inputTape,recode,ports,List.all_map,Function.comp_def,List.all_eq_true]
  exact forall_congr' (fun r => forall_congr' (fun h => (congrArg (· = true) (hitRow p r w h)).symm.to_iff))

end ColorPath
