import NaeTape

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeEmission
open Complexity.SAT TripleBridge NaeTape

def bounded (n : Nat) (t : RTriple) : Prop :=
  t.1.var<n ∧ t.2.1.var<n ∧ t.2.2.var<n

theorem bounded_mono {n m : Nat} {t : RTriple} (h : bounded n t) (order : n ≤ m) :
    bounded m t :=
  ⟨Nat.lt_of_lt_of_le h.1 order,Nat.lt_of_lt_of_le h.2.1 order,Nat.lt_of_lt_of_le h.2.2 order⟩

private theorem chain_below (start : Nat) (head : Raw) (last : Option Raw) (xs : List Raw)
    (positive : 0 < start) (headBelow : head.var < start)
    (lastBelow : ∀ l, last = some l → l.var < start)
    (source : ∀ l ∈ xs, l.var < start) :
    ∀ t ∈ chain start head last xs, bounded (start+xs.length) t := by
  induction xs generalizing start head with
  | nil =>
      intro t found
      have eq : t = terminal head last := List.mem_singleton.mp found
      subst t
      cases last with
      | none =>
          exact ⟨headBelow,positive,positive⟩
      | some r =>
          exact ⟨headBelow,lastBelow r rfl,positive⟩
  | cons b xs ih =>
      intro t found
      have hb := source b (by simp)
      rcases List.mem_append.mp found with localG | rest
      · rcases List.mem_cons.mp localG with rfl | other
        · change head.var < start+(b::xs).length ∧ b.var < start+(b::xs).length ∧
            start < start+(b::xs).length
          simp only [List.length_cons]
          omega
        · rcases List.mem_cons.mp other with rfl | final
          · change head.var < start+(b::xs).length ∧ start < start+(b::xs).length ∧
              0 < start+(b::xs).length
            simp only [List.length_cons]
            omega
          · obtain rfl := List.mem_singleton.mp final
            change b.var < start+(b::xs).length ∧ start < start+(b::xs).length ∧
              0 < start+(b::xs).length
            simp only [List.length_cons]
            omega
      · have tail := ih (start+1) (FlatCompiler.positive start) (by omega) (by
          change start < start+1
          omega) (fun l eq => Nat.lt_succ_of_lt (lastBelow l eq))
          (fun l member => Nat.lt_succ_of_lt (source l (by simp [member]))) t rest
        simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail

private theorem clause_below (start : Nat) (compact : Bool) (c : List Raw)
    (pos : 0 < start) (legal : ∀ l ∈ c, l.var < start) :
    ∀ t ∈ clause compact start c, bounded (start + extra compact c) t := by
  cases c with
  | nil =>
      intro t h
      obtain rfl := List.mem_singleton.mp h
      change 0 < start + extra compact [] ∧ 0 < start + extra compact [] ∧ 0 < start + extra compact []
      exact ⟨by omega,by omega,by omega⟩
  | cons x xs =>
      apply chain_below _ _ _ _ pos (legal x (by simp))
      · intro l time
        apply legal l (List.mem_cons_of_mem _ ?_)
        cases compact
        · simp [residual] at time
        · obtain ⟨ys, eq⟩ := List.getLast?_eq_some_iff.mp time
          simp [eq]
      · intro l fromGate
        apply legal l (List.mem_cons_of_mem _ ?_)
        cases compact
        · exact fromGate
        · exact List.dropLast_subset xs fromGate

theorem tape_below (compact : Bool) (start : Nat) (cs : List (List Raw))
    (pos : 0 < start) (legal : FlatCompiler.Below start cs) :
    ∀ t ∈ tape compact start cs, bounded (start + auxiliaries compact cs) t := by
  induction cs generalizing start with
  | nil => simp [tape]
  | cons c cs ih =>
      intro t found
      have hc : extra compact c ≤ auxiliaries compact (c::cs) := by
        simp only [auxiliaries,List.map_cons,List.sum_cons]
        omega
      rcases List.mem_append.mp found with l | r
      · exact bounded_mono (clause_below start compact c pos (legal c (by simp)) t l)
          (Nat.add_le_add_left hc start)
      · have hr := ih (start+extra compact c) (by omega)
          (fun r present l found => Nat.lt_of_lt_of_le (legal r (by simp [present]) l found)
            (Nat.le_add_right _ _)) t r
        simpa only [auxiliaries,List.map_cons,List.sum_cons,Nat.add_assoc] using hr

theorem shifted_below (f : NPFormal.CNF) : FlatCompiler.Below (f.n+1) (shifted f) := by
  intro c hc l hl
  obtain ⟨original,member,rfl⟩ := List.mem_map.mp hc
  obtain ⟨a,seen,rfl⟩ := List.mem_map.mp hl
  exact Nat.succ_lt_succ (FlatCompiler.input_below f original member a seen)

def typedLiteral (n : Nat) (l : Raw) (h : l.var<n) : Literal n := ⟨⟨l.var,h⟩,l.positive⟩

def typedTriple (n : Nat) (t : RTriple) (h : bounded n t) : Triple n :=
  ⟨typedLiteral n t.1 h.1,typedLiteral n t.2.1 h.2.1,typedLiteral n t.2.2 h.2.2⟩

def pack (n : Nat) (ts : List RTriple) (safe : ∀ t ∈ ts, bounded n t) : Input :=
  ⟨n,ts.pmap (typedTriple n) safe⟩

theorem literal_values {n : Nat} (w : Fin n → Bool) (l : Raw) (h : l.var<n) :
    (typedLiteral n l h).eval w = evalLiteral (PalomarBridge.extend w) l := by
  simp [typedLiteral, Literal.eval, evalLiteral, PalomarBridge.extend,h]
  rfl

theorem pack_values (n : Nat) (ts : List RTriple) (safe : ∀ t ∈ ts, bounded n t)
    (w : Fin n → Bool) :
    (pack n ts safe).tape.all (TripleBridge.holds false w) =
      holdsTape (PalomarBridge.extend w) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      have tail := ih (fun v mem => safe v (List.mem_cons_of_mem t mem))
      have head : TripleBridge.holds false w (typedTriple n t (safe t (by simp))) =
          row (PalomarBridge.extend w) t := by
        simp [TripleBridge.holds,typedTriple,row,literal_values]
      change (TripleBridge.holds false w (typedTriple n t (safe t (by simp))) &&
        (pack n ts (fun v mem => safe v (List.mem_cons_of_mem t mem))).tape.all
          (TripleBridge.holds false w)) = _
      rw [head,tail]
      rfl

def targetKind (normalized : Bool) : Kind := if normalized then .normalizedNae else .nae

theorem pack_semantics (n : Nat) (pos : 0<n) (ts : List RTriple) (safe : ∀ t ∈ ts,bounded n t)
    (w : Fin n → Bool) (normalized : Bool) :
    TripleBridge.accepts (targetKind normalized) (pack n ts safe) w = true ↔
      holdsTape (PalomarBridge.extend w) ts = true ∧ (normalized = true → w ⟨0,pos⟩ = false) := by
  change (((pack n ts safe).tape.all (TripleBridge.holds (targetKind normalized).exact w)) &&
    TripleBridge.satisfied n w (pin n (targetKind normalized).normalized)) = true ↔ _
  have flag : (targetKind normalized).exact = false := by cases normalized <;> rfl
  rw [flag,pack_values]
  cases normalized <;> simp [targetKind,Kind.normalized,pin,pos,TripleBridge.satisfied,Literal.eval]

def bad (f : NPFormal.CNF) : Bool := f.clauses.any List.isEmpty

def failed : Input := ⟨1,[⟨⟨0,true⟩,⟨0,true⟩,⟨0,true⟩⟩]⟩

def start (f : NPFormal.CNF) : Nat := f.n + 1
def dimension (compact : Bool) (f : NPFormal.CNF) : Nat := start f + auxiliaries compact (shifted f)

def live (compact : Bool) (f : NPFormal.CNF) : Input :=
  pack (dimension compact f) (tape compact (start f) (shifted f))
    (tape_below compact (start f) (shifted f) (by simp [start]) (shifted_below f))

def output (compact : Bool) (f : NPFormal.CNF) : Input :=
  if bad f then failed else live compact f

theorem wellFormed (compact normalized : Bool) (f : NPFormal.CNF) :
    (targetKind normalized).wellFormed (output compact f) = true := by
  cases normalized <;> rfl

end NPFormal.NaeEmission
