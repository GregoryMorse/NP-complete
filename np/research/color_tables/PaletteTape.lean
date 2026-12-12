import PaletteCells
import NPFormal.PalomarBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PaletteTape
open PaletteLayout PaletteCells

structure Tape (n : Nat) where
  plan : Plan n
  ports : Fin n → Bool → Port plan

def initial (n : Nat) : Tape n := ⟨start n,fun i _ => input i⟩

def negateAt {n : Nat} (t : Tape n) (i : Fin n) : Tape n :=
  let a := t.ports i true
  ⟨pushNeg t.plan a, fun j b => if j=i ∧ b=false then negPort a else liftNeg a (t.ports j b)⟩

def bank {n : Nat} (t : Tape n) : List (Fin n) → Tape n
  | [] => t
  | i::is => bank (negateAt t i) is

theorem bank_valid {n : Nat} (t : Tape n) (is : List (Fin n)) (w : Fin n → Bool) :
    (bank t is).plan.valid w=t.plan.valid w := by
  induction is generalizing t with
  | nil => rfl
  | cons i is ih => exact ih (negateAt t i)

@[simp] theorem negate_positive {n : Nat} (t : Tape n) (i j : Fin n) :
    ((negateAt t i).ports j true).evaluate=(t.ports j true).evaluate := by
  simp [negateAt,liftNeg,Port.lift]

@[simp] theorem negate_negative {n : Nat} (t : Tape n) (i j : Fin n) (w : Fin n → Bool) :
    ((negateAt t i).ports j false).evaluate w =
      if j=i then !(t.ports j true).evaluate w else (t.ports j false).evaluate w := by
  by_cases same : j=i
  · subst j; simp [negateAt,negPort]
  · simp [negateAt,same,liftNeg,Port.lift]

theorem bank_positive {n : Nat} (t : Tape n) (is : List (Fin n)) (i : Fin n) :
    ((bank t is).ports i true).evaluate=(t.ports i true).evaluate := by
  induction is generalizing t with
  | nil => rfl
  | cons j js ih => rw [bank,ih,negate_positive]

theorem bank_negative {n : Nat} (t : Tape n) (is : List (Fin n)) (i : Fin n) (w : Fin n → Bool) :
    ((bank t is).ports i false).evaluate w =
      if i∈is then !(t.ports i true).evaluate w else (t.ports i false).evaluate w := by
  induction is generalizing t with
  | nil => simp [bank]
  | cons j js ih =>
    rw [bank,ih,negate_positive,negate_negative]
    by_cases h : i∈js <;> by_cases q : i=j <;> simp [h,q]

def negativeIndices (p : CNF) : List (Fin p.n) :=
  (List.finRange p.n).filter (fun i => p.clauses.any (fun row => row.any (fun l => l.index==i && !l.positive)))

theorem negative_used (p : CNF) (row : List (Literal p.n)) (l : Literal p.n)
    (hr : row∈p.clauses) (hl : l∈row) (falseLit : l.positive=false) : l.index∈negativeIndices p := by
  refine List.mem_filter.mpr ⟨List.mem_finRange _,List.any_eq_true.mpr ⟨row,hr,?_⟩⟩
  exact List.any_eq_true.mpr ⟨l,hl,by simp [falseLit]⟩

def lookup {n : Nat} (t : Tape n) (l : Literal n) : Port t.plan := t.ports l.index l.positive

def hit {n : Nat} (t : Tape n) (w : Fin n → Bool) (row : List (Literal n)) : Bool :=
  row.any (fun l => (lookup t l).evaluate w)

def base (p : CNF) : Tape p.n := bank (initial p.n) (negativeIndices p)

theorem literal_value (p : CNF) (row : List (Literal p.n)) (l : Literal p.n) (w : Fin p.n → Bool)
    (hr : row∈p.clauses) (hl : l∈row) : (lookup (base p) l).evaluate w=l.eval w := by
  unfold lookup base
  cases pol : l.positive
  · rw [bank_negative,ite_eq_left (negative_used p row l hr hl pol)]
    cases b : w l.index <;> simp [Literal.eval,pol,b,initial,input]
  · rw [bank_positive]
    cases b : w l.index <;> simp [Literal.eval,pol,b,initial,input]

structure Last (n : Nat) where
  tape : Tape n
  result : Port tape.plan

def step {n : Nat} (t : Tape n) (a b : Port t.plan) : Last n :=
  ⟨⟨pushOr t.plan a b,fun i s => liftOr a b (t.ports i s)⟩,orPort a b⟩

def disjoin {n : Nat} (t : Tape n) (first : Port t.plan) : List (Literal n) → Last n
  | [] => ⟨t,first⟩
  | l::ls =>
    let staged := step t first (lookup t l)
    disjoin staged.tape staged.result ls

theorem disjoin_spec {n : Nat} (t : Tape n) (first : Port t.plan) (row : List (Literal n)) (w : Fin n → Bool) :
    let done := disjoin t first row
    done.tape.plan.valid w=t.plan.valid w ∧
      (∀ l,(lookup done.tape l).evaluate w=(lookup t l).evaluate w) ∧
      done.result.evaluate w=(first.evaluate w || hit t w row) := by
  induction row generalizing t with
  | nil => simp [disjoin,hit]
  | cons l ls ih =>
    let mid := step t first (lookup t l)
    have q := ih mid.tape mid.result
    have v : mid.tape.plan.valid w=t.plan.valid w := rfl
    have same (x : Literal n) : (lookup mid.tape x).evaluate w=(lookup t x).evaluate w := rfl
    have sameRow : hit mid.tape w ls=hit t w ls := rfl
    have s : mid.result.evaluate w=(first.evaluate w || (lookup t l).evaluate w) := rfl
    exact ⟨q.1.trans v,fun x => (q.2.1 x).trans (same x),by
      rw [disjoin]
      change (disjoin mid.tape mid.result ls).result.evaluate w=_
      rw [q.2.2,s,sameRow]
      simp only [hit,List.any_cons,Bool.or_assoc]⟩

def finish {n : Nat} (t : Tape n) : List (Literal n) → Tape n
  | [] => t
  | l::ls =>
    let q := disjoin t (lookup t l) ls
    ⟨assertTrue q.tape.plan q.result,fun i b => (q.tape.ports i b).keep⟩

theorem finish_spec {n : Nat} (t : Tape n) (row : List (Literal n)) (w : Fin n → Bool) (nonempty : row≠[]) :
    (finish t row).plan.valid w=(t.plan.valid w && hit t w row) ∧
      ∀ l,(lookup (finish t row) l).evaluate w=(lookup t l).evaluate w := by
  cases row with
  | nil => contradiction
  | cons l ls =>
    let q := disjoin t (lookup t l) ls
    have h := disjoin_spec t (lookup t l) ls w
    refine ⟨?_,h.2.1⟩
    change (q.tape.plan.valid w && q.result.evaluate w)=_
    rw [h.1,h.2.2]
    rfl

def emit {n : Nat} (t : Tape n) : List (List (Literal n)) → Tape n
  | [] => t
  | row::rest => emit (finish t row) rest

theorem emit_valid {n : Nat} (t : Tape n) (rows : List (List (Literal n))) (w : Fin n → Bool)
    (noEmpty : []∉rows) :
    (emit t rows).plan.valid w=(t.plan.valid w && rows.all (hit t w)) := by
  induction rows generalizing t with
  | nil => simp [emit]
  | cons r rs ih =>
    have head : r≠[] := by intro eq; exact noEmpty (eq ▸ List.mem_cons_self)
    have tail : []∉rs := fun h => noEmpty (List.mem_cons_of_mem _ h)
    have built := finish_spec t r w head
    rw [emit,ih _ tail,built.1,List.all_cons,Bool.and_assoc]
    have same : hit (finish t r) w=hit t w := by
      funext row
      exact congrArg row.any (funext built.2)
    rw [same]

def plan (p : CNF) : Plan p.n := (emit (base p) p.clauses).plan

theorem valid (p : CNF) (noEmpty : []∉p.clauses) (w : Fin p.n → Bool) :
    p.Satisfied w ↔ (plan p).valid w=true := by
  unfold plan
  rw [emit_valid _ _ _ noEmpty]
  have first : (base p).plan.valid w=true := bank_valid _ _ _
  rw [first,Bool.true_and,PalomarBridge.satisfied_iff_all,List.all_eq_true,List.all_eq_true]
  refine forall_congr' (fun row => ?_)
  apply forall_congr' fun hr => ?_
  change row.any (fun l => l.eval w)=true ↔ hit (base p) w row=true
  rw [hit,List.any_eq_true,List.any_eq_true]
  exact exists_congr (fun l => and_congr_right (fun hl => by rw [literal_value p row l w hr hl]))

end NPFormal.PaletteTape
