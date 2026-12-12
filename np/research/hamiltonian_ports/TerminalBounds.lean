import TerminalSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TerminalPort
open ClauseFrontier SatCycleSuffixSizes
open ExactOneSizes (sourceGates nonunit)

def better (x y : Size) := x.1≤y.1 ∧ x.2≤y.2

theorem better.trans {x y z : Size} (a : better x y) (b : better y z) : better x z :=
  ⟨Nat.le_trans a.1 b.1,Nat.le_trans a.2 b.2⟩

theorem reject (f : CNF) : ExactOneEmission.bad f=true ↔ []∈f.clauses := by
  change f.clauses.any List.isEmpty=true ↔ _
  simp only [List.any_eq_true,List.isEmpty_iff]
  exact ⟨fun ⟨_,h,e⟩ => e ▸ h,fun h => ⟨[],h,rfl⟩⟩

theorem covered_empty {n : Nat} {xs ys : Tape n} (covered : covers xs ys) (h : []∈ys) : []∈xs := by
  obtain ⟨r,hr,sub⟩ := covered [] h
  cases r with
  | nil => exact hr
  | cons a t => exact (List.not_mem_nil (sub List.mem_cons_self)).elim

theorem raw_empty (p : CNF) (h : []∈p.clauses) : []∈rows p := by
  apply covered_empty (attained p).2
  exact (LocalTupleClauses.normalized_member p []).mpr
    ⟨[],h,rfl,by simp [LocalTupleClauses.clause]⟩

theorem critical_empty (p : CNF) (ys : Tape p.n) (point : Row p.n → Fin p.n → Bool)
    (crit : Critical (rows p) point)
    (same : ∀ w, p.Satisfied w ↔ ∀ q∈ys, MaxSatBridge.hit w q=true)
    (empty : []∈ys) : []∈rows p := by
  have no (w : Fin p.n → Bool) (sat : ∀ q∈rows p, MaxSatBridge.hit w q=true) : False := by
    have accepted := (MaxSatBridge.all_hits (output p) w).mpr sat
    exact Bool.noConfusion ((same w).mp ((agree p w).mpr accepted) [] empty)
  by_cases none : rows p=[]
  · exact (no (fun _ => false) (by simp [none])).elim
  obtain ⟨r,rs,eq⟩ := List.exists_cons_of_ne_nil none
  have mem : r∈rows p := eq ▸ List.mem_cons_self
  cases r with
  | nil => exact mem
  | cons l _ => exact (no _ ((crit _ mem).2.2 l List.mem_cons_self)).elim

/-- Only arities and the declared dimension enter the cost of the port layout.
    A competitor can reorder variables and append unused independent bits. -/
structure Shape {n : Nat} (xs : Tape n) (extra : Nat) (f : CNF) : Prop where
  vars : f.n=n+extra
  lengths : f.clauses.map List.length=xs.map List.length

theorem Shape.bad {n e : Nat} {xs : Tape n} {f : CNF} (h : Shape xs e f) :
    ExactOneEmission.bad f=true ↔ []∈xs := by
  have z {k : Nat} (ys : Tape k) : 0∈ys.map List.length ↔ []∈ys := by
    simp [List.mem_map]
  rw [reject,← z f.clauses,h.lengths,z]

theorem Shape.charge_eq {n e : Nat} {xs : Tape n} {f : CNF} (h : Shape xs e f)
    (c : Nat → Nat) : charge c f.clauses=charge c xs := by
  simpa only [charge,List.map_map,Function.comp_def] using congrArg (fun ls => (ls.map c).sum) h.lengths

theorem shape_reduced (p : CNF) (strict : Bool) :
    Shape (rows p) strict.toNat (ClauseMaxSat.emit (output p) strict) := by
  cases strict with
  | false => exact ⟨rfl,rfl⟩
  | true => exact ⟨rfl,ClauseMaxSat.tag_lengths (output p)⟩

theorem nonunit_eq {n : Nat} (xs : Tape n) :
    nonunit xs=charge (fun w => if 2≤w then 1 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    by_cases w : 2≤r.length <;> simp [nonunit,charge,w] at * <;> omega

structure Fits (f g : CNF) : Prop where
  bad : ExactOneEmission.bad g=true → ExactOneEmission.bad f=true
  n : f.n≤g.n
  count : f.clauses.length≤g.clauses.length
  mass : SatPortSizes.literals f≤SatPortSizes.literals g
  vars : TerminalPort.vars f≤TerminalPort.vars g
  triples : TerminalPort.triples f≤TerminalPort.triples g

theorem comparison (p : CNF) (ys : Tape p.n)
    (small : Smaller (rows p) ys) (empty : []∈ys → []∈rows p)
    (strict : Bool) (extra : Nat) (legal : strict=true → 1<2^extra)
    (g : CNF) (h : Shape ys extra g) : Fits (ClauseMaxSat.emit (output p) strict) g := by
  let f := ClauseMaxSat.emit (output p) strict
  have best : Shape (rows p) strict.toNat f := shape_reduced p strict
  have n : f.n≤g.n := by
    rw [best.vars,h.vars]
    apply Nat.add_le_add_left
    cases strict with
    | false => exact Nat.zero_le _
    | true =>
      have nz := legal rfl
      cases extra with
      | zero => simp at nz
      | succ e => exact Nat.succ_pos _
  have count : f.clauses.length≤g.clauses.length := by
    have a := congrArg List.length best.lengths
    have b := congrArg List.length h.lengths
    simp only [List.length_map] at a b
    rw [a,b]
    exact small.count
  have mono (c : Nat → Nat) (hc : ∀ i j,i≤j → c i≤c j) : charge c f.clauses≤charge c g.clauses := by
    rw [best.charge_eq,h.charge_eq]
    exact small.charges c hc
  have u : nonunit f.clauses≤nonunit g.clauses := by
    rw [nonunit_eq,nonunit_eq]
    apply mono
    intro i j ij
    split <;> split <;> omega
  have gates : sourceGates true f≤sourceGates true g := mono (fun w => w-2) (by intros; omega)
  refine ⟨fun bad => best.bad.mpr (empty (h.bad.mp bad)),n,count,?_,?_,?_⟩
  · exact mono id (fun _ _ h => h)
  · exact Nat.add_le_add (Nat.add_le_add n (Nat.mul_le_mul_left 4 gates)) u
  · exact Nat.add_le_add count (Nat.mul_le_mul_left 3 gates)

theorem local_minimum (p : CNF) (ys : Tape p.n)
    (a : covers (LocalTupleClauses.clauses p) ys) (b : covers ys (LocalTupleClauses.clauses p))
    (strict : Bool) (extra : Nat) (legal : strict=true → 1<2^extra)
    (g : CNF) (h : Shape ys extra g) : Fits (ClauseMaxSat.emit (output p) strict) g :=
  comparison p ys (ClauseFrontier.local_minimum p ys a b)
    (fun z => covered_empty (attained p).2 (covered_empty a z)) strict extra legal g h

theorem semantic_minimum (p : CNF) (ys : Tape p.n) (point : Row p.n → Fin p.n → Bool)
    (crit : Critical (rows p) point)
    (same : ∀ w, p.Satisfied w ↔ ∀ q∈ys, MaxSatBridge.hit w q=true)
    (strict : Bool) (extra : Nat) (legal : strict=true → 1<2^extra)
    (g : CNF) (h : Shape ys extra g) : Fits (ClauseMaxSat.emit (output p) strict) g :=
  comparison p ys (ClauseFrontier.semantic_minimum p ys point crit same)
    (critical_empty p ys point crit same) strict extra legal g h

theorem raw_minimum (p : CNF) (strict : Bool) :
    Fits (ClauseMaxSat.emit (output p) strict) (ClauseMaxSat.emit p strict) := by
  apply comparison p p.clauses (raw_dominance p) (raw_empty p) strict strict.toNat
  · intro yes; subst strict; decide
  · cases strict with
    | false => exact ⟨rfl,rfl⟩
    | true => exact ⟨rfl,ClauseMaxSat.tag_lengths p⟩

/-- Optional slots use fewer resources even than the short mandatory terminal.
    Only the mandatory construction gives the exact and strict count contracts. -/
theorem optional_le (f : CNF) :
    better (core .optional f) (core .terminal f) := by
  have bound : SatPortSizes.literals f ≤
      f.clauses.length + ExactOneSizes.nonunit f.clauses + sourceGates true f := by
    simp only [SatPortSizes.literals,ExactOneSizes.nonunit,sourceGates,ite_true]
    generalize f.clauses = xs
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      by_cases h : 2≤x.length <;> simp [h] <;> omega
  have u := List.length_filter_le (fun c : List (Literal f.n) => decide (2≤c.length)) f.clauses
  change nonunit f.clauses≤f.clauses.length at u
  simp only [better,core,vars,triples]
  constructor <;> omega

theorem core_optimum (f g : CNF) (h : Fits f g)
    (a b : Plan) (left : a≠.pinned) (right : b=.optional → a=.optional) :
    better (core a f) (core b g) := by
  obtain ⟨_,n,m,mass,v,t⟩ := h
  have opt : better (core .optional f) (core .optional g) := by
    simp only [better,core]; constructor <;> omega
  have term : better (core .terminal f) (core .terminal g) := by
    simp only [better,core]; constructor <;> omega
  have ref : better (core .terminal g) (core .pinned g) := by
    have saved := terminal_saves g
    unfold better
    constructor <;> omega
  cases b with
  | optional => rw [right rfl]; exact opt
  | terminal =>
    cases a with
    | optional => exact opt.trans (optional_le g)
    | terminal => exact term
    | pinned => exact (left rfl).elim
  | pinned =>
    cases a with
    | optional => exact opt.trans ((optional_le g).trans ref)
    | terminal => exact term.trans ref
    | pinned => exact (left rfl).elim

theorem cycle_optimum (f g : CNF) (h : Fits f g)
    (a b : Plan) (left : a≠.pinned) (right : b=.optional → a=.optional) :
    better (size a f) (size b g) ∧ better (undirectedSize a f) (undirectedSize b g) := by
  by_cases bf : ExactOneEmission.bad f=true
  · simp [size,undirectedSize,bf,better]
  have ok := Bool.eq_false_iff.mpr (fun bad => bf (h.bad bad))
  have small := core_optimum f g h a b left right
  have n := h.n
  have high (positive : 0<g.n) : 2≤(core b g).1 ∧ 2≤(core b g).2 := by
    cases b <;> simp only [core,vars] <;> constructor <;> omega
  simp only [size,undirectedSize,bf,ok,Bool.false_eq_true,ite_false]
  by_cases zero : g.n=0
  · have eq : f.n=0 := by omega
    simp [zero,eq,better]
  · have positive := high (by omega)
    unfold better at small
    by_cases z : f.n=0 <;> simp [better,z,zero] <;> omega

theorem triple_optimum (f g : CNF) (h : Fits f g) (compact : Bool) :
    let a := ExactOneEmission.output true f
    let b := ExactOneEmission.output compact g
    better (a.n,a.tape.length) (b.n,b.tape.length) := by
  have small : better ((ExactOneEmission.output true f).n,(ExactOneEmission.output true f).tape.length)
      ((ExactOneEmission.output true g).n,(ExactOneEmission.output true g).tape.length) := by
    have formula (p : CNF) :
        ((ExactOneEmission.output true p).n,(ExactOneEmission.output true p).tape.length)=
        if ExactOneEmission.bad p then (1,1) else (vars p,triples p) := by
      have sizes := ExactOneSizes.output_parameters true p
      simp only [ExactOneSizes.parameters,ExactOneSizes.headerCount,ExactOneEmission.anchored,
        Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,ite_true,Nat.mul_zero,Nat.add_zero,
        Nat.zero_add] at sizes
      cases bad : ExactOneEmission.bad p <;> simp [bad,vars,triples] at sizes ⊢ <;> exact ⟨sizes.1,sizes.2.1⟩
    rw [formula,formula]
    cases bg : ExactOneEmission.bad g with
    | true => simp [h.bad bg,better]
    | false =>
      cases bf : ExactOneEmission.bad f with
      | false => exact ⟨h.vars,h.triples⟩
      | true =>
        have m := List.length_pos_of_mem ((reject f).mp bf)
        have count := h.count
        have nz : 0<g.n := by
          by_cases z : g.n=0
          · rw [SatPorts.good_zero_clauses g bg z] at count
            simp only [List.length_nil] at count
            omega
          · omega
        simp only [better,Bool.false_eq_true,ite_false,ite_true,vars,triples]
        constructor <;> omega
  cases compact with
  | true => exact small
  | false =>
    apply small.trans
    cases bg : ExactOneEmission.bad g with
    | false =>
      have saves := ExactOneSizes.compact_saves g bg
      simp only [ExactOneSizes.parameters] at saves
      unfold better
      dsimp only
      constructor <;> omega
    | true =>
      have no : ¬ExactOneEmission.bad g=false := by simp [bg]
      have fail (c : Bool) : ExactOneEmission.output c g=ExactOneEmission.failed := dite_eq_right no
      rw [fail true, fail false]
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩

end NPFormal.TerminalPort
