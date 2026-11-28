import NPFormal.GraphMap.BinaryPlanCompiler
import NPFormal.CSP.MatchSupportCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BinaryPlanSizes
open GadgetSubstitution GuardedPrograms FunctionalBlocks
open BinaryPlanRows (Job)
open MatchSupportCosts (cap split)
open GraphMapRelations
open GraphMapData (Instance)

structure Shape where
  helpers : Nat
  clauses : Nat
  occurrences : Nat
  width : Nat

def add (a b : Shape) : Shape :=
  ⟨a.helpers+b.helpers,a.clauses+b.clauses,a.occurrences+b.occurrences,max a.width b.width⟩

def cost {V : Type} (widthThree : Bool) : Job V → Shape
  | .clause row =>
    let d := row.length
    let s := split widthThree d
    ⟨s,1+3*s,d+6*s,cap widthThree d⟩
  | .matchRows rows =>
    let d := (rows.headD []).length
    let q := rows.length
    let totals := BinaryPlanRows.supportCost widthThree d q
    ⟨totals.helpers,totals.rows,totals.occurrences,if rows.isEmpty then 0 else cap widthThree (max (d+1) q)⟩

def uniform {V : Type} : Job V → Prop
  | .clause _ => True
  | .matchRows rows => ∀ row∈rows,row.length=(rows.headD []).length

def total {V : Type} (widthThree : Bool) (jobs : List (Job V)) : Shape :=
  jobs.foldr (fun job sum => add (cost widthThree job) sum) ⟨0,0,0,0⟩

theorem map_cost {V W : Type} (rename : Signed V → Signed W) (widthThree : Bool) (job : Job V) :
    cost widthThree (BinaryPlanRows.map rename job)=cost widthThree job := by
  cases job with
  | clause row => simp [BinaryPlanRows.map,cost]
  | matchRows rows => cases rows <;> simp [BinaryPlanRows.map,cost]

theorem map_uniform {V W : Type} (rename : Signed V → Signed W) (job : Job V) (good : uniform job) :
    uniform (BinaryPlanRows.map rename job) := by
  cases job with
  | clause row => trivial
  | matchRows rows =>
    intro v found
    obtain ⟨src,hit,rfl⟩ := List.mem_map.mp found
    have length : src.length=(rows.headD []).length := good src hit
    cases rows with
    | nil => simp at hit
    | cons row tail => simpa [BinaryPlanRows.map] using length

theorem total_map {V W : Type} (rename : Signed V → Signed W) (widthThree : Bool) (jobs : List (Job V)) :
    total widthThree (jobs.map (BinaryPlanRows.map rename))=total widthThree jobs := by
  induction jobs with
  | nil => rfl
  | cons job tail ih =>
    change add (cost widthThree (BinaryPlanRows.map rename job)) (total widthThree (tail.map _))=_
    rw [map_cost,ih]
    rfl

theorem emit_shape {n : Nat} (widthThree : Bool) (job : Job (Fin n)) (valid : uniform job) :
    let r := BinaryPlanCompiler.emit widthThree job
    let c := cost widthThree job
    r.dimension=n+c.helpers ∧ (rows r.script).length=c.clauses ∧
      ((rows r.script).map List.length).sum=c.occurrences ∧ ClauseCosts.width (rows r.script)=c.width := by
  cases job with
  | clause row =>
    refine ⟨(PrefixClauses.emit_parameters widthThree row).1,
      (PrefixClauses.emit_parameters widthThree row).2.1,
      (PrefixClauses.emit_parameters widthThree row).2.2,
      PrefixClauses.emit_width widthThree row⟩
  | matchRows rows =>
    have spec := MatchSupportCosts.parameters widthThree (rows.headD []).length rows valid
    have h (d : Nat) : split widthThree (d+1)=(if widthThree then d-2 else 0) := by
      cases widthThree <;> simp [split] <;> omega
    dsimp only at spec
    rw [h] at spec
    simpa only [BinaryPlanCompiler.emit,cost,BinaryPlanRows.supportCost,split,Nat.add_assoc] using spec

theorem compile_shape {n : Nat} (widthThree : Bool) (jobs : List (Job (Fin n)))
    (valid : ∀ job∈jobs,uniform job) :
    let r := BinaryPlanCompiler.compile widthThree jobs
    let c := total widthThree jobs
    r.dimension=n+c.helpers ∧ (rows r.script).length=c.clauses ∧
      ((rows r.script).map List.length).sum=c.occurrences ∧ ClauseCosts.width (rows r.script)=c.width := by
  match jobs with
  | [] =>
    rw [BinaryPlanCompiler.compile]
    simp [total,rows,Program.rows,ClauseCosts.width]
  | job::tail =>
    let first := BinaryPlanCompiler.emit widthThree job
    let rest := BinaryPlanCompiler.lift (program first.script) tail
    let second := BinaryPlanCompiler.compile widthThree rest
    have left := emit_shape widthThree job (valid job List.mem_cons_self)
    have usingValid : ∀ new∈rest,uniform new := by
      intro value found
      obtain ⟨old,member,rfl⟩ := List.mem_map.mp found
      exact map_uniform _ old (valid old (List.mem_cons_of_mem _ member))
    have right := compile_shape widthThree rest usingValid
    have combine := concat_parameters first.script second.script
    have width := concat_width first.script second.script
    have same : total widthThree rest=total widthThree tail := total_map _ _ _
    dsimp only at left right
    rw [same] at right
    rw [BinaryPlanCompiler.compile]
    change second.dimension=n+(add (cost widthThree job) (total widthThree tail)).helpers ∧
      (rows (concat first.script second.script)).length=(add (cost widthThree job) (total widthThree tail)).clauses ∧
      ((rows (concat first.script second.script)).map List.length).sum=(add (cost widthThree job)
        (total widthThree tail)).occurrences ∧ ClauseCosts.width (rows (concat first.script second.script))=
        (add (cost widthThree job) (total widthThree tail)).width
    refine ⟨right.1.trans (by rw [left.1];simp [add,Nat.add_assoc]),
      combine.1.trans (by rw [left.2.1,right.2.1];rfl),
      combine.2.trans (by rw [left.2.2.1,right.2.2.1];rfl),
      width.trans (by rw [left.2.2.2,right.2.2.2];rfl)⟩
termination_by jobs.length
decreasing_by simp_all [rest,BinaryPlanCompiler.lift]

theorem difference_width (p : Instance) (v : Fin p.sources) (a : Fin p.targets) :
    (BinaryGraphWords.difference p v a).length=BinaryGraphWords.bits p.targets := by
  simp [BinaryGraphWords.difference]

theorem mismatch_width (p : Instance) (e : GraphMapTables.PairAt p)
    (ab : Fin p.targets × Fin p.targets) :
    (BinaryGraphWords.mismatch e ab).length=2*BinaryGraphWords.bits p.targets := by
  simp [BinaryGraphWords.mismatch,difference_width,Nat.two_mul]

theorem cell_uniform (widthThree prefer : Bool) (mode : Mode) (p : Instance)
    (e : GraphMapTables.PairAt p) : ∀ job∈BinaryPlanRows.cell widthThree prefer mode p e,uniform job := by
  intro job found
  unfold BinaryPlanRows.cell at found
  dsimp only at found
  split at found
  · simp at found
  · split at found
    · obtain rfl := List.mem_singleton.mp found
      let pool := (GraphMapOneHot.pairs p).filter (fun ab => GraphMapTables.test mode p e ab.1 ab.2)
      change ∀ row ∈ pool.map (BinaryGraphWords.mismatch e),
        row.length=((pool.map (BinaryGraphWords.mismatch e)).headD []).length
      cases pool with
      | nil => simp
      | cons x rest =>
        intro row chosen
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp chosen
        simp [mismatch_width]
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp found
      trivial

theorem jobs_uniform (widthThree prefer : Bool) (mode : Mode) (p : Instance) :
    ∀ job∈BinaryPlanRows.jobs widthThree prefer mode p,uniform job := by
  intro job found
  rcases List.mem_append.mp found with dom|rel
  · obtain ⟨row,_,rfl⟩ := List.mem_map.mp dom
    trivial
  · obtain ⟨e,_,found⟩ := List.mem_flatMap.mp rel
    exact cell_uniform widthThree prefer mode p e job found

theorem live_vector (widthThree prefer : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets) :
    let sizes := total widthThree (BinaryPlanRows.jobs widthThree prefer mode p)
    SubsetCardinality.destinationParameters (BinaryPlanCompiler.live widthThree prefer mode p positive).formula=
      (p.sources*BinaryGraphWords.bits p.targets+sizes.helpers,sizes.clauses,sizes.occurrences,sizes.width) := by
  let jobs := BinaryPlanCompiler.layout widthThree prefer mode p
  have ready : ∀ job∈jobs,uniform job := by
    intro job found
    obtain ⟨source,member,rfl⟩ := List.mem_map.mp found
    exact map_uniform _ _ (jobs_uniform widthThree prefer mode p source member)
  have spec := compile_shape widthThree jobs ready
  have same : total widthThree jobs=total widthThree (BinaryPlanRows.jobs widthThree prefer mode p) :=
    total_map _ _ _
  dsimp only at spec
  rw [same] at spec
  change SubsetCardinality.destinationParameters
    (FiniteCNF.formula (BinaryPlanCompiler.compile widthThree jobs).dimension
      (rows (BinaryPlanCompiler.compile widthThree jobs).script))=_
  rw [SubsetCardinality.formula_parameters]
  exact Prod.ext spec.1 (Prod.ext spec.2.1 (Prod.ext spec.2.2.1 spec.2.2.2))

theorem parameters (widthThree prefer : Bool) (mode : Mode) (p : Instance) :
    let h := p.targets
    let n := p.sources
    let c := total widthThree (BinaryPlanRows.jobs widthThree prefer mode p)
    SubsetCardinality.destinationParameters ((BinaryPlanCompiler.reduction widthThree prefer mode).map p)=
      if n=0 then (0,0,0,0)
      else if h=0 then (0,1,0,0)
      else if GraphMapOneHotReduction.exceeds mode p then (0,1,0,0)
      else if h=1 then if GraphMapOneHotReduction.edgeFree p then (0,0,0,0) else (0,1,0,0)
      else if GraphMapOneHotReduction.hasEmptyRelation mode p then (0,1,0,0)
      else (n*BinaryGraphWords.bits h+c.helpers,c.clauses,c.occurrences,c.width) := by
  by_cases zero : p.sources=0
  · simp [BinaryPlanCompiler.reduction,GraphMapOneHotReduction.compileWith,zero]
    rfl
  by_cases empty : p.targets=0
  · simp [BinaryPlanCompiler.reduction,GraphMapOneHotReduction.compileWith,zero,empty]
    rfl
  by_cases over : GraphMapOneHotReduction.exceeds mode p
  · simp [BinaryPlanCompiler.reduction,GraphMapOneHotReduction.compileWith,zero,empty,over]
    rfl
  by_cases one : p.targets=1
  · by_cases free : GraphMapOneHotReduction.edgeFree p=true <;>
      simp [BinaryPlanCompiler.reduction,GraphMapOneHotReduction.compileWith,zero,empty,over,one,free] <;> rfl
  by_cases bad : GraphMapOneHotReduction.hasEmptyRelation mode p=true
  · simp [BinaryPlanCompiler.reduction,GraphMapOneHotReduction.compileWith,zero,empty,over,one,bad]
    rfl
  · simpa [BinaryPlanCompiler.reduction,GraphMapOneHotReduction.compileWith,zero,empty,over,one,bad] using
      live_vector widthThree prefer mode p (Nat.pos_of_ne_zero empty)

def pairShape (widthThree prefer : Bool) (d f q : Nat) : Shape :=
  if f=0 then ⟨0,0,0,0⟩
  else if BinaryPlanRows.useSupport widthThree prefer d f q then
    let c := BinaryPlanRows.supportCost widthThree d q
    ⟨c.helpers,c.rows,c.occurrences,if q=0 then 0 else cap widthThree (max (d+1) q)⟩
  else
    let c := BinaryPlanRows.forbiddenCost widthThree d f
    ⟨c.helpers,c.rows,c.occurrences,cap widthThree d⟩

theorem local_vector (widthThree prefer : Bool) (mode : Mode) (p : Instance) (e : GraphMapTables.PairAt p) :
    let q := (GraphMapTables.tuples mode p e).length
    let f := p.targets*p.targets-q
    total widthThree (BinaryPlanRows.cell widthThree prefer mode p e)=
      pairShape widthThree prefer (2*BinaryGraphWords.bits p.targets) f q := by
  let pool := (GraphMapOneHot.pairs p).filter (fun ab => GraphMapTables.test mode p e ab.1 ab.2)
  let banned := GraphMapOneHot.rejected mode p e
  let d := 2*BinaryGraphWords.bits p.targets
  have f : banned.length=p.targets*p.targets-(GraphMapTables.tuples mode p e).length :=
    GraphMapOneHotCosts.rejected_count mode p e
  have q : pool.length=(GraphMapTables.tuples mode p e).length :=
    GraphMapOneHotCosts.accepted_count mode p e
  change total widthThree (if banned.isEmpty then [] else if
    BinaryPlanRows.useSupport widthThree prefer d banned.length pool.length then
      [.matchRows (pool.map (BinaryGraphWords.mismatch e))]
    else banned.map (fun ab => .clause (BinaryGraphWords.mismatch e ab)))=
      pairShape widthThree prefer d _ _
  rw [← f,← q]
  have same : banned.isEmpty=true ↔ banned.length=0 :=
    List.isEmpty_iff.trans List.length_eq_zero_iff.symm
  by_cases empty : banned.length=0
  · have none := same.mpr empty
    simp [none,pairShape,empty,total]
  · have present : banned.isEmpty=false := Bool.eq_false_iff.mpr (fun h => empty (same.mp h))
    simp only [present,Bool.false_eq_true,ite_false,pairShape,empty]
    split
    · cases pool with
      | nil => simp [total,add,cost,BinaryPlanRows.supportCost]
      | cons x xs =>
        simp [total,add,cost,mismatch_width,d,Nat.max_zero]
    · have shape (xs : List (Fin p.targets × Fin p.targets)) :
          total widthThree (xs.map (fun ab => .clause (BinaryGraphWords.mismatch e ab)))=
            (⟨xs.length*split widthThree d,xs.length*(1+3*split widthThree d),
              xs.length*(d+6*split widthThree d),if xs=[] then 0 else cap widthThree d⟩ : Shape) := by
        induction xs with
        | nil => simp [total]
        | cons x xs ih =>
          change add (cost widthThree (.clause (BinaryGraphWords.mismatch e x)))
            (total widthThree (xs.map (fun ab => .clause (BinaryGraphWords.mismatch e ab))))=_
          rw [ih]
          cases xs <;> simp [cost,add,mismatch_width,d,Nat.add_mul,Nat.add_comm]
      rw [shape]
      have live : banned≠[] := fun h => empty (List.length_eq_zero_iff.mpr h)
      simp [live,BinaryPlanRows.forbiddenCost,split]

def boundShape (widthThree : Bool) (h : Nat) : Shape :=
  (UnsignedBoundClauses.lengths (BinaryGraphWords.bits h)
    (TemplateBridge.world (BinaryGraphWords.bits h) (h-1))).foldr
      (fun d rest => add ⟨split widthThree d,1+3*split widthThree d,
        d+6*split widthThree d,cap widthThree d⟩ rest) ⟨0,0,0,0⟩

def repeatShape (n : Nat) (s : Shape) : Shape :=
  ⟨n*s.helpers,n*s.clauses,n*s.occurrences,if n=0 then 0 else s.width⟩

theorem add_assoc (a b c : Shape) : add (add a b) c=add a (add b c) := by
  cases a; cases b; cases c
  simp [add,Nat.add_assoc,Nat.max_assoc]

theorem total_append {V : Type} (widthThree : Bool) (a b : List (Job V)) :
    total widthThree (a++b)=add (total widthThree a) (total widthThree b) := by
  induction a with
  | nil => simp [total,add]
  | cons head tail ih =>
    change add (cost widthThree head) (total widthThree (tail++b))=
      add (add (cost widthThree head) (total widthThree tail)) (total widthThree b)
    rw [ih,add_assoc]

theorem total_flatMap {U V : Type} (widthThree : Bool) (xs : List U) (f : U → List (Job V)) :
    total widthThree (xs.flatMap f)=(xs.map (fun a => total widthThree (f a))).foldr add ⟨0,0,0,0⟩ := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp only [List.flatMap_cons,total_append,ih,List.map_cons,List.foldr_cons]

theorem block_vector (widthThree : Bool) (p : Instance) (v : Fin p.sources) :
    total widthThree ((BinaryGraphWords.blockRows p v).map Job.clause)=boundShape widthThree p.targets := by
  let r := BinaryGraphWords.blockRows p v
  have aux {V : Type} (xs : Formula V) :
      total widthThree (xs.map Job.clause)=(xs.map List.length).foldr
        (fun d rest => add ⟨split widthThree d,1+3*split widthThree d,
          d+6*split widthThree d,cap widthThree d⟩ rest) ⟨0,0,0,0⟩ := by
    induction xs with
    | nil => rfl
    | cons row tail ih =>
      change add (cost widthThree (.clause row)) (total widthThree (tail.map Job.clause))=add
        ⟨split widthThree row.length,1+3*split widthThree row.length,
          row.length+6*split widthThree row.length,cap widthThree row.length⟩ _
      rw [ih]
      rfl
  rw [aux]
  have lengths : r.map List.length=
      UnsignedBoundClauses.lengths (BinaryGraphWords.bits p.targets)
        (TemplateBridge.world (BinaryGraphWords.bits p.targets) (p.targets-1)) :=
    (substitution_sizes _ _).2.trans (UnsignedBoundClauses.row_lengths _ _)
  change (r.map List.length).foldr _ _=_
  rw [lengths]
  rfl

def relationShape (widthThree prefer : Bool) (mode : Mode) (p : Instance) : Shape :=
  ((GraphMapTables.selected mode p).map (fun e =>
    let q := (GraphMapTables.tuples mode p e).length
    pairShape widthThree prefer (2*BinaryGraphWords.bits p.targets) (p.targets*p.targets-q) q)).foldr
    add ⟨0,0,0,0⟩

theorem source_vector (widthThree prefer : Bool) (mode : Mode) (p : Instance) :
    total widthThree (BinaryPlanRows.jobs widthThree prefer mode p)=
      add (repeatShape p.sources (boundShape widthThree p.targets))
        (relationShape widthThree prefer mode p) := by
  rw [BinaryPlanRows.jobs,total_append,total_flatMap,relationShape]
  simp only [local_vector]
  rw [BinaryGraphWords.domainRows,List.map_flatMap,total_flatMap]
  simp only [block_vector,List.map_const',List.length_finRange]
  have combine (n : Nat) (s : Shape) :
      (List.replicate n s).foldr add ⟨0,0,0,0⟩=repeatShape n s := by
    induction n with
    | zero => simp [repeatShape]
    | succ n ih =>
      rw [List.replicate_succ,List.foldr_cons,ih]
      by_cases empty : n=0 <;>
        simp [add,repeatShape,empty,Nat.add_mul,Nat.add_comm]
  rw [combine]


end NPFormal.BinaryPlanSizes
