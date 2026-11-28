import Std
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionBoundedSearch

/-- One work item may emit a row and schedule children ahead of its siblings. -/
structure Step (Job Row : Type) where
  children : List Job
  hit : Option Row

def scan {Job Row : Type} (expand : Job → Step Job Row) : Nat → List Job → Option (List Row)
  | _, [] => some []
  | 0, _::_ => none
  | fuel+1, job::rest =>
    let now := expand job
    (scan expand fuel (now.children++rest)).map (fun rows => now.hit.toList++rows)

inductive Finished {Job Row : Type} (expand : Job → Step Job Row) : List Job → Nat → List Row → Prop
  | empty : Finished expand [] 0 []
  | step {job : Job} {rest : List Job} {ticks : Nat} {rows : List Row} :
      Finished expand ((expand job).children++rest) ticks rows →
      Finished expand (job::rest) (ticks+1) ((expand job).hit.toList++rows)

theorem scan_spec {Job Row : Type} (expand : Job → Step Job Row)
    {fuel : Nat} {jobs : List Job} {rows : List Row} :
    scan expand fuel jobs=some rows ↔ ∃ ticks≤fuel,Finished expand jobs ticks rows := by
  constructor
  · induction fuel generalizing jobs rows with
    | zero =>
      cases jobs with
      | nil =>
        intro yes
        have same : []=rows := Option.some.inj yes
        subst rows
        exact ⟨0,Nat.le_refl _,Finished.empty⟩
      | cons job rest => simp [scan]
    | succ fuel ih =>
      cases jobs with
      | nil =>
        intro yes
        have same : []=rows := Option.some.inj yes
        subst rows
        exact ⟨0,Nat.zero_le _,Finished.empty⟩
      | cons job rest =>
        intro yes
        rw [scan] at yes
        cases later : scan expand fuel ((expand job).children++rest) with
        | none => simp [later] at yes
        | some more =>
          have same : (expand job).hit.toList++more=rows := by simpa [later] using yes
          subst rows
          obtain ⟨ticks,within,complete⟩ := ih later
          exact ⟨ticks+1,Nat.succ_le_succ within,Finished.step complete⟩
  · rintro ⟨ticks,within,h⟩
    induction h generalizing fuel with
    | empty => cases fuel <;> rfl
    | @step job rest ticks rows complete ih =>
      cases fuel with
      | zero => omega
      | succ left => rw [scan,ih (Nat.le_of_succ_le_succ within)]; rfl

theorem finish_unique {Job Row : Type} {expand : Job → Step Job Row}
    {jobs : List Job} {a : Nat} {x : List Row} (first : Finished expand jobs a x)
    {b : Nat} {y : List Row} (second : Finished expand jobs b y) : a=b ∧ x=y := by
  induction first generalizing b y with
  | empty => cases second; exact ⟨rfl,rfl⟩
  | @step job rest ticks rows more ih =>
    cases second with
    | step next =>
      obtain ⟨count,tape⟩ := ih next
      exact ⟨congrArg (·+1) count,congrArg ((expand job).hit.toList++·) tape⟩

theorem hit_count_bound {Job Row : Type} {expand : Job → Step Job Row} {jobs : List Job}
    {ticks : Nat} {rows : List Row} (complete : Finished expand jobs ticks rows) : rows.length≤ticks := by
  induction complete with
  | empty => exact Nat.le_refl _
  | @step job rest ticks rows more ih =>
    have one : (expand job).hit.toList.length≤1 := by cases (expand job).hit <;> simp
    rw [List.length_append]
    omega

theorem exact_cutoff {Job Row : Type} {expand : Job → Step Job Row} {jobs : List Job} {ticks : Nat}
    {rows : List Row} (complete : Finished expand jobs ticks rows) (fuel : Nat) :
    scan expand fuel jobs=(if ticks≤fuel then some rows else none) := by
  by_cases fits : ticks≤fuel
  · simpa only [ite_eq_left fits] using (scan_spec expand).mpr ⟨ticks,fits,complete⟩
  · rw [ite_eq_right fits]
    cases replay : scan expand fuel jobs with
    | none => rfl
    | some found =>
      obtain ⟨later,bound,other⟩ := (scan_spec expand).mp replay
      have same := (finish_unique complete other).1
      exact (fits (same ▸ bound)).elim

inductive Emits {Job Row : Type} (expand : Job → Step Job Row) : Job → Row → Prop
  | here {job : Job} {row : Row} : row∈(expand job).hit.toList → Emits expand job row
  | descend {job child : Job} {row : Row} :
      child∈(expand job).children → Emits expand child row → Emits expand job row

theorem finish_coverage {Job Row : Type} {expand : Job → Step Job Row} {jobs : List Job}
    {ticks : Nat} {rows : List Row} (finished : Finished expand jobs ticks rows) (row : Row) :
    row∈rows ↔ ∃ job∈jobs,Emits expand job row := by
  induction finished with
  | empty => simp
  | @step job rest ticks rows more ih =>
    rw [List.mem_append,ih]
    constructor
    · rintro (hit | ⟨one,member,emits⟩)
      · exact ⟨job,List.mem_cons_self,Emits.here hit⟩
      · rcases List.mem_append.mp member with child | later
        · exact ⟨job,List.mem_cons_self,Emits.descend child emits⟩
        · exact ⟨one,List.mem_cons_of_mem _ later,emits⟩
    · rintro ⟨one,member,emits⟩
      rcases List.mem_cons.mp member with rfl | later
      · cases emits with
        | here hit => exact Or.inl hit
        | descend member emits => exact Or.inr ⟨_,List.mem_append_left _ member,emits⟩
      · exact Or.inr ⟨one,List.mem_append_right _ later,emits⟩

theorem scan_coverage {Job Row : Type} {expand : Job → Step Job Row} {fuel : Nat} {jobs : List Job}
    {rows : List Row} (finished : scan expand fuel jobs=some rows) (row : Row) :
    row∈rows ↔ ∃ job∈jobs,Emits expand job row := by
  obtain ⟨ticks,_,work⟩ := (scan_spec expand).mp finished
  exact finish_coverage work row

end NPFormal.DeletionBoundedSearch
