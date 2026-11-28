import NPFormal.MajorityClosure
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BooleanTables
open MajorityClosure

structure Table (V : Type) where
  scope : List V
  rows : List (List Bool)

def accepts {V : Type} (ts : List (Table V)) (a : V → Bool) : Prop :=
  ∀ t∈ts,t.scope.map a ∈ t.rows

private theorem majority_pair (a b c d e f : Bool) :
    [majority a c e,majority b d f]=[a,b] ∨ [majority a c e,majority b d f]=[c,d] ∨
      [majority a c e,majority b d f]=[e,f] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem table_closed {V : Type} (t : Table V) (small : t.scope.length≤2) :
    Closed (fun a => t.scope.map a ∈ t.rows) := by
  intro a b c ha hb hc
  cases scope : t.scope with
  | nil => simpa only [scope,List.map_nil] using ha
  | cons i tail =>
    cases tail with
    | nil =>
      simp only [scope,List.map_cons,List.map_nil,combine] at ha hb hc ⊢
      cases ha0 : a i <;> cases hb0 : b i <;> cases hc0 : c i <;> simp_all [majority]
    | cons j rest =>
      cases rest with
      | nil =>
        simp only [scope,List.map_cons,List.map_nil,combine] at ha hb hc ⊢
        rcases majority_pair (a i) (a j) (b i) (b j) (c i) (c j) with first|second|third
        · exact first.symm ▸ ha
        · exact second.symm ▸ hb
        · exact third.symm ▸ hc
      | cons l tail => simp [scope] at small

theorem projected_closed {V W : Type} (ts : List (Table W)) (retain : V → W)
    (small : ∀ t∈ts,t.scope.length≤2) :
    Closed (fun a => ∃ w,accepts ts w ∧ project retain w=a) := by
  rintro x y z ⟨a,validA,A⟩ ⟨b,validB,B⟩ ⟨c,validC,C⟩
  refine ⟨combine a b c,fun t found => table_closed t (small t found) _ _ _
    (validA t found) (validB t found) (validC t found),?_⟩
  change combine (project retain a) (project retain b) (project retain c)=combine x y z
  rw [A,B,C]

def orTrue (x : Fin 3 → Bool) : Prop := ∃ i,x i=true

def hot (j : Fin 3) (i : Fin 3) : Bool := i==j

theorem not_closed : ¬ Closed orTrue := by
  intro closed
  have selected := closed (hot 0) (hot 1) (hot 2) ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩
  obtain ⟨i,trueBit⟩ := selected
  have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 := by have h := i.isLt; omega
  rcases cases with h|h|h
  · have eq : i=0 := Fin.ext h
    subst i
    cases trueBit
  · have eq : i=1 := Fin.ext h
    subst i
    cases trueBit
  · have eq : i=2 := Fin.ext h
    subst i
    cases trueBit

theorem arity_minimum {V : Type} (ts : List (Table V)) (retain : Fin 3 → V)
    (correct : ∀ a,orTrue a ↔ ∃ w,accepts ts w ∧ project retain w=a) :
    ∃ t∈ts,3≤t.scope.length := by
  by_cases existsWide : ∃ t∈ts,3≤t.scope.length
  · exact existsWide
  · exfalso
    apply not_closed
    have closed := projected_closed ts retain (fun t h => by
      have bound : ¬3≤t.scope.length := fun wide => existsWide ⟨t,h,wide⟩
      omega)
    exact fun a b c aa bb cc => (correct _).mpr (closed a b c ((correct _).mp aa) ((correct _).mp bb) ((correct _).mp cc))

def live (x : Fin 3 → Bool) : Bool := (List.finRange 3).any x

theorem live_iff (x : Fin 3 → Bool) : live x=true ↔ orTrue x := by
  simp only [live,orTrue,List.any_eq_true,List.mem_finRange,true_and]

def acceptedWords : List (Fin 3 → Bool) := (CanonicalColumns.columns 3).values.filter live

theorem words_count : acceptedWords.length=7 := by decide

def orTable : Table (Fin 3) := ⟨List.finRange 3,acceptedWords.map (fun a => (List.finRange 3).map a)⟩

private theorem reads {V A : Type} (scope : List V) (a b : V → A)
    (same : scope.map a=scope.map b) (i : V) (member : i∈scope) : a i=b i := by
  induction scope with
  | nil => simp at member
  | cons head tail ih =>
    obtain ⟨first,rest⟩ := List.cons.inj same
    rcases List.mem_cons.mp member with rfl|later
    · exact first
    · exact ih rest later

theorem or_table_correct (a : Fin 3 → Bool) : accepts [orTable] a ↔ orTrue a := by
  simp only [accepts,List.mem_singleton,forall_eq,orTable,List.mem_map]
  constructor
  · rintro ⟨w,member,same⟩
    have eq : w=a := funext fun i => reads _ _ _ same i (List.mem_finRange _)
    subst w
    exact (live_iff a).mp (List.mem_filter.mp member).2
  · intro positive
    exact ⟨a,List.mem_filter.mpr ⟨(CanonicalColumns.columns 3).complete a,(live_iff a).mpr positive⟩,rfl⟩

theorem or_table_parameters : orTable.scope.length=3 ∧ orTable.rows.length=7 := by
  simp [orTable,words_count]

theorem retained_tuple_minimum (ts : List (Table (Fin 3))) (correct : ∀ a,accepts ts a ↔ orTrue a) :
    ∃ t∈ts,3≤t.scope.length ∧ 7≤t.rows.length := by
  classical
  have miss : ¬accepts ts (fun _ => false) := fun accepted => by
    obtain ⟨i,h⟩ := (correct _).mp accepted
    exact Bool.false_ne_true h
  have rejects : ∃ t∈ts,(t.scope.map fun _ => false) ∉ t.rows := by
    by_cases existsReject : ∃ t∈ts,(t.scope.map fun _ => false) ∉ t.rows
    · exact existsReject
    · exact False.elim (miss (fun t ht => Classical.byContradiction fun bad => existsReject ⟨t,ht,bad⟩))
  obtain ⟨t,found,no⟩ := rejects
  have all (i : Fin 3) : i ∈ t.scope := by
    by_cases member : i∈t.scope
    · exact member
    · have same : t.scope.map (hot i) = t.scope.map (fun _ => false) := by
        apply List.map_congr_left
        intro j inScope
        have diff : j≠i := fun eq => member (eq ▸ inScope)
        simp [hot,diff]
      exact False.elim (no (same ▸ ((correct _).mpr ⟨i,by simp [hot]⟩) t found))
  refine ⟨t,found,?_,?_⟩
  · have bound := (List.nodup_finRange 3).length_le_of_subset (l₂:=t.scope) (fun i _ => all i)
    simpa using bound
  · have different : Function.Injective (fun a : Fin 3 → Bool => t.scope.map a) :=
      fun _ _ same => funext fun i => reads t.scope _ _ same i (all i)
    have noDup : (acceptedWords.map (fun a => t.scope.map a)).Nodup :=
      ((CanonicalColumns.columns 3).nodup.filter live).map (fun a => t.scope.map a)
      (fun _ _ separate equal => separate (different equal))
    have bound := noDup.length_le_of_subset (l₂:=t.rows) (by
      rintro row member
      obtain ⟨a,h,rfl⟩ := List.mem_map.mp member
      exact ((correct a).mpr ((live_iff a).mp (List.mem_filter.mp h).2)) t found)
    simpa only [List.length_map,words_count] using bound

end NPFormal.BooleanTables
