import DeletionFiniteLabels
import DeletionTableCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionTableLayout
open TightCoverBudget DeletionCliqueBudget

structure Pair (n q : Nat) where
  group : Fin q
  zero : Fin n
  one : Fin n

def Pair.choice {n q : Nat} (pair : Pair n q) (b : Bool) : Fin n :=
  if b then pair.one else pair.zero

structure Rows (n q p : Nat) where
  group : Fin q
  scope : List (Fin p)
  rows : List (Fin n × List Bool)

def Rows.table {n q p : Nat} (r : Rows n q p) : BooleanTables.Table (Fin p) :=
  ⟨r.scope,r.rows.map Prod.snd⟩

structure Layout (n q p : Nat) where
  pair : Fin p → Pair n q
  tables : List (Rows n q p)

def atTable {n q p : Nat} (s : Layout n q p) (j : Fin s.tables.length) : Rows n q p :=
  s.tables.get j

abbrev Key {n q p : Nat} (s : Layout n q p) := Fin p ⊕ Fin s.tables.length

def group {n q p : Nat} (s : Layout n q p) : Key s → Fin q
  | .inl i => (s.pair i).group
  | .inr j => (atTable s j).group

def keys {n q p : Nat} (s : Layout n q p) : List (Key s) :=
  (List.finRange p).map Sum.inl ++ (List.finRange s.tables.length).map Sum.inr

theorem keys_complete {n q p : Nat} (s : Layout n q p) (k : Key s) : k∈keys s := by
  cases k <;> simp [keys]

def patternTables {n q p : Nat} (s : Layout n q p) : List (BooleanTables.Table (Fin p)) :=
  s.tables.map Rows.table

def rowLinks {n q p : Nat} (s : Layout n q p) (scope : List (Fin p)) (pat : List Bool) : List (Fin n) :=
  (scope.zip pat).map (fun (i,b) => (s.pair i).choice (!b))

structure Checked {n q p : Nat} (edges : Edges n) (owner : Fin n → Fin q) (s : Layout n q p) : Prop where
  names : DeletionFiniteLabels.Certified (keys s) (group s)
  loopless : ∀ e∈edges,e.1≠e.2
  distinct : ∀ i,(s.pair i).zero≠(s.pair i).one
  pairs : ∀ i v,owner v=(s.pair i).group ↔ v=(s.pair i).zero ∨ v=(s.pair i).one
  quiet : ∀ i j b c,i≠j → ¬adjacent edges ((s.pair i).choice b) ((s.pair j).choice c)
  rows : ∀ j v,owner v=(atTable s j).group ↔ v∈(atTable s j).rows.map Prod.fst
  narrow : ∀ j,(atTable s j).scope.length≤3
  unique : ∀ j,((atTable s j).rows.map Prod.snd).Nodup
  valid : ∀ j r,r∈(atTable s j).rows → r.2.length=(atTable s j).scope.length
  links : ∀ j r,r∈(atTable s j).rows →
    ∀ v,owner v≠(atTable s j).group → (adjacent edges r.1 v ↔ v∈rowLinks s (atTable s j).scope r.2)

def allFin {n : Nat} (test : Fin n → Bool) : Bool := (List.finRange n).all test

theorem all_fin {n : Nat} (test : Fin n → Bool) : allFin test=true ↔ ∀ i,test i=true := by
  simp [allFin,List.all_eq_true]

def check {n q p : Nat} (edges : Edges n) (owner : Fin n → Fin q) (s : Layout n q p) : Bool :=
  DeletionFiniteLabels.check (keys s) (group s) &&
  (edges.all fun e => decide (e.1≠e.2)) &&
  allFin (fun i =>
    let pair := s.pair i
    decide (pair.zero≠pair.one) &&
    allFin (fun v => decide ((owner v=pair.group) ↔ (v=pair.zero ∨ v=pair.one))) &&
    allFin (fun j =>
      [false,true].all fun b => [false,true].all fun c =>
        decide (i≠j → ¬adjacent edges (pair.choice b) ((s.pair j).choice c)))) &&
  allFin (fun j =>
    let t := atTable s j
    allFin (fun v => decide ((owner v=t.group) ↔ v∈t.rows.map Prod.fst)) &&
    decide (t.scope.length≤3) && decide (t.table.rows.Nodup) &&
    t.rows.all (fun r => decide (r.2.length=t.scope.length) &&
      allFin (fun v => decide (owner v≠t.group →
        (adjacent edges r.1 v ↔ v∈rowLinks s t.scope r.2)))))

theorem all_bits (test : Bool → Bool) : [false,true].all test=true ↔ ∀ b,test b=true := by
  rw [List.all_eq_true]
  exact ⟨fun h b => h b (by cases b <;> simp),fun h b _ => h b⟩

theorem check_sound {n q p : Nat} (edges : Edges n) (owner : Fin n → Fin q)
    (s : Layout n q p) (ok : check edges owner s=true) : Checked edges owner s := by
  have both := (Bool.and_eq_true _ _).mp ok
  have first := (Bool.and_eq_true _ _).mp both.1
  have names := (Bool.and_eq_true _ _).mp first.1
  have pairs := (all_fin _).mp first.2
  have rows := (all_fin _).mp both.2
  have readPair (i : Fin p) := (Bool.and_eq_true _ _).mp (pairs i)
  have readTable (j : Fin s.tables.length) := (Bool.and_eq_true _ _).mp (rows j)
  refine ⟨DeletionFiniteLabels.check_sound _ _ names.1,
    fun e h => of_decide_eq_true (List.all_eq_true.mp names.2 e h),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => of_decide_eq_true ((Bool.and_eq_true _ _).mp (readPair i).1).1
  · exact fun i v => of_decide_eq_true ((all_fin _).mp ((Bool.and_eq_true _ _).mp (readPair i).1).2 v)
  · intro i j b c
    exact of_decide_eq_true ((all_bits _).mp ((all_bits _).mp ((all_fin _).mp (readPair i).2 j) b) c)
  · exact fun j v => of_decide_eq_true ((all_fin _).mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp (readTable j).1).1).1 v)
  · exact fun j => of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (readTable j).1).1).2
  · exact fun j => of_decide_eq_true ((Bool.and_eq_true _ _).mp (readTable j).1).2
  · intro j r found
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp (readTable j).2 r found)).1
  · intro j r found v
    exact of_decide_eq_true ((all_fin _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp (readTable j).2 r found)).2 v)

def groupCodec {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) : WitnessEquiv (Key s) (Fin q) :=
  DeletionFiniteLabels.equiv ok.names (keys_complete s)

theorem key_injective {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) : Function.Injective (group s) :=
  fun _ _ h => (groupCodec ok).encode_injective h

theorem pair_owner {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) (i : Fin p) (b : Bool) : owner ((s.pair i).choice b)=group s (.inl i) := by
  apply (ok.pairs i _).mpr
  cases b <;> simp [Pair.choice]

theorem row_owner {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) (j : Fin s.tables.length) (r : Fin n × List Bool)
    (present : r∈(atTable s j).rows) : owner r.1=group s (.inr j) :=
  (ok.rows j _).mpr (List.mem_map.mpr ⟨r,present,rfl⟩)

theorem choice_injective {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) (i : Fin p) : Function.Injective (s.pair i).choice := by
  intro b c same
  cases b <;> cases c <;> simp_all [Pair.choice,ok.distinct i,Ne.symm (ok.distinct i)]

theorem pair_index {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) {i j : Fin p} {b c : Bool}
    (same : (s.pair i).choice b=(s.pair j).choice c) : i=j := by
  have id : group s (.inl i)=group s (.inl j) := by
    rw [←pair_owner ok i b,←pair_owner ok j c,same]
  exact Sum.inl.inj (key_injective ok id)

theorem agrees_iff {n : Nat} (scope : List (Fin n)) (pat : List Bool) (w : Fin n → Bool)
    (lengths : pat.length=scope.length) :
    (∀ cell∈scope.zip pat,w cell.1=cell.2) ↔ scope.map w=pat := by
  induction scope generalizing pat with
  | nil => simp [List.length_eq_zero_iff.mp lengths]
  | cons i rest ih =>
    cases pat with
    | nil => simp at lengths
    | cons b tail =>
      have same : tail.length=rest.length := Nat.succ.inj lengths
      simp only [List.zip_cons_cons,List.forall_mem_cons,Prod.fst,Prod.snd,List.map_cons,List.cons.injEq,ih tail same]

theorem row_compatible {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) (j : Fin s.tables.length) (r : Fin n × List Bool)
    (found : r∈(atTable s j).rows) (w : Fin p → Bool) :
    (atTable s j).scope.map w=r.2 ↔ ∀ i,¬adjacent edges r.1 ((s.pair i).choice (w i)) := by
  rw [←agrees_iff _ _ _ (ok.valid j r found)]
  have cross (i : Fin p) (b : Bool) : owner ((s.pair i).choice b)≠(atTable s j).group := by
    rw [pair_owner ok]
    intro same
    have impossible : (Sum.inl i : Key s)=Sum.inr j := key_injective ok same
    cases impossible
  constructor
  · intro agrees i bad
    have link := (ok.links j r found _ (cross i (w i))).mp bad
    obtain ⟨⟨k,b⟩,present,same⟩ := List.mem_map.mp link
    change (s.pair k).choice (!b)=(s.pair i).choice (w i) at same
    have eq := pair_index ok same
    subst k
    have opposite := choice_injective ok i same
    have actual := agrees (i,b) present
    cases b <;> simp_all
  · intro allowed ⟨i,b⟩ present
    by_cases eq : w i=b
    · exact eq
    have opposite : w i = !b := by cases b <;> cases bit : w i <;> simp_all
    have link : (s.pair i).choice (w i)∈rowLinks s (atTable s j).scope r.2 :=
      List.mem_map.mpr ⟨(i,b),present,by rw [opposite]⟩
    exact False.elim (allowed i ((ok.links j r found _ (cross i (w i))).mpr link))

theorem tables_quiet {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) {i j : Fin s.tables.length} (distinct : i≠j)
    (r u : Fin n × List Bool) (found : r∈(atTable s i).rows) (present : u∈(atTable s j).rows) :
    ¬adjacent edges r.1 u.1 := by
  intro bad
  have different : owner u.1≠(atTable s i).group := by
    rw [row_owner ok j u present]
    intro same
    exact distinct (Sum.inr.inj (key_injective ok same.symm))
  obtain ⟨⟨k,b⟩,_,same⟩ := List.mem_map.mp ((ok.links i r found _ different).mp bad)
  change (s.pair k).choice (!b)=u.1 at same
  have overlap : (Sum.inl k : Key s)=Sum.inr j := key_injective ok
    ((pair_owner ok k (!b)).symm.trans ((congrArg owner same).trans (row_owner ok j u present)))
  cases overlap

theorem table_narrow {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) : ∀ t∈patternTables s,t.scope.length≤3 := by
  intro t found
  obtain ⟨r,present,rfl⟩ := List.mem_map.mp found
  obtain ⟨j,same⟩ := List.mem_iff_get.mp present
  exact same ▸ ok.narrow j

end NPFormal.DeletionTableLayout
