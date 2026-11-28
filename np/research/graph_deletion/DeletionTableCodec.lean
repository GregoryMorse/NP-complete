import DeletionTableLayout
import DeletionTableSections
import DeletionTightCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionTableCodec
open TightCoverBudget DeletionCliqueBudget DeletionTableLayout DeletionTableSections

def extract {n q p : Nat} (s : Layout n q p) (pick : Fin q → Fin n) : Fin p → Bool :=
  fun i => decide (pick (group s (.inl i))=(s.pair i).one)

theorem extract_choice {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) (pick : BlockTransversals.Section owner) (i : Fin p) :
    (s.pair i).choice (extract s pick.val i)=pick.val (group s (.inl i)) := by
  have found := (ok.pairs i _).mp (pick.property (group s (.inl i)))
  rcases found with zero | one
  · simp [extract,Pair.choice,zero,ok.distinct i]
  · simp [extract,Pair.choice,one]

theorem extract_valid {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) (w : Sections edges owner) :
    BooleanTables.accepts (patternTables s) (extract s w.val.val) := by
  intro t present
  obtain ⟨source,belongs,rfl⟩ := List.mem_map.mp present
  obtain ⟨j,h⟩ := List.mem_iff_get.mp belongs
  change atTable s j=source at h
  subst source
  let kept := w.val.val (group s (.inr j))
  have identified : owner kept=(atTable s j).group := w.val.property _
  obtain ⟨row,member,same⟩ := List.mem_map.mp ((ok.rows j kept).mp identified)
  have fits := (row_compatible ok j row member (extract s w.val.val)).mpr (by
    intro i
    rw [extract_choice ok,same]
    exact w.property _ _)
  exact List.mem_map.mpr ⟨row,member,fits.symm⟩

def rowFor {n q p : Nat} (s : Layout n q p)
    (a : {a // BooleanTables.accepts (patternTables s) a}) (j : Fin s.tables.length) :
    {r : Fin n × List Bool // r∈(atTable s j).rows ∧ r.2=(atTable s j).scope.map a.val} := by
  let t := atTable s j
  let test := fun (r : Fin n × List Bool) => decide (r.2=t.scope.map a.val)
  have hasTable : t.table∈patternTables s := List.mem_map.mpr ⟨t,List.get_mem ..,rfl⟩
  have present : t.scope.map a.val∈t.rows.map Prod.snd := a.property _ hasTable
  cases result : t.rows.find? test with
  | some found =>
    have pass : test found=true := List.find?_some result
    exact ⟨found,List.mem_of_find?_eq_some result,of_decide_eq_true pass⟩
  | none =>
    exfalso
    obtain ⟨r,member,h⟩ := List.mem_map.mp present
    exact List.find?_eq_none.mp result r member (by simp [test,h])

def choose {n q p : Nat} (s : Layout n q p) (w : {a // BooleanTables.accepts (patternTables s) a}) :
    Key s → Fin n
  | .inl i => (s.pair i).choice (w.val i)
  | .inr j => (rowFor s w j).val.1

theorem choose_owner {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) (a : {a // BooleanTables.accepts (patternTables s) a}) (k : Key s) :
    owner (choose s a k)=group s k := by
  cases k with
  | inl i => exact pair_owner ok i (a.val i)
  | inr j => exact row_owner ok j _ (rowFor s a j).property.1

theorem adj_flip {n : Nat} {edges : Edges n} {u v : Fin n} :
    adjacent edges u v → adjacent edges v u := Or.symm

theorem choose_independent {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) (a : {a // BooleanTables.accepts (patternTables s) a}) (k l : Key s) :
    ¬adjacent edges (choose s a k) (choose s a l) := by
  by_cases same : k=l
  · subst l
    intro loop
    exact (loop.elim (fun e => ok.loopless _ e) (fun e => ok.loopless _ e)) rfl
  have rowPair (j : Fin s.tables.length) (i : Fin p) :
      ¬adjacent edges (choose s a (.inr j)) (choose s a (.inl i)) :=
    ((row_compatible ok j _ (rowFor s a j).property.1 a.val).mp (rowFor s a j).property.2.symm) i
  cases k with
  | inl i =>
    cases l with
    | inl j => exact ok.quiet i j _ _ (fun h => same (congrArg Sum.inl h))
    | inr j => exact fun h => rowPair j i (adj_flip h)
  | inr i =>
    cases l with
    | inl j => exact rowPair i j
    | inr j =>
      exact tables_quiet ok (fun h => same (congrArg Sum.inr h)) _ _
        (rowFor s a i).property.1 (rowFor s a j).property.1

def realize {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) (a : {a // BooleanTables.accepts (patternTables s) a}) :
    Sections edges owner :=
  let names := groupCodec ok
  ⟨⟨fun i => choose s a (names.decode i),
    fun i => (choose_owner ok a _).trans (names.encode_decode i)⟩,
    fun i j => choose_independent ok a (names.decode i) (names.decode j)⟩

theorem realize_at {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) (a : {a // BooleanTables.accepts (patternTables s) a}) (k : Key s) :
    (realize ok a).val.val (group s k)=choose s a k := by
  change choose s a ((groupCodec ok).decode ((groupCodec ok).encode k))=choose s a k
  rw [(groupCodec ok).decode_encode]

theorem unique_row {n : Nat} (rows : List (Fin n × List Bool)) (distinct : (rows.map Prod.snd).Nodup)
    (r u : Fin n × List Bool) (found : r∈rows) (present : u∈rows) (same : r.2=u.2) : r=u := by
  obtain ⟨i,hi,rHere⟩ := List.mem_iff_getElem.mp found
  obtain ⟨j,hj,uHere⟩ := List.mem_iff_getElem.mp present
  have hi' : i<(rows.map Prod.snd).length := by simpa using hi
  have hj' : j<(rows.map Prod.snd).length := by simpa using hj
  have aligned : (rows.map Prod.snd)[i]'hi' = (rows.map Prod.snd)[j]'hj' := by
    simpa [rHere,uHere] using same
  have eq := distinct.eq_of_getElem_eq hi' hj' aligned
  subst j
  exact rHere.symm.trans uHere

def sectionCodec {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (ok : Checked edges owner s) :
    WitnessEquiv (Sections edges owner) {a // BooleanTables.accepts (patternTables s) a} where
  encode w := ⟨extract s w.val.val,extract_valid ok w⟩
  decode := realize ok
  decode_encode w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    obtain ⟨k,rfl⟩ := (groupCodec ok).encode_surjective i
    let a := (⟨extract s w.val.val,extract_valid ok w⟩ :
      {a // BooleanTables.accepts (patternTables s) a})
    change (realize ok a).val.val (group s k)=w.val.val (group s k)
    rw [realize_at]
    cases k with
    | inl j => exact extract_choice ok w.val j
    | inr j =>
      let kept := w.val.val (group s (.inr j))
      have identified : owner kept=(atTable s j).group := w.val.property _
      obtain ⟨row,member,same⟩ := List.mem_map.mp ((ok.rows j kept).mp identified)
      have agrees := (row_compatible ok j row member a.val).mpr (by
        intro i
        change ¬adjacent edges row.1 ((s.pair i).choice (extract s w.val.val i))
        rw [extract_choice ok,same]
        exact w.property _ _)
      let got := rowFor s a j
      have eq := unique_row _ (ok.unique j) got.val row got.property.1 member (got.property.2.trans agrees)
      exact (congrArg Prod.fst eq).trans same
  encode_decode a := by
    apply Subtype.ext
    funext i
    change decide ((realize ok a).val.val (group s (.inl i))=(s.pair i).one)=a.val i
    rw [realize_at]
    cases b : a.val i <;> simp [choose,Pair.choice,b,ok.distinct i]

def output {n q p : Nat} (s : Layout n q p) : CNF :=
  DeletionTableCNF.output p (patternTables s)

def compact {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q}
    (s : Layout n q p) (cl : cliques edges owner) (ok : Checked edges owner s) :
    WitnessEquiv (Solutions satProblem (TightCoverCNF.output edges owner)) (Solutions satProblem (output s)) :=
  ((WitnessEquiv.refl _).restrict _ _ (TightCoverCNF.output_holds edges owner)).trans
    ((DeletionTableSections.codec edges owner cl).trans
      ((sectionCodec ok).trans (DeletionTableCNF.witnesses (patternTables s))))

theorem encode_pair_bit {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (cl : cliques edges owner) (ok : Checked edges owner s)
    (w : Solutions satProblem (TightCoverCNF.output edges owner)) (i : Fin p) :
    ((compact s cl ok).encode w).val i = !(w.val (s.pair i).one) := by
  have accepted := (TightCoverCNF.output_holds edges owner w.val).mp w.property
  let got := select owner w.val accepted.2 (group s (.inl i))
  have other := pair_owner ok i true
  change owner (s.pair i).one=group s (.inl i) at other
  change decide (got.val=(s.pair i).one)= !(w.val (s.pair i).one)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · intro same
    exact same ▸ got.property.1
  · intro kept
    exact keep_unique edges owner cl w.val accepted.1 got.property.1 kept (got.property.2.trans other.symm)

theorem decode_chosen {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (cl : cliques edges owner) (ok : Checked edges owner s) (a : Solutions satProblem (output s))
    (k : Key s) (v : Fin n) (belongs : owner v=group s k) :
    ((compact s cl ok).decode a).val v=false ↔
      v=choose s ((DeletionTableCNF.witnesses (patternTables s)).decode a) k := by
  let values := (DeletionTableCNF.witnesses (patternTables s)).decode a
  change (!BlockTransversals.mark owner (realize ok values).val v)=false ↔ v=choose s values k
  rw [Bool.not_eq_false',(marked_iff owner (realize ok values).val v),belongs,realize_at]

def narrow {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q}
    (s : Layout n q p) (ok : Checked edges owner s) : NumericRoutes.threeSatProblem.Instance :=
  ⟨output s,DeletionTableCNF.narrow _ (table_narrow ok)⟩

def rawWitnesses {W : Type} {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (cl : cliques edges owner) (ok : Checked edges owner s)
    (start : WitnessEquiv W (Solutions satProblem (TightCoverCNF.output edges owner))) :
    WitnessEquiv W (Solutions satProblem (output s)) :=
  start.trans (compact s cl ok)

def rawNarrowWitnesses {W : Type} {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (cl : cliques edges owner) (ok : Checked edges owner s)
    (start : WitnessEquiv W (Solutions satProblem (TightCoverCNF.output edges owner))) :
    WitnessEquiv W (Solutions NumericRoutes.threeSatProblem (narrow s ok)) :=
  rawWitnesses cl ok start

end NPFormal.DeletionTableCodec
