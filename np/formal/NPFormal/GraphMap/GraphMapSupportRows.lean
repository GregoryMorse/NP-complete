import NPFormal.GraphMap.GraphMapCompactCNF
import NPFormal.CSP.TableScript
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapSupportRows
open GraphMapRelations GraphMapOneHot GraphMapTables GadgetSubstitution
open GraphMapData (Instance)

def allowed (mode : Mode) (p : Instance) (e : PairAt p) : List (Fin p.targets × Fin p.targets) :=
  (GraphMapOneHot.pairs p).filter (fun ab => test mode p e ab.1 ab.2)

theorem mem_allowed (mode : Mode) (p : Instance) (e : PairAt p) (ab : Fin p.targets × Fin p.targets) :
    ab ∈ allowed mode p e ↔ requirements mode p e ab.1 ab.2 := by
  simp only [allowed,List.mem_filter,GraphMapOneHot.mem_pairs,true_and,test_iff]

abbrev Index (p : Instance) := Fin (p.sources*p.targets)

def literal (p : Instance) (positive : 0<p.targets) (v : Port p) (sign : Bool) : Signed (Index p) :=
  ⟨(coordinates p positive).encode v,sign⟩

def word (p : Instance) (positive : 0<p.targets) (w : Fin p.sources → Fin p.targets) : Index p → Bool :=
  (FiniteCNF.assignments (coordinates p positive)).encode (GraphMapOneHot.word w)

theorem bit (p : Instance) (positive : 0<p.targets) (w : Fin p.sources → Fin p.targets) (v : Port p) :
    word p positive w ((coordinates p positive).encode v)=(v.2==w v.1) := by
  unfold word FiniteCNF.assignments
  change GraphMapOneHot.word w ((coordinates p positive).decode ((coordinates p positive).encode v))=_
  rw [(coordinates p positive).decode_encode]
  rfl

def exclude (p : Instance) (positive : 0<p.targets) (e : PairAt p)
    (ab : Fin p.targets × Fin p.targets) : TableScript.Job (p.sources*p.targets) :=
  .clause [literal p positive (e.1,ab.1) false,literal p positive (e.2,ab.2) false]

def pairTerm (p : Instance) (positive : 0<p.targets) (e : PairAt p)
    (ab : Fin p.targets × Fin p.targets) : TableSupports.Term (p.sources*p.targets) :=
  (literal p positive (e.1,ab.1) true,[literal p positive (e.2,ab.2) true])

def prefer (widthThree : Bool) (forbidden permitted : Nat) : Bool :=
  let extra := if widthThree then permitted-3 else 0
  decide (forbidden≠0 ∧ ¬(forbidden≤3*permitted+1+3*extra ∧ 2*forbidden≤8*permitted+6*extra))

def cell (widthThree : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets)
    (e : PairAt p) : List (TableScript.Job (p.sources*p.targets)) :=
  let bad := rejected mode p e
  let good := allowed mode p e
  if prefer widthThree bad.length good.length then
    [.supports (good.map (pairTerm p positive e))]
  else
    bad.map (exclude p positive e)

def jobs (widthThree : Bool) (mode : Mode) (p : Instance)
    (positive : 0<p.targets) : List (TableScript.Job (p.sources*p.targets)) :=
  (GraphMapTables.selected mode p).flatMap (cell widthThree mode p positive)

theorem exclude_valid (p : Instance) (positive : 0<p.targets) (e : PairAt p)
    (ab : Fin p.targets × Fin p.targets) (w : Fin p.sources → Fin p.targets) :
    TableScript.truth (word p positive w) (exclude p positive e ab)=true ↔
      ab ≠ (w e.1,w e.2) := by
  by_cases x : ab.1=w e.1 <;> by_cases y : ab.2=w e.2 <;>
    simp [TableScript.truth,exclude,Signed.eval,literal,bit,beq_iff_eq,Prod.ext_iff,x,y]

theorem support_valid (p : Instance) (positive : 0<p.targets) (e : PairAt p)
    (ab : Fin p.targets × Fin p.targets) (w : Fin p.sources → Fin p.targets) :
    TableSupports.truth (pairTerm p positive e ab) (word p positive w)=true ↔
      ab = (w e.1,w e.2) := by
  simp [pairTerm,TableSupports.truth,Signed.eval,literal,bit,beq_iff_eq,Prod.ext_iff]

theorem cell_valid (widthThree : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets)
    (e : PairAt p) (w : Fin p.sources → Fin p.targets) :
    (cell widthThree mode p positive e).all (TableScript.truth (word p positive w))=true ↔
      requirements mode p e (w e.1) (w e.2) := by
  unfold cell
  dsimp only
  split
  · simp only [List.all_cons,List.all_nil,Bool.and_true,TableScript.truth,List.any_map,List.any_eq_true,
      Function.comp_def,mem_allowed,support_valid]
    constructor
    · rintro ⟨ab,ok,rfl⟩
      exact ok
    · intro ok
      exact ⟨(w e.1,w e.2),ok,rfl⟩
  · simp only [List.all_map,List.all_eq_true,Function.comp_def,mem_rejected,exclude_valid]
    constructor
    · intro guards
      apply Classical.byContradiction
      intro reject
      exact guards (w e.1,w e.2) reject rfl
    · intro ok ab reject same
      subst ab
      exact reject ok

theorem valid (widthThree : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets)
    (w : Fin p.sources → Fin p.targets) :
    (jobs widthThree mode p positive).all (TableScript.truth (word p positive w))=true ↔
      (GraphMapData.problem mode).valid p w := by
  rw [jobs,List.all_flatMap,List.all_eq_true]
  simp only [cell_valid,valid_iff]

theorem supports_shape (p : Instance) (positive : 0<p.targets) (e : PairAt p)
    (ps : List (Fin p.targets × Fin p.targets)) :
    TableSupports.gates (ps.map (pairTerm p positive e))=ps.length := by
  simp [TableSupports.gates,pairTerm,List.map_map,Function.comp_def,List.map_const']

def size (widthThree : Bool) (f q : Nat) : TableScript.Cost :=
  let extra := if widthThree then q-3 else 0
  if prefer widthThree f q then ⟨q+extra,3*q+1+3*extra,8*q+6*extra⟩ else ⟨0,f,2*f⟩

theorem cell_size (widthThree : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets)
    (e : PairAt p) :
    TableScript.total widthThree (cell widthThree mode p positive e)=
      size widthThree (p.targets*p.targets-(tuples mode p e).length) (tuples mode p e).length := by
  unfold cell
  dsimp only
  rw [GraphMapOneHotCosts.rejected_count,allowed,GraphMapOneHotCosts.accepted_count]
  unfold size
  split
  · simp [TableScript.total,TableScript.cost,TableScript.Cost.add,supports_shape,
      GraphMapOneHotCosts.accepted_count,Nat.add_assoc,Nat.add_mul]
    omega
  · have forbidden (xs : List (Fin p.targets × Fin p.targets)) :
        TableScript.total widthThree (xs.map (exclude p positive e))=⟨0,xs.length,2*xs.length⟩ := by
      induction xs with
      | nil => rfl
      | cons a tail ih =>
        change (TableScript.cost widthThree (exclude p positive e a)).add
          (TableScript.total widthThree (tail.map (exclude p positive e)))=_
        rw [ih]
        cases widthThree <;> simp [exclude,TableScript.cost,PrefixClauses.extras,
          TableScript.Cost.add,Nat.mul_succ,Nat.add_mul,Nat.add_comm]
    rw [forbidden,GraphMapOneHotCosts.rejected_count]

end NPFormal.GraphMapSupportRows
