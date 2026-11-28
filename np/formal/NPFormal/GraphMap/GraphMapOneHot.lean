import NPFormal.GraphMap.GraphMapTables
import NPFormal.CSP.OneHotTables
import NPFormal.FiniteCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapOneHot
open GraphMapRelations GraphMapTables GadgetSubstitution PermutationMatrix
open GraphMapData (Instance)

abbrev Port (p : Instance) := Fin p.sources × Fin p.targets

def domainRows (p : Instance) : Formula (Port p) :=
  (List.finRange p.sources).flatMap (fun i => oneRows p.targets (Prod.mk i))

def pairs (p : Instance) : List (Fin p.targets × Fin p.targets) :=
  (List.finRange p.targets).flatMap (fun a => (List.finRange p.targets).map (Prod.mk a))

def rejected (mode : Mode) (p : Instance) (e : PairAt p) : List (Fin p.targets × Fin p.targets) :=
  (pairs p).filter (fun ab => !(test mode p e ab.1 ab.2))

def exclusion {p : Instance} (e : PairAt p) (ab : Fin p.targets × Fin p.targets) :
    List (Signed (Port p)) :=
  [⟨(e.1,ab.1),false⟩,⟨(e.2,ab.2),false⟩]

def conflictRows (mode : Mode) (p : Instance) : Formula (Port p) :=
  (GraphMapTables.selected mode p).flatMap (fun e => (rejected mode p e).map (exclusion e))

def rows (mode : Mode) (p : Instance) : Formula (Port p) :=
  domainRows p ++ conflictRows mode p

theorem mem_pairs (p : Instance) (ab : Fin p.targets × Fin p.targets) : ab ∈ pairs p := by
  rcases ab with ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a,List.mem_finRange a,List.mem_map.mpr ⟨b,List.mem_finRange b,rfl⟩⟩

theorem mem_rejected (mode : Mode) (p : Instance) (e : PairAt p)
    (ab : Fin p.targets × Fin p.targets) :
    ab ∈ rejected mode p e ↔ ¬ requirements mode p e ab.1 ab.2 := by
  simp only [rejected,List.mem_filter,mem_pairs,true_and]
  have allowed := test_iff mode p e ab.1 ab.2
  cases pass : test mode p e ab.1 ab.2 <;> simp_all

def word {p : Instance} (w : Fin p.sources → Fin p.targets) : Port p → Bool :=
  fun x => OneHotTables.label (w x.1) x.2

def Domains {p : Instance} (a : Port p → Bool) : Prop :=
  ∀ i,ExactlyOne (fun j => a (i,j))

theorem domains (p : Instance) (a : Port p → Bool) :
    evaluate .cnf (domainRows p) a=true ↔ Domains a := by
  simp only [domainRows,evaluate,List.all_flatMap,List.all_eq_true,List.mem_finRange,true_implies,
    Domains,← oneRows_semantics]

def words (p : Instance) : WitnessEquiv (Fin p.sources → Fin p.targets)
    {a : Port p → Bool // Domains a} where
  encode w := ⟨word w,fun i => OneHotTables.label_one (w i)⟩
  decode a i := (OneHotTables.oneHot p.targets).decode ⟨fun j => a.val (i,j),a.property i⟩
  decode_encode w := by
    funext i
    exact (OneHotTables.oneHot p.targets).decode_encode (w i)
  encode_decode a := by
    apply Subtype.ext
    funext x
    exact congrFun (congrArg Subtype.val ((OneHotTables.oneHot p.targets).encode_decode
      ⟨fun j => a.val (x.1,j),a.property x.1⟩)) x.2

theorem exclusion_truth (p : Instance) (e : PairAt p) (ab : Fin p.targets × Fin p.targets)
    (w : Fin p.sources → Fin p.targets) :
    rowTruth .cnf ((exclusion e ab).map (fun l => l.eval (word w)))=true ↔
      ab ≠ (w e.1,w e.2) := by
  by_cases first : ab.1=w e.1 <;> by_cases second : ab.2=w e.2 <;>
    simp [rowTruth,word,exclusion,Signed.eval,OneHotTables.label,beq_iff_eq,Prod.ext_iff,first,second]

theorem conflicts (mode : Mode) (p : Instance) (w : Fin p.sources → Fin p.targets) :
    evaluate .cnf (conflictRows mode p) (word w)=true ↔ (GraphMapData.problem mode).valid p w := by
  rw [valid_iff]
  simp only [conflictRows,evaluate,List.all_flatMap,List.all_map,List.all_eq_true,Function.comp_def,
    mem_rejected,exclusion_truth]
  constructor
  · intro guard e selected
    apply Classical.byContradiction
    intro notAllowed
    exact guard e selected (w e.1,w e.2) notAllowed rfl
  · intro allowed e selected ab rejected same
    subst ab
    exact rejected (allowed e selected)

def symbolicWitnesses (mode : Mode) (p : Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem mode) p)
      {a : Port p → Bool // evaluate .cnf (rows mode p) a=true} := by
  let well := words p
  refine (well.restrict _ (fun a => evaluate .cnf (conflictRows mode p) a.val=true)
    (fun w => (conflicts mode p w).symm)).trans ?_
  exact {
    encode := fun a => ⟨a.val.val,by
      simp only [rows,evaluate,List.all_append,Bool.and_eq_true]
      exact ⟨(domains p a.val.val).mpr a.val.property,a.property⟩⟩
    decode := fun a => by
      have tests : evaluate .cnf (domainRows p) a.val=true ∧
          evaluate .cnf (conflictRows mode p) a.val=true := by
        simpa only [rows,evaluate,List.all_append,Bool.and_eq_true] using a.property
      exact ⟨⟨a.val,(domains p a.val).mp tests.1⟩,tests.2⟩
    decode_encode := fun _ => rfl
    encode_decode := fun _ => rfl }

def coordinates (p : Instance) (positive : 0<p.targets) :
    WitnessEquiv (Port p) (Fin (p.sources*p.targets)) :=
  WitnessEquiv.finProduct p.sources p.targets positive

def liveRows (mode : Mode) (p : Instance) (positive : 0<p.targets) :
    Formula (Fin (p.sources*p.targets)) :=
  FiniteCNF.reindex (coordinates p positive) (rows mode p)

def live (mode : Mode) (p : Instance) (positive : 0<p.targets) : CNF :=
  FiniteCNF.formula _ (liveRows mode p positive)

def liveWitnesses (mode : Mode) (p : Instance) (positive : 0<p.targets) :
    WitnessEquiv (Solutions (GraphMapData.problem mode) p) (Solutions satProblem (live mode p positive)) :=
  (symbolicWitnesses mode p).trans
    ((FiniteCNF.reindexWitnesses (coordinates p positive) (rows mode p)).trans
      (FiniteCNF.formulaWitnesses _ (liveRows mode p positive)))

end NPFormal.GraphMapOneHot
