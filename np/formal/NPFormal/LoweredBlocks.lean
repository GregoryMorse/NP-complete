import NPFormal.CSP.TableScript
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.LoweredBlocks
open GadgetSubstitution FunctionalBlocks GuardedPrograms

def plan {n h : Nat} (widthThree : Bool) (b : Block n h) : PrefixClauses.Result (n+h) :=
  TableScript.compile widthThree (b.rows.map TableScript.Job.clause)

theorem valid {n h : Nat} (widthThree : Bool) (b : Block n h) (w : Fin (n+h) → Bool) :
    GuardedPrograms.valid (plan widthThree b).script w=evaluate .cnf b.rows w := by
  simp [plan,TableScript.compile_valid,TableScript.truth,evaluate,rowTruth,
    List.all_map,List.any_map,Function.comp_def]

def rawWitnesses {n h : Nat} (b : Block n h) :
    WitnessEquiv (Fin n → Bool) {w : Fin (n+h) → Bool // evaluate .cnf b.rows w=true} where
  encode w := ⟨extend b w,extend_satisfies b w⟩
  decode w := FunctionalBlocks.read w.val
  decode_encode w := read_extend b w
  encode_decode w := Subtype.ext (extend_read b w.val w.property)

def compiledWitnesses {n h : Nat} (widthThree : Bool) (b : Block n h) :
    WitnessEquiv (Fin n → Bool)
      {w : Fin (plan widthThree b).dimension → Bool //
        evaluate .cnf (rows (plan widthThree b).script) w=true} :=
  (rawWitnesses b).trans
    (((WitnessEquiv.refl _).restrict _ _ (fun w => by
      change evaluate .cnf b.rows w=true ↔ GuardedPrograms.valid (plan widthThree b).script w=true
      rw [valid])).trans (GuardedPrograms.rawWitnesses (plan widthThree b).script))

theorem encode_compiled {n h : Nat} (widthThree : Bool) (b : Block n h) (w : Fin n → Bool) :
    ((compiledWitnesses widthThree b).encode w).val=
      Program.eval (program (plan widthThree b).script) (extend b w) :=
  GuardedPrograms.encode_eval _ _

def extras {n h : Nat} (widthThree : Bool) (b : Block n h) : Nat :=
  (plan widthThree b).dimension-n

theorem covers {n h : Nat} (widthThree : Bool) (b : Block n h) :
    n+h≤(plan widthThree b).dimension :=
  GuardedPrograms.source_le_target (plan widthThree b).script

theorem dimension {n h : Nat} (widthThree : Bool) (b : Block n h) :
    n+extras widthThree b=(plan widthThree b).dimension :=
  Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) (covers widthThree b))

def positions {n h : Nat} (widthThree : Bool) (b : Block n h) :
    WitnessEquiv (Fin (plan widthThree b).dimension) (Fin (n+extras widthThree b)) where
  encode := Fin.cast (dimension widthThree b).symm
  decode := Fin.cast (dimension widthThree b)
  decode_encode _ := rfl
  encode_decode _ := rfl

def loweredRows {n h : Nat} (widthThree : Bool) (b : Block n h) : Formula (Fin (n+extras widthThree b)) :=
  FiniteCNF.reindex (positions widthThree b) (rows (plan widthThree b).script)

def witnesses {n h : Nat} (widthThree : Bool) (b : Block n h) :
    WitnessEquiv (Fin n → Bool)
      {w : Fin (n+extras widthThree b) → Bool // evaluate .cnf (loweredRows widthThree b) w=true} :=
  (compiledWitnesses widthThree b).trans
    (FiniteCNF.reindexWitnesses (positions widthThree b) (rows (plan widthThree b).script))

theorem value_retained {n h : Nat} (widthThree : Bool) (b : Block n h)
    (w : Fin n → Bool) (i : Fin (n+h)) :
    ((witnesses widthThree b).encode w).val
      ⟨i.val,Nat.lt_of_lt_of_le i.isLt (by rw [dimension]; exact covers widthThree b)⟩=
      extend b w i := by
  let p := program (plan widthThree b).script
  change ((compiledWitnesses widthThree b).encode w).val (Program.sourceIndex p i)=_
  rw [encode_compiled]
  exact Program.source_preserved p (extend b w) i

theorem retains {n h : Nat} (widthThree : Bool) (b : Block n h) (x : Fin n → Bool) :
    FunctionalBlocks.read ((witnesses widthThree b).encode x).val=x := by
  funext i
  have same := value_retained widthThree b x (Fin.castAdd h i)
  exact same.trans (congrFun (read_extend b x) i)

def block {n h : Nat} (widthThree : Bool) (b : Block n h) : Block n (extras widthThree b) where
  rows := loweredRows widthThree b
  values x := ((PrivateLayout.join n (extras widthThree b) Bool).decode
    ((witnesses widthThree b).encode x).val).2
  correct x y := by
    let layout := PrivateLayout.join n (extras widthThree b) Bool
    let e := witnesses widthThree b
    let w := layout.encode (x,y)
    let values := fun x => (layout.decode (e.encode x).val).2
    change evaluate .cnf (loweredRows widthThree b) w=true ↔ y=values x
    constructor
    · intro accepted
      let a := e.decode ⟨w,accepted⟩
      have found : (e.encode a).val=w := congrArg Subtype.val (e.encode_decode ⟨w,accepted⟩)
      have head : a=x := by
        have fixed := retains widthThree b a
        rw [found] at fixed
        exact fixed.symm.trans (congrArg Prod.fst (layout.decode_encode (x,y)))
      calc
        y=(layout.decode w).2 := (congrArg Prod.snd (layout.decode_encode (x,y))).symm
        _=(layout.decode (e.encode a).val).2 := congrArg (fun target => (layout.decode target).2) found.symm
        _=values x := congrArg values head
    · intro same
      have fixed := retains widthThree b x
      have split : (x,y)=layout.decode (e.encode x).val := Prod.ext fixed.symm same
      have found : w=(e.encode x).val :=
        (congrArg layout.encode split).trans (layout.encode_decode _)
      rw [found]
      exact (e.encode x).property

theorem extend_eq {n h : Nat} (widthThree : Bool) (b : Block n h) (x : Fin n → Bool) :
    extend (block widthThree b) x=((witnesses widthThree b).encode x).val := by
  let layout := PrivateLayout.join n (extras widthThree b) Bool
  let word := ((witnesses widthThree b).encode x).val
  change layout.encode (x,(layout.decode word).2)=word
  have same : (x,(layout.decode word).2)=layout.decode word :=
    Prod.ext (retains widthThree b x).symm rfl
  rw [same,layout.encode_decode]

theorem counts {n h : Nat} (widthThree : Bool) (b : Block n h) :
    (block widthThree b).rows.length=(rows (plan widthThree b).script).length ∧
      (block widthThree b).rows.map List.length=(rows (plan widthThree b).script).map List.length :=
  substitution_sizes _ _

theorem bounded {n h : Nat} (b : Block n h) : ∀ row ∈ (block true b).rows,row.length≤3 := by
  exact substitution_width _ _ 3 (GuardedPrograms.width (plan true b).script 3
    (TableScript.compile_width _))

end NPFormal.LoweredBlocks
