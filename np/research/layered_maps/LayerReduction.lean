import LayerGraph
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace Layered
open NPFormal FiniteDomainTables TableIncidence

open GraphMapRelations (Mode)

def single (p : Instance) := base p (fun _ => 0)
def double (p : Instance) (k : Fin (order p)) := base p (fun i => if i=k then 1 else 0)

def plain (p : Instance) : WitnessEquiv (Good p) (Good p × Tags p (single p)) where
  encode w := (w,fun _ => ⟨0,Nat.zero_lt_succ _⟩)
  decode := Prod.fst
  decode_encode _ := rfl
  encode_decode w := by
    refine Prod.ext rfl (funext fun i => Fin.ext ?_)
    have bound : (w.2 i).val<1 := (w.2 i).isLt
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)).symm

def bit (p : Instance) (k : Fin (order p)) : WitnessEquiv (Fin 2) (Tags p (double p k)) where
  encode b i := ⟨if i=k then b.val else 0,by
    simp only [double,base]
    split <;> omega⟩
  decode tags := ⟨(tags k).val,by simpa [double,base] using (tags k).isLt⟩
  decode_encode b := Fin.ext (by simp)
  encode_decode tags := by
    funext i
    apply Fin.ext
    change (if i=k then (tags k).val else 0)=(tags i).val
    by_cases eq : i=k
    · subst i; simp
    · rw [ite_eq_right eq]
      have h := Nat.le_of_lt_succ (tags i).isLt
      have z : (double p k).extra i=0 := by simp [double,base,eq]
      exact (Nat.eq_zero_of_le_zero (Nat.le_trans h (Nat.le_of_eq z))).symm

def isolated (n : Nat) : GraphMapData.Instance :=
  ⟨1,n,true,fun _ _ => false,fun _ _ => false,GraphMapBits.empty_simple 1 true,
    GraphMapBits.empty_simple n true⟩

variable (mode : Mode)

def trivialPair (p : Instance) (empty : order p=0) :
    WitnessEquiv (Good p × Fin 2) (Solutions (GraphMapData.problem mode) (isolated 2)) where
  encode w := ⟨fun _ => w.2,fun _ _ h => by contradiction,
    fun _ i j _ => (show ∀ a b : Fin 1, a=b by intro a b; omega) i j,fun _ _ _ h => by contradiction⟩
  decode w := (⟨fun i => False.elim (Nat.not_lt_zero i.val (empty ▸ i.isLt)),fun i => False.elim (Nat.not_lt_zero i.val (empty ▸ i.isLt))⟩,w.val (0 : Fin 1))
  decode_encode _ := Prod.ext (Subtype.ext (funext fun i => False.elim (Nat.not_lt_zero i.val (empty ▸ i.isLt)))) rfl
  encode_decode w := Subtype.ext (funext fun (i : Fin 1) => congrArg w.val (show (0 : Fin 1)=i by omega))

abbrev Input := CSPCNF.finiteProblem.Instance
abbrev core (p : Input) := ActiveTables.output p.val.val

def labels (p : Input) : WitnessEquiv (Solutions CSPCNF.finiteProblem p) (Good (core p)) :=
  ((WitnessEquiv.refl _).restrict _ _ (ActiveTables.accepts p.val.val p.val.property p.property)).trans
    (entries _ (ActiveTables.normal _ p.val.property))

def impossible {A : Type} (no : A → False) :
    WitnessEquiv A (Solutions (GraphMapData.problem mode) (isolated 0)) where
  encode a := (no a).elim
  decode w := Fin.elim0 (w.val (0 : Fin 1))
  decode_encode a := (no a).elim
  encode_decode w := Fin.elim0 (w.val (0 : Fin 1))

def emit (p : Input) :
    Σ q : GraphMapData.Instance, WitnessEquiv (Solutions CSPCNF.finiteProblem p)
      (Solutions (GraphMapData.problem mode) q) :=
  if bad : CSPCNF.bad p.val.val=true then
    ⟨isolated 0,impossible mode (CSPCNF.bad_impossible p.val.val bad)⟩
  else
    ⟨graph (core p) (single _),(labels p).trans ((plain _).trans (choices _ _ mode))⟩

def emitTwice (index : Nat) (p : Input) :
    Σ q : GraphMapData.Instance, WitnessEquiv (Solutions CSPCNF.finiteProblem p × Fin 2)
      (Solutions (GraphMapData.problem mode) q) :=
  if bad : CSPCNF.bad p.val.val=true then
    ⟨isolated 0,impossible mode (fun a => CSPCNF.bad_impossible p.val.val bad a.1)⟩
  else if empty : order (core p)=0 then
    ⟨isolated 2,((labels p).product (WitnessEquiv.refl _)).trans (trivialPair mode _ empty)⟩
  else
    let k : Fin (order (core p)) := ⟨index % order (core p),Nat.mod_lt _ (by omega)⟩
    ⟨graph (core p) (double _ k),((labels p).product (bit _ k)).trans (choices _ _ mode)⟩

def finite : ParsimoniousReduction CSPCNF.finiteProblem (GraphMapData.problem mode) :=
  ⟨fun p => (emit mode p).1,fun p => (emit mode p).2⟩

def binary := TableTyping.toFinite.trans (finite mode)

def twice (index : Nat) : UniformReduction CSPCNF.finiteProblem (GraphMapData.problem mode) where
  map p := (emitTwice mode index p).1
  factor _ := 2
  positive _ := by decide
  witnesses p := (emitTwice mode index p).2.symm

def binaryTwice (index : Nat) := TableTyping.toFinite.toUniform.trans (twice mode index)

theorem counts (p : Input) (k : Nat) :
    let source := (FiniteDomainTables.enumerate p.val.val).values.length
    let exactCount := (GraphMapData.enumerate mode ((finite mode).map p)).values.length
    let strict := (GraphMapData.enumerate mode ((twice mode k).map p)).values.length
    exactCount=source ∧ strict=source*2 ∧ strict/2=source := by
  let A := Solutions CSPCNF.finiteProblem p
  let equality : DecidableEq A := fun a b => Classical.propDecidable (a=b)
  letI : BEq A := ⟨fun a b => @decide (a=b) (equality a b)⟩
  letI : LawfulBEq A :=
    {eq_of_beq := fun {_ _} => @of_decide_eq_true _ (equality _ _),
      rfl := fun {a} => @decide_eq_true _ (equality a a) rfl}
  let source : Enumeration A := FiniteDomainTables.enumerate p.val.val
  exact ⟨witness_count_eq ((finite mode).witnesses p).symm (GraphMapData.enumerate mode _) source,
    uniform_count_eq ((twice mode k).witnesses p) source (GraphMapData.enumerate mode _),
    uniform_count_recover ((twice mode k).witnesses p) (by exact Nat.zero_lt_succ _) source
      (GraphMapData.enumerate mode _)⟩

end Layered
