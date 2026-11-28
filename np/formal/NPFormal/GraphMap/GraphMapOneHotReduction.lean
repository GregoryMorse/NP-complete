import NPFormal.GraphMap.GraphMapOneHot
import NPFormal.CSP.CSPCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapOneHotReduction
open GraphMapRelations
open GraphMapData (Instance)

def edgeFree (p : Instance) : Bool :=
  GraphMapData.allPairs p.sources (fun a b => !p.pattern a b)

theorem edge_free_iff (p : Instance) : edgeFree p=true ↔ ∀ a b,p.pattern a b=false := by
  rw [edgeFree,GraphMapData.allPairs_iff]
  exact forall_congr' (fun _ => forall_congr' (fun _ => (Bool.not_eq_true' _).to_iff))

def hasEmptyRelation (mode : Mode) (p : Instance) : Bool :=
  (GraphMapTables.selected mode p).any (fun e => (GraphMapTables.tuples mode p e).isEmpty)

theorem empty_relation_impossible (mode : Mode) (p : Instance)
    (bad : hasEmptyRelation mode p=true) (w : Solutions (GraphMapData.problem mode) p) : False := by
  obtain ⟨e,mem,empty⟩ := List.any_eq_true.mp bad
  have accepted := (GraphMapTables.valid_iff mode p w.val).mp w.property e mem
  have row := (GraphMapTables.row_iff mode p e _ _).mpr accepted
  rw [List.isEmpty_iff.mp empty] at row
  exact List.not_mem_nil row

theorem empty_host_impossible (mode : Mode) (p : Instance) (source : 0<p.sources)
    (host : p.targets=0) (w : Solutions (GraphMapData.problem mode) p) : False := by
  have h := (w.val ⟨0,source⟩).isLt
  change _<p.targets at h
  omega

theorem capacity (mode : Mode) (p : Instance) (injective : mode≠.homomorphism)
    (w : Solutions (GraphMapData.problem mode) p) : p.sources≤p.targets := by
  let f : Fin p.sources → Fin p.targets := w.val
  have unique : ((List.finRange p.sources).map f).Nodup :=
    (List.nodup_finRange p.sources).map f (fun i j neq same =>
    neq (w.property.2.1 injective i j same))
  have size := unique.length_le_of_subset (l₂:=List.finRange p.targets) (fun i _ => List.mem_finRange i)
  simpa only [List.length_map,List.length_finRange] using size

def emptyMap (mode : Mode) (p : Instance) (empty : p.sources=0) :
    Solutions (GraphMapData.problem mode) p := by
  have no (v : Fin p.sources) : False := by have := v.isLt; omega
  exact ⟨fun v => (no v).elim,fun a => (no a).elim,
    fun _ a => (no a).elim,fun _ a => (no a).elim⟩

theorem empty_unique (mode : Mode) (p : Instance) (empty : p.sources=0)
    (w : Solutions (GraphMapData.problem mode) p) : w=emptyMap mode p empty := by
  apply Subtype.ext
  funext i
  have h := i.isLt
  change _<p.sources at h
  omega

def singleMap (mode : Mode) (p : Instance) (one : p.targets=1)
    (fits : mode≠.homomorphism → p.sources≤p.targets) (free : edgeFree p=true) :
    Solutions (GraphMapData.problem mode) p := by
  let target : Fin p.targets := ⟨0,by omega⟩
  refine ⟨fun _ => target,?_,?_,?_⟩
  · intro a b edge
    change p.pattern a b=true at edge
    rw [(edge_free_iff p).mp free a b] at edge
    contradiction
  · intro injective a b _
    have count := fits injective
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    change _<p.sources at ha hb
    omega
  · intro _ a b edge
    change p.host target target=true at edge
    rw [p.host_simple.1 target] at edge
    contradiction

theorem single_unique (mode : Mode) (p : Instance) (one : p.targets=1)
    (fits : mode≠.homomorphism → p.sources≤p.targets) (free : edgeFree p=true)
    (w : Solutions (GraphMapData.problem mode) p) : w=singleMap mode p one fits free := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hw := (w.val i).isLt
  have hs := ((singleMap mode p one fits free).val i).isLt
  omega

theorem single_requires_free (mode : Mode) (p : Instance) (one : p.targets=1)
    (w : Solutions (GraphMapData.problem mode) p) : edgeFree p=true := by
  apply (edge_free_iff p).mpr
  intro a b
  apply Bool.eq_false_iff.mpr
  intro arc
  have same : w.val a=w.val b := by
    apply Fin.ext
    have ha := (w.val a).isLt
    have hb := (w.val b).isLt
    omega
  have edge := w.property.1 a b arc
  change p.host (w.val a) (w.val b)=true at edge
  rw [same,p.host_simple.1] at edge
  contradiction

def trueCNF : CNF := ⟨0,[]⟩

def trueEquiv {A : Type} (w : A) (unique : ∀ a,a=w) : WitnessEquiv A (Solutions satProblem trueCNF) where
  encode _ := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  decode _ := w
  decode_encode a := (unique a).symm
  encode_decode a := by
    apply Subtype.ext
    funext i
    exact Fin.elim0 i

def falseEquiv {A : Type} (impossible : A → False) :
    WitnessEquiv A (Solutions satProblem CSPCNF.falseCNF) :=
  ⟨fun w => (impossible w).elim,fun w => (CSPCNF.false_impossible w).elim,
    fun w => (impossible w).elim,fun w => (CSPCNF.false_impossible w).elim⟩

def exceeds (mode : Mode) (p : Instance) : Prop :=
  mode≠.homomorphism ∧ p.targets<p.sources

instance (mode : Mode) (p : Instance) : Decidable (exceeds mode p) :=
  inferInstanceAs (Decidable (mode≠.homomorphism ∧ p.targets<p.sources))

structure Result (mode : Mode) (p : Instance) where
  formula : CNF
  witnesses : WitnessEquiv (Solutions (GraphMapData.problem mode) p) (Solutions satProblem formula)

def compileWith (mode : Mode) (p : Instance) (live : 0<p.targets → Result mode p) : Result mode p :=
  if zero : p.sources=0 then
    ⟨trueCNF,trueEquiv (emptyMap mode p zero) (empty_unique mode p zero)⟩
  else if empty : p.targets=0 then
    ⟨CSPCNF.falseCNF,falseEquiv (empty_host_impossible mode p (Nat.pos_of_ne_zero zero) empty)⟩
  else if tooMany : exceeds mode p then
    ⟨CSPCNF.falseCNF,falseEquiv (fun w => Nat.not_le_of_gt tooMany.2 (capacity mode p tooMany.1 w))⟩
  else if one : p.targets=1 then
    if free : edgeFree p=true then
      let fits : mode≠.homomorphism → p.sources≤p.targets :=
        fun inj => Nat.le_of_not_gt (fun h => tooMany ⟨inj,h⟩)
      ⟨trueCNF,trueEquiv (singleMap mode p one fits free) (single_unique mode p one fits free)⟩
    else
      ⟨CSPCNF.falseCNF,falseEquiv (fun w => free (single_requires_free mode p one w))⟩
  else if bad : hasEmptyRelation mode p=true then
    ⟨CSPCNF.falseCNF,falseEquiv (empty_relation_impossible mode p bad)⟩
  else
    live (Nat.pos_of_ne_zero empty)

def compile (mode : Mode) (p : Instance) : Result mode p :=
  compileWith mode p (fun positive =>
    ⟨GraphMapOneHot.live mode p positive,GraphMapOneHot.liveWitnesses mode p positive⟩)

def reduction (mode : Mode) : ParsimoniousReduction (GraphMapData.problem mode) satProblem where
  map p := (compile mode p).formula
  witnesses p := (compile mode p).witnesses

theorem count_eq (mode : Mode) (p : Instance) :
    let f := (reduction mode).map p
    EncodingBounds.modelCount f.n (PalomarBridge.formula f)=(GraphMapData.enumerate mode p).values.length :=
  OrdinaryCNF.count_of_equiv _ ((reduction mode).witnesses p) (GraphMapData.enumerate mode p)

end NPFormal.GraphMapOneHotReduction
