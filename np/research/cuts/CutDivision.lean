import OddCliqueGuard
import IndependentCut
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.CutDivision
open CutBridge

/-- Every qualifying side has the same true cut size, one above the threshold.
    The omitted-edge tag is uniform even when the sides themselves vary. -/
structure Margin (p : Instance) where
  maximum : Nat
  threshold : p.threshold=(maximum : Int)-1
  attained : ∀ w, accepts p w → score (cutBits p w)=(maximum : Int)

private theorem target_iff (p : Instance) (m : Margin p) (z : Fin (p.n+p.edges.length) → Bool) :
    BinaryILP.accepts (output p false) z ↔
      accepts p (project p z) ∧ FlagMargin.Valid (cutBits p (project p z)) (flags p z) := by
  constructor
  · intro valid
    have source := project_accepts p false z valid
    obtain ⟨blocks,_,threshold⟩ := (output_iff p false z).mp valid
    refine ⟨source,blocks,?_⟩
    rw [m.threshold] at threshold
    change score (cutBits p (project p z))-1≤score (flags p z)
    rw [m.attained _ source]
    exact threshold
  · rintro ⟨source,under,margin⟩
    refine (output_iff p false z).mpr ⟨under,source.1,?_⟩
    change score (cutBits p (project p z))-1≤score (flags p z) at margin
    rw [m.attained _ source,← m.threshold] at margin
    exact margin

private def combine (p : Instance) (side : Fin p.n → Bool) (bits : Fin p.edges.length → Bool) :
    Fin (p.n+p.edges.length) → Bool := Fin.addCases side bits

@[simp] private theorem project_combine (p : Instance) (side : Fin p.n → Bool)
    (bits : Fin p.edges.length → Bool) : project p (combine p side bits)=side := by
  funext i
  simp [project,combine]

@[simp] private theorem flags_combine (p : Instance) (side : Fin p.n → Bool)
    (bits : Fin p.edges.length → Bool) : flags p (combine p side bits)=bits := by
  funext i
  simp [flags,combine]

@[simp] private theorem combine_project (p : Instance) (z : Fin (p.n+p.edges.length) → Bool) :
    combine p (project p z) (flags p z)=z := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [combine,project]
  | right i => simp [combine,flags]

theorem tag_count (p : Instance) (m : Margin p) (side : Solutions problem p) :
    (FlagMargin.tags (cutBits p side.val)).length=m.maximum+1 := by
  rw [FlagMargin.tag_length]
  have sz := m.attained side.val side.property
  change FlagMargin.score (cutBits p side.val) = (m.maximum : Int) at sz
  rw [FlagMargin.score_eq] at sz
  omega

private def castFin {a b : Nat} (eq : a=b) : WitnessEquiv (Fin a) (Fin b) where
  encode := Fin.cast eq
  decode := Fin.cast eq.symm
  decode_encode _ := Fin.ext rfl
  encode_decode _ := Fin.ext rfl

def ranks (p : Instance) (m : Margin p) (side : Solutions problem p) :
    WitnessEquiv {actual : Fin p.edges.length → Bool // FlagMargin.Valid (cutBits p side.val) actual}
      (Fin (m.maximum+1)) :=
  (FlagMargin.rankEquiv _).trans (castFin (tag_count p m side))

def sourceSide (p : Instance) (z : Solutions BinaryILP.problem (output p false)) : Solutions problem p :=
  ⟨project p z.val,project_accepts p false z.val z.property⟩

def packWitness (p : Instance) (m : Margin p) (side : Solutions problem p)
    (flags : {actual : Fin p.edges.length → Bool // FlagMargin.Valid (cutBits p side.val) actual}) :
    Solutions BinaryILP.problem (output p false) := by
  let word : Fin p.n → Bool := side.val
  let edgeFlags : Fin p.edges.length → Bool := flags.val
  refine ⟨combine p word edgeFlags, (target_iff p m _).mpr ?_⟩
  rw [project_combine,flags_combine]
  exact ⟨side.property,flags.property⟩

@[simp] theorem pack_side (p : Instance) (m : Margin p) (side : Solutions problem p)
    (word : {actual : Fin p.edges.length → Bool // FlagMargin.Valid (cutBits p side.val) actual}) :
    sourceSide p (packWitness p m side word)=side :=
  Subtype.ext (project_combine p side.val word.val)

def targetFlags (p : Instance) (m : Margin p) (z : Solutions BinaryILP.problem (output p false)) :
    {actual : Fin p.edges.length → Bool // FlagMargin.Valid (cutBits p (sourceSide p z).val) actual} :=
  ⟨flags p z.val,((target_iff p m z.val).mp z.property).2⟩

def encode (p : Instance) (m : Margin p) (z : Solutions BinaryILP.problem (output p false)) :
    Solutions problem p × Fin (m.maximum+1) :=
  (sourceSide p z,(ranks p m (sourceSide p z)).encode (targetFlags p m z))

def decode (p : Instance) (m : Margin p) (s : Solutions problem p × Fin (m.maximum+1)) :
    Solutions BinaryILP.problem (output p false) :=
  packWitness p m s.1 ((ranks p m s.1).decode s.2)

theorem decode_encode (p : Instance) (m : Margin p) (z : Solutions BinaryILP.problem (output p false)) :
    decode p m (encode p m z)=z := by
  unfold decode encode
  rw [(ranks p m (sourceSide p z)).decode_encode]
  exact Subtype.ext (combine_project p z.val)

theorem encode_decode (p : Instance) (m : Margin p) (s : Solutions problem p × Fin (m.maximum+1)) :
    encode p m (decode p m s)=s := by
  rcases s with ⟨side,tag⟩
  let word := (ranks p m side).decode tag
  let z := packWitness p m side word
  change ⟨sourceSide p z,(ranks p m (sourceSide p z)).encode (targetFlags p m z)⟩ = (side,tag)
  have side_eq : sourceSide p z=side := pack_side p m side word
  have flags_eq : flags p z.val=word.val := flags_combine p side.val word.val
  have dependent (s' : Solutions problem p) (t' : {r : Fin p.edges.length → Bool //
      FlagMargin.Valid (cutBits p s'.val) r}) (sameSide : s'=side) (sameFlags : t'.val=word.val) :
      (s',(ranks p m s').encode t')=(side,tag) := by
    subst s'
    have eq : t'=word := Subtype.ext sameFlags
    rw [eq,(ranks p m side).encode_decode]
  exact dependent _ _ side_eq flags_eq

def witnesses (p : Instance) (m : Margin p) :
    WitnessEquiv (Solutions BinaryILP.problem (output p false)) (Solutions problem p × Fin (m.maximum+1)) :=
  ⟨encode p m,decode p m,decode_encode p m,encode_decode p m⟩

structure Guarded where
  base : Instance
  distinct : (OddCliqueGuard.pairs base).Nodup
  passes : OddCliqueGuard.guard base=true

def guardedProblem : Problem where
  Instance := Guarded
  Witness p := Fin p.base.n → Bool
  valid p := accepts p.base

def margin (p : Guarded) : Margin p.base where
  maximum := OddCliqueGuard.largest p.base
  threshold := ((OddCliqueGuard.guard_iff p.base).mp p.passes).2.2.2
  attained := OddCliqueGuard.qualifying_score p.base p.distinct p.passes

def reduction : UniformReduction guardedProblem BinaryILP.problem where
  map p := output p.base false
  factor p := (margin p).maximum+1
  positive _ := Nat.zero_lt_succ _
  witnesses p := witnesses p.base (margin p)

theorem strict (p : Guarded) : 1<reduction.factor p := by
  have large := ((OddCliqueGuard.guard_iff p.base).mp p.passes).1
  have odd := OddCliqueGuard.order_odd p.base p.passes
  have half : 1≤OddCliqueGuard.half p.base := by omega
  have largest : 2≤OddCliqueGuard.largest p.base :=
    Nat.mul_le_mul half (show 2≤OddCliqueGuard.half p.base+1 by omega)
  change 1<OddCliqueGuard.largest p.base+1
  omega

theorem count_law (p : Guarded) (source : Enumeration (Solutions guardedProblem p))
    (target : Enumeration (Solutions BinaryILP.problem (reduction.map p))) :
    target.values.length = source.values.length * (OddCliqueGuard.largest p.base+1) := by
  classical
  letI : BEq (Solutions guardedProblem p) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Solutions guardedProblem p) :=
    { eq_of_beq := of_decide_eq_true, rfl := of_decide_eq_self_eq_true _ }
  exact uniform_count_eq (reduction.witnesses p) source target

theorem recover_count (p : Guarded) (source : Enumeration (Solutions guardedProblem p))
    (target : Enumeration (Solutions BinaryILP.problem (reduction.map p))) :
    target.values.length / (OddCliqueGuard.largest p.base+1) = source.values.length := by
  rw [count_law p source target]
  exact Nat.mul_div_cancel _ (Nat.zero_lt_succ _)

theorem parameters (p : Guarded) :
    let m := 2*p.base.edges.length+2
    let n := p.base.n+p.base.edges.length
    let b := max (SignedWidths.width (-p.base.threshold)) 3
    let q := reduction.map p
    q.n = n ∧ q.rows.length = m ∧ BinaryILP.nonzeros q = 7*p.base.edges.length+1 ∧
    q.coefficientBits = 2 ∧ q.rhsBits = b ∧ BinaryILP.payload q = m*(2*n+b) := by
  have active := ((OddCliqueGuard.guard_iff p.base).mp p.passes).1
  have orderLE : OddCliqueGuard.order p.base ≤ p.base.n := by
    unfold OddCliqueGuard.order OddCliqueGuard.active
    simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange p.base.n)
  have hn : 0<p.base.n := by omega
  have edges : p.base.edges.isEmpty=false := by
    cases h : p.base.edges with
    | nil =>
      have no : OddCliqueGuard.order p.base=0 := by
        simp [OddCliqueGuard.order,OddCliqueGuard.active,OddCliqueGuard.pairs,h]
      omega
    | cons hd tail => rfl
  simpa [pinCount,hn,edges,reduction,Nat.mul_comm 2] using CutBridge.parameters p.base false

theorem exact_savings (p : Guarded) :
    let q := reduction.map p
    let exact := output p.base true
    q.n = exact.n ∧ q.rows.length+2*p.base.edges.length=exact.rows.length ∧
    BinaryILP.nonzeros q+6*p.base.edges.length=BinaryILP.nonzeros exact ∧
    q.coefficientBits=exact.coefficientBits ∧ q.rhsBits=exact.rhsBits := by
  change (output p.base false).n = (output p.base true).n ∧ _
  refine ⟨rfl,?_,?_,(widths p.base false).1.trans (widths p.base true).1.symm,
    (widths p.base false).2.trans (widths p.base true).2.symm⟩
  · simp [reduction,row_count]; omega
  · simp [reduction,support_count]; omega

theorem strict_layout_minimum (p : Guarded) (l : IndependentLayout p.base false) :
    let q := reduction.map p
    1<reduction.factor p ∧ q.rows.length≤l.rowCount ∧ BinaryILP.nonzeros q≤l.nonzeros ∧
    q.coefficientBits≤l.a ∧ q.rhsBits≤l.b ∧ BinaryILP.payload q≤l.payload :=
  ⟨strict p,(independent_minimum p.base false l).2⟩

end NPFormal.CutDivision
