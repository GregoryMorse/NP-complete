import ShiftSigns
import PalettePermutations
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace ColorPath
open NPFormal
open PaletteOR (Color bit)

open PaletteLayout
open PalettePermutations (Frame Anchored rawProblem normalizedProblem)
open ColorTableBridge (precoloredProblem listsProblem Precolored preToLists)

def liveCodec (p : CNF) (live : []∉p.clauses) :
    WitnessEquiv (Solutions satProblem p) (Anchored (plan p).pins (plan p).edges) := by
  let q := plan p
  let f := phase p
  refine {
    encode := fun w => ⟨q.word (switch f w.val),word_accepted _ _ ((semantics p live _).mp w.property)⟩
    decode := fun y => ⟨switch f (q.project y.val), (semantics p live _).mpr ?_⟩
    decode_encode := fun w => Subtype.ext ?_
    encode_decode := fun y => Subtype.ext ?_ }
  · rw [involution]; exact ((q.exact _).mp y.property).1
  · change switch f (q.project (q.word (switch f w.val)))=w.val
    rw [q.projects]
    exact involution f w.val
  · change q.word (switch f (switch f (q.project y.val)))=y.val
    rw [involution]; exact ((q.exact _).mp y.property).2

def frame (p : CNF) : Frame :=
  if []∈p.clauses then ⟨4,by decide,SatPaletteCompiler.impossibleEdges⟩
  else ⟨(plan p).dim,(plan p).pins,(plan p).edges⟩

def frameCodec (p : CNF) : WitnessEquiv (Solutions satProblem p) (Anchored (frame p).pins (frame p).body) := by
  by_cases h : []∈p.clauses
  · rw [frame,ite_eq_left h]
    exact FiniteResolution.empty (SatPaletteCompiler.empty_no_model p h)
      (fun w => SatPaletteCompiler.impossible_raw w.val w.property)
  · rw [frame,ite_eq_right h]
    exact liveCodec p h

def raw : UniformReduction satProblem rawProblem where
  map p := PalettePermutations.graph (frame p)
  factor _ := 6
  positive _ := by decide
  witnesses p := ((PalettePermutations.rawCodec (frame p)).trans (PalettePermutations.factorSix _ _)).trans
    ((frameCodec p).symm.product (WitnessEquiv.refl _))

def normalized : ParsimoniousReduction satProblem normalizedProblem where
  map p := PalettePermutations.graph (frame p)
  witnesses p := (frameCodec p).trans (PalettePermutations.normalizedCodec (frame p))

def free (p : Frame) : Frame :=
  ⟨p.dim+1,Nat.le_trans p.pins (Nat.le_add_right _ _),p.body.map Edge.keep⟩

def addFree (p : Frame) : WitnessEquiv (Anchored p.pins p.body × Color)
    (Anchored (free p).pins (free p).body) where
  encode w := ⟨join w.1.val (fun _ => w.2),fun i => (join_keep _ _ _).trans (w.1.property.1 i),
    (keep_proper _ _).mpr (by rw [join_front]; exact w.1.property.2)⟩
  decode w := (⟨front w.val,w.property.1,(keep_proper _ _).mp w.property.2⟩,tail w.val 0)
  decode_encode w := Prod.ext (Subtype.ext (join_front _ _)) (congrFun (join_tail _ _) 0)
  encode_decode w := by
    apply Subtype.ext
    have sole : (fun _ : Fin 1 => tail w.val 0)=tail (n:=p.dim) w.val :=
      funext fun i => congrArg (tail (n:=p.dim) w.val) (show (0 : Fin 1)=i by omega)
    change join (front w.val) (fun _ : Fin 1 => tail w.val 0)=w.val
    rw [sole]
    exact (PrivateLayout.join p.dim 1 Color).encode_decode w.val

/-- Two adjacent vertices fixed to the same color. -/
abbrev conflict : Precolored := ⟨⟨2,[(0,1)],by simp,by simp⟩,fun _ => some 0⟩

theorem noColor (w : Solutions precoloredProblem conflict) : False := by
  have a : w.val 0=0 := (w.property.1 0).2 0 rfl
  have b : w.val 1=0 := (w.property.1 1).2 0 rfl
  exact w.property.2 (0,1) List.mem_cons_self (a.trans b.symm)

def run (p : CNF) :
    Σ q : Precolored, WitnessEquiv (Solutions satProblem p) (Solutions precoloredProblem q) :=
  if h : []∈p.clauses then
    ⟨conflict,FiniteResolution.empty (SatPaletteCompiler.empty_no_model p h) noColor⟩
  else
    ⟨PaletteTrim.output (plan p).edges,(liveCodec p h).trans (PaletteTrim.witnesses _ (plan p).pins)⟩

def runStrict (p : CNF) :
    Σ q : Precolored, WitnessEquiv (Solutions satProblem p × Color) (Solutions precoloredProblem q) :=
  if h : []∈p.clauses then
    ⟨conflict,FiniteResolution.empty (fun x => SatPaletteCompiler.empty_no_model p h x.1) noColor⟩
  else
    let r : Frame := ⟨(plan p).dim,(plan p).pins,(plan p).edges⟩
    ⟨PaletteTrim.output (free r).body,((liveCodec p h).product (WitnessEquiv.refl _)).trans
      ((addFree r).trans (PaletteTrim.witnesses _ (free r).pins))⟩

def pre : ParsimoniousReduction satProblem precoloredProblem :=
  ⟨fun p => (run p).1,fun p => (run p).2⟩

def strict : UniformReduction satProblem precoloredProblem where
  map p := (runStrict p).1
  factor _ := 3
  positive _ := by decide
  witnesses p := (runStrict p).2.symm

def three : ParsimoniousReduction NumericRoutes.threeSatProblem precoloredProblem :=
  ⟨fun p => pre.map p.val,fun p => pre.witnesses p.val⟩

def threeStrict : UniformReduction NumericRoutes.threeSatProblem precoloredProblem :=
  ⟨fun p => strict.map p.val,fun _ => 3,fun _ => by decide,fun p => strict.witnesses p.val⟩

def lists := pre.trans preToLists
def listsStrict := strict.trans preToLists.toUniform
def threeLists := three.trans preToLists
def threeListsStrict := threeStrict.trans preToLists.toUniform

theorem counts {P Q : Problem} (e : ParsimoniousReduction P Q) (t : UniformReduction P Q)
    (p : P.Instance) (src : Enumeration (Solutions P p))
    (xs : Enumeration (Solutions Q (e.map p))) (ys : Enumeration (Solutions Q (t.map p))) :
    xs.values.length=src.values.length ∧ ys.values.length=src.values.length*t.factor p ∧
    ys.values.length/t.factor p=src.values.length := by
  let A := Solutions P p
  let eq : DecidableEq A := fun u v => Classical.propDecidable (u=v)
  letI : BEq A := ⟨fun u v => @decide (u=v) (eq u v)⟩
  letI : LawfulBEq A :=
    {eq_of_beq := fun {_ _} => @of_decide_eq_true _ (eq _ _),
      rfl := fun {u} => @decide_eq_true _ (eq u u) rfl}
  exact ⟨witness_count_eq (e.witnesses p).symm xs src,uniform_count_eq (t.witnesses p) src ys,
    uniform_count_recover (t.witnesses p) (t.positive p) src ys⟩

end ColorPath
