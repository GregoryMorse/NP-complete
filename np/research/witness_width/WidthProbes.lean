import WidthStars
import WidthTags
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.WitnessWidth

/-- Executable all-accepting instances for comparing the maps at the lower bound. -/
structure Seed (s : Space) (n : Nat) where
  input : s.problem.Instance
  width : s.bits input=n
  full : s.count input=2^n

variable {s t : Space} {n d : Nat}

def Seed.send (x : Seed s n) (a : Plan s t 0) : Seed t n := by
  have hits := a.counts x.input
  rw [x.full,Nat.pow_zero,Nat.mul_one] at hits
  exact ⟨a.reduction.map x.input,
    Nat.le_antisymm (Nat.le_trans (a.upper _) (Nat.le_of_eq x.width))
      (floor (Nat.le_of_eq hits.symm)),hits⟩

def graphs (k : SubsetDuality.Kind) (n : Nat) : Seed (subsets k) n :=
  ⟨hard k n,rfl,hard_count k n⟩

def emptyThree (n : Nat) : Seed three n := by
  let p : three.problem.Instance := ⟨⟨n,[]⟩,by simp⟩
  exact ⟨p,rfl,(three.full_iff p).mpr (fun w => (PalomarBridge.satisfied_iff_all ⟨n,[]⟩ w).mpr rfl)⟩

def emptySum (n : Nat) : Seed sum n := by
  refine ⟨zeros n,rfl,(sum.full_iff _).mpr ?_⟩
  intro w
  change NumericILP.sumTruth (zeros n) w=true
  simp [NumericILP.sumTruth,zeros,LinearPairs.naturalValue,List.map_const',List.sum_replicate_nat]

def emptyILP (n : Nat) : Seed ilp n := ((graphs .cover n).send graphCover).send coverILP

def trial (a : Plan s t d) (x : Seed s n) : List (List Nat) :=
  let p := x.input
  let e := a.reduction.witnesses p
  let out := a.reduction.map p
  let full := (s.full_iff x.input).mp (x.full.trans (congrArg (2^·) x.width.symm))
  let bits {k : Nat} (w : Fin k → Bool) := (List.ofFn w).map Bool.toNat
  [s.bits p,t.bits out,a.reduction.factor p] ::
    (s.allWords p).values.flatMap fun w =>
      (List.finRange (a.reduction.factor p)).map fun tag =>
        let y := e.decode (⟨w,full w⟩,tag)
        let z := e.encode y
        bits ((s.words p).encode w) ++ [tag.val] ++ bits ((t.words out).encode y.val) ++
          bits ((s.words p).encode z.1.val) ++ [z.2.val]

def probe (label : String) (a : Plan s t d) (seed : ∀ n,Seed s n) : IO Unit := do
  let rows := (List.range 5).map fun i => trial a (seed i)
  IO.println (Lean.toJson (label,rows)).compress

end NPFormal.WitnessWidth
