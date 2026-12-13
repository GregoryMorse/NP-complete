import TableFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace ClauseTables
open NPFormal FiniteDomainTables FirstTrueStar

open TableEndpoints

variable (p : CNF) (c : Nat)

theorem uniqueTag (t : (baseline p c 0).Tags) :
    t=(Fin.elim0,fun _ => (0 : Fin 1)) := by
  refine Prod.ext (funext fun i => Fin.elim0 i) ?_
  funext i
  exact Subsingleton.elim (α:=Fin 1) _ _

def plainEquiv :
    WitnessEquiv (Solutions satProblem p) (Solutions problem (baseline p c 0).emit) :=
  let untagged : WitnessEquiv (Solutions satProblem p) (Solutions satProblem p × (baseline p c 0).Tags) :=
    ⟨fun s => (s,Fin.elim0,fun _ => (0 : Fin 1)),Prod.fst,fun _ => rfl,fun x => Prod.ext rfl (uniqueTag p c x.2).symm⟩
  untagged.trans (baseline p c 0).codec

def freeTag : WitnessEquiv (baseline p c 1).Tags (Fin 2) where
  encode t := SubsetChoices.tag.encode t.1
  decode i := (SubsetChoices.tag.decode i,fun _ => (0 : Fin 1))
  decode_encode _ := Prod.ext (SubsetChoices.tag.decode_encode _) (funext fun _ =>
    Subsingleton.elim (α:=Fin 1) _ _)
  encode_decode i := SubsetChoices.tag.encode_decode i

def internalTag (i : Idx p c) : WitnessEquiv (twice p c i).Tags (Fin 2) where
  encode t := (SubsetChoices.singleTag i).encode t.2
  decode k := (Fin.elim0,(SubsetChoices.singleTag i).decode k)
  decode_encode _ := Prod.ext (funext fun j => Fin.elim0 j) ((SubsetChoices.singleTag i).decode_encode _)
  encode_decode k := (SubsetChoices.singleTag i).encode_decode k

def selectedTag (b : Bool) : WitnessEquiv (tagged p c b).Tags (Fin 2) := by
  unfold tagged
  cases (if b then shortest p c else none) with
  | none => exact freeTag p c
  | some i => exact internalTag p c i

def strictEquiv (b : Bool) :=
  (tagged p c b).codec.symm.trans ((WitnessEquiv.refl _).product (selectedTag p c b))

def finite : ParsimoniousReduction satProblem finiteProblem where
  map x := ⟨(baseline x 3 0).emit,(baseline x 3 0).normal⟩
  witnesses x := plainEquiv x 3

def binary : ParsimoniousReduction satProblem binaryProblem where
  map x := ⟨⟨(baseline x 2 0).emit,(baseline x 2 0).normal⟩,(baseline x 2 0).arity (by decide)⟩
  witnesses x := plainEquiv x 2

def finiteDouble (b : Bool) : UniformReduction satProblem finiteProblem where
  map x := ⟨(tagged x 3 b).emit,(tagged x 3 b).normal⟩
  factor _ := 2
  positive _ := by decide
  witnesses x := strictEquiv x 3 b

def binaryDouble (b : Bool) : UniformReduction satProblem binaryProblem where
  map x := ⟨⟨(tagged x 2 b).emit,(tagged x 2 b).normal⟩,(tagged x 2 b).arity (by decide)⟩
  factor _ := 2
  positive _ := by decide
  witnesses x := strictEquiv x 2 b

section
variable {S : Problem} (before : ParsimoniousReduction S satProblem) (x : S.Instance)

def finiteRoute (b : Bool) := before.toUniform.trans (finiteDouble b)
def binaryRoute (b : Bool) := before.toUniform.trans (binaryDouble b)

theorem exactRoutes (a : Enumeration (Solutions S x))
    [BEq (Solutions finiteProblem ((before.trans finite).map x))]
    [LawfulBEq (Solutions finiteProblem ((before.trans finite).map x))]
    [BEq (Solutions binaryProblem ((before.trans binary).map x))]
    [LawfulBEq (Solutions binaryProblem ((before.trans binary).map x))]
    (f : Enumeration (Solutions finiteProblem ((before.trans finite).map x)))
    (g : Enumeration (Solutions binaryProblem ((before.trans binary).map x))) :
    a.values.length=f.values.length ∧ a.values.length=g.values.length :=
  ⟨witness_count_eq ((before.trans finite).witnesses x) a f,
   witness_count_eq ((before.trans binary).witnesses x) a g⟩

theorem strictRoutes (b : Bool) [BEq (Solutions S x)] [LawfulBEq (Solutions S x)]
    (a : Enumeration (Solutions S x))
    (f : Enumeration (Solutions finiteProblem ((finiteRoute before b).map x)))
    (g : Enumeration (Solutions binaryProblem ((binaryRoute before b).map x))) :
    f.values.length=a.values.length*2 ∧ f.values.length/2=a.values.length ∧
    g.values.length=a.values.length*2 ∧ g.values.length/2=a.values.length :=
  ⟨uniform_count_eq ((finiteRoute before b).witnesses x) a f,
    uniform_count_recover ((finiteRoute before b).witnesses x) ((finiteRoute before b).positive x) a f,
    uniform_count_eq ((binaryRoute before b).witnesses x) a g,
    uniform_count_recover ((binaryRoute before b).witnesses x) ((binaryRoute before b).positive x) a g⟩
end

end ClauseTables
