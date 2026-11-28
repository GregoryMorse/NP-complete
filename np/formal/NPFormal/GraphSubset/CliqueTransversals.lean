import NPFormal.GraphSubset.BlockTransversals
import NPFormal.SubsetDuality
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CliqueTransversals
open BlockTransversals

/-- The block layout is fixed, but the compatible pairs may come from any table system. -/
def compatible {s : Nat} (g : SymmetricGraphs.Instance) (owner : Fin g.n → Fin s)
    (pick : Section owner) : Prop :=
  ∀ i j, i≠j → g.adjacent (pick.val i) (pick.val j)=true

theorem mark_clique {s : Nat} (g : SymmetricGraphs.Instance) (owner : Fin g.n → Fin s)
    (pick : Section owner) : compatible g owner pick ↔ VertexSubsets.clique g (mark owner pick) := by
  constructor
  · intro allowed u v different chosenU chosenV
    have selectedU : u=pick.val (owner u) := eq_of_beq chosenU
    have selectedV : v=pick.val (owner v) := eq_of_beq chosenV
    have separate : owner u≠owner v := fun same =>
      different (selectedU.trans ((congrArg pick.val same).trans selectedV.symm))
    have same : (u,v)=(pick.val (owner u),pick.val (owner v)) := Prod.ext selectedU selectedV
    exact (congrArg (fun pair => g.adjacent pair.1 pair.2) same).trans (allowed _ _ separate)
  · intro allowed i j different
    have distinct : pick.val i≠pick.val j := fun same =>
      different ((pick.property i).symm.trans ((congrArg owner same).trans (pick.property j)))
    exact allowed _ _ distinct (mark_selected owner pick i) (mark_selected owner pick j)

def cliqueSelections {s : Nat} (g : SymmetricGraphs.Instance) (owner : Fin g.n → Fin s)
    (within : ∀ a b, owner a=owner b → g.adjacent a b=false) :
    WitnessEquiv {w : selections owner // VertexSubsets.clique g w.val}
      (Solutions (SubsetDuality.problem .clique) ⟨g,s⟩) where
  encode w := ⟨w.val.val,Int.ofNat_le.mpr w.val.property.1,w.property⟩
  decode w := ⟨⟨w.val,Int.ofNat_le.mp w.property.1,by
    intro u v seenU seenV same
    by_cases distinct : u=v
    · exact distinct
    · have edge := w.property.2 u v distinct seenU seenV
      rw [within u v same] at edge
      contradiction⟩,w.property.2⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def independentWitnesses {s : Nat} (g : SymmetricGraphs.Instance) (owner : Fin g.n → Fin s)
    (within : ∀ a b, owner a=owner b → g.adjacent a b=false) :
    WitnessEquiv {pick : Section owner // compatible g owner pick}
      (Solutions (SubsetDuality.problem .independent) ⟨GraphComplements.complement g,s⟩) :=
  (((codec owner).restrict _ _ (mark_clique g owner)).trans (cliqueSelections g owner within)).trans
    ((SubsetDuality.reduction .clique .independent).witnesses ⟨g,s⟩)

end NPFormal.CliqueTransversals
