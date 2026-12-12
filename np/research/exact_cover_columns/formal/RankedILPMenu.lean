import Count21ILPOptima
import RankedILPPortfolio
import RankedILPWitnessTable

/- Generate the complete finite ILP menu, in the production order. -/
namespace NPFormal.RankedILPMenu

open RankedILPPortfolio Count21Frontier Count21Payload

def smallMasks : List Nat :=
  [0,1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,27,31]

def tenMasks : List Nat :=
  [15,23,27,29,30,31,63,95,127,159,191,223,287,319,351,415,543,575,607,671,799]

def mixedMasks : List Nat := 0 :: 1 :: (List.range 19).map (fun i => 1 + 2^(i+1))

def unitMasks : List Nat :=
  ((List.range 20).reverse.map (fun i => 2^20 - 1 - 2^i)) ++ [2^20-1]

private def fixed (p : BinaryILP.Instance) (masks : List Nat)
    (valid : masks.all (RankedILPWitnessTable.validMask p) = true)
    (unique : masks.Nodup) (size : masks.length = 21) (count : ILPCountBounds.models p = 21) :
    Layout 21 :=
  ⟨p, (WitnessEquiv.finCast size.symm).trans
    (RankedILPWitnessTable.code p masks valid unique (count.trans size.symm))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def special : List (Layout 21) :=
  [fixed exactOneRow smallMasks (by decide) (by decide) (by decide) exact_one_row_attained.1,
   fixed (rowTarget tenWeights (-8)) tenMasks (by decide) (by decide) (by decide) ten_attained_count,
   fixed (rowTarget mixedTwentyWeights 0) mixedMasks (by decide) (by decide) (by decide)
     mixed_twenty_attained_count,
   fixed (rowTarget unitTwentyWeights (-19)) unitMasks (by decide) (by decide) (by decide)
     unit_twenty_attained_count]

def compact21 : Layout 21 :=
  byDigit [3,7] (by
    intro d member
    simp at member
    omega)

def exactMenu (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) : List (Layout radices.prod) :=
  let basic := appendNew [interval radices.prod] (byDigit radices live)
  if same : radices.prod = 21 then
    appendNew basic (recount same.symm compact21) ++ special.map (recount same.symm)
  else basic

def compile (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) (budget : Nat) : Portfolio radices.prod :=
  select (exactMenu radices live) (strictCandidate radices.prod budget)

theorem exact_has_count {radices : List Nat} {live : ∀ d ∈ radices, 0 < d} {budget : Nat}
    (a : Layout radices.prod) (_member : a ∈ (compile radices live budget).exactLayouts) :
    ILPCountBounds.models a.target = radices.prod :=
  RankedProductILP.count_of_codec a.codec

theorem tagged_has_count {radices : List Nat} {live : ∀ d ∈ radices, 0 < d} {budget : Nat}
    (a : Tagged radices.prod) (_selected : (compile radices live budget).taggedLayout = some a) :
    ILPCountBounds.models a.layout.target = radices.prod * a.factor ∧
      ILPCountBounds.models a.layout.target / a.factor = radices.prod :=
  ⟨RankedProductILP.count_of_codec a.layout.codec, a.recover⟩

end NPFormal.RankedILPMenu
