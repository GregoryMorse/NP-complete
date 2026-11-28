import NPFormal.CSP.FirstTrueStar
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.FirstTrueStar

def changePort {k : Nat} (a b : Fin k → Bool) (i j : Fin k) : Bool :=
  if j=i then b j else a j

/-- Individual accepted rows are isolated under a flip at any port.
    This applies to fixed parity and fixed Hamming weight. -/
def Separated {k : Nat} (relation : (Fin k → Bool) → Prop) : Prop :=
  ∀ a b i, relation a → a i≠b i → ¬ relation (changePort a b i)

theorem separated_labels {k : Nat} (r : Star k) (relation : (Fin k → Bool) → Prop)
    (sound : ∀ w l,accepts r w l → relation w) (isolated : Separated relation)
    (a b : Fin k → Bool) (l : Fin r.labels) (left : accepts r a l) (right : accepts r b l) :
    a=b := by
  funext i
  by_cases different : a i=b i
  · exact different
  exfalso
  apply isolated a b i (sound a l left) different
  apply sound _ l
  intro j
  by_cases atPort : j=i
  · simpa only [changePort,ite_eq_left atPort] using right j
  · simpa only [changePort,ite_eq_right atPort] using left j

/-- A separate singleton label is necessary for every allowed row and
    every independent positive count tag. -/
theorem separated_minimum {k rows : Nat} (r : Star k) (relation : (Fin k → Bool) → Prop)
    (sound : ∀ w l,accepts r w l → relation w) (isolated : Separated relation)
    (words : WitnessEquiv (Fin rows) {w // relation w})
    (q : Nat) (positive : 0<q)
    (covers : ∀ i,WitnessEquiv (Fin q) (Fiber r (words.encode i).val)) :
    rows*q≤r.labels := by
  let codes := WitnessEquiv.finProduct rows q positive
  let label := fun p : Fin rows × Fin q => ((covers p.1).encode p.2).val
  apply finite_injection (fun u => label (codes.decode u))
  intro a b equal
  have inject : Function.Injective label := by
    rintro ⟨i,t⟩ ⟨j,s⟩ labels
    change ((covers i).encode t).val=((covers j).encode s).val at labels
    have left := ((covers i).encode t).property
    have right := ((covers j).encode s).property
    have same := separated_labels r relation sound isolated _ _ _ left (by rw [labels]; exact right)
    have index : i=j := words.encode_injective (Subtype.ext same)
    subst j
    exact Prod.ext rfl ((covers i).encode_injective (Subtype.ext labels))
  exact codes.symm.encode_injective (inject equal)

end NPFormal.FirstTrueStar
