import DeletionFan
import NPFormal.Witness
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionGraphRelabel
open DeletionFan (Cycle Bipartite)

structure Relabel {A B : Type} (first : A → A → Prop) (last : B → B → Prop) where
  labels : WitnessEquiv A B
  edges : ∀ a b, first a b ↔ last (labels.encode a) (labels.encode b)

def Relabel.reverse {A B : Type} {first : A → A → Prop} {last : B → B → Prop}
    (r : Relabel first last) : Relabel last first where
  labels := r.labels.symm
  edges a b := by simpa only [WitnessEquiv.symm,r.labels.encode_decode] using
    (r.edges (r.labels.decode a) (r.labels.decode b)).symm

def cycle {A B : Type} {first : A → A → Prop} {last : B → B → Prop}
    (r : Relabel first last) (w : B → Bool) (c : Cycle first (w ∘ r.labels.encode)) : Cycle last w where
  order := c.order
  large := c.large
  visit := r.labels.encode ∘ c.visit
  injective eq := c.injective (r.labels.encode_injective eq)
  retained := c.retained
  link i := (r.edges _ _).mp (c.link i)

theorem cycles_iff {A B : Type} {first : A → A → Prop} {last : B → B → Prop}
    (r : Relabel first last) (w : B → Bool) :
    Nonempty (Cycle first (w ∘ r.labels.encode)) ↔ Nonempty (Cycle last w) := by
  constructor
  · intro ⟨c⟩
    exact ⟨cycle r w c⟩
  · intro ⟨c⟩
    have original : (w ∘ r.labels.encode) ∘ r.reverse.labels.encode=w := by
      funext v
      exact congrArg w (r.labels.encode_decode v)
    exact ⟨cycle r.reverse _ (original.symm ▸ c)⟩

theorem color_forward {A B : Type} {first : A → A → Prop} {last : B → B → Prop}
    (r : Relabel first last) (w : B → Bool)
    (ok : Bipartite first (w ∘ r.labels.encode)) : Bipartite last w := by
  obtain ⟨colors,proper⟩ := ok
  refine ⟨colors ∘ r.labels.decode,?_⟩
  intro a b aKept bKept joined
  apply proper _ _
  · simpa only [Function.comp_apply,r.labels.encode_decode] using aKept
  · simpa only [Function.comp_apply,r.labels.encode_decode] using bKept
  · exact (r.reverse.edges a b).mp joined

theorem colors_iff {A B : Type} {first : A → A → Prop} {last : B → B → Prop}
    (r : Relabel first last) (w : B → Bool) : Bipartite first (w ∘ r.labels.encode) ↔ Bipartite last w := by
  constructor
  · exact color_forward r w
  · intro c
    have original : (w ∘ r.labels.encode) ∘ r.reverse.labels.encode=w := by
      funext v
      exact congrArg w (r.labels.encode_decode v)
    exact color_forward r.reverse _ (original.symm ▸ c)

end NPFormal.DeletionGraphRelabel
