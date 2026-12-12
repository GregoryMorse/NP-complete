import Std

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.GraphMap.AffineTransport

universe u v

variable {Mask : Type u} {State : Type v}

theorem zero_fixes (act : Mask -> State -> State) (zero : Mask)
    (identity : forall x, act zero x = x) (source : State) :
    act zero source = source := identity source

theorem stabilizer_closed (act : Mask -> State -> State) (add : Mask -> Mask -> Mask)
    (compose : forall a b x, act (add a b) x = act a (act b x))
    {a b : Mask} {source : State}
    (first : act a source = source) (second : act b source = source) :
    act (add a b) source = source := by
  rw [compose, second, first]

theorem transporter_iff (act : Mask -> State -> State) (add : Mask -> Mask -> Mask)
    (compose : forall a b x, act (add a b) x = act a (act b x))
    (involutive : forall a x, act a (act a x) = x)
    {base candidate : Mask} {source target : State}
    (base_map : act base source = target) :
    Iff (act candidate source = target) (act (add base candidate) source = source) := by
  constructor
  · intro candidate_map
    rw [compose, candidate_map, ← base_map, involutive]
  · intro fixed
    have moved := congrArg (act base) fixed
    rw [compose, involutive, base_map] at moved
    exact moved

theorem same_anchor_forces_transport {Source Target Label : Type}
    (p : Source -> Source -> Label) (q : Target -> Target -> Label)
    (anchor : Source) (separates : forall a b, p anchor a = p anchor b -> a = b)
    (f g : Source -> Target) (surj : forall x, Exists (fun u => f u = x))
    (same_anchor : f anchor = g anchor)
    (first : forall u v, q (f u) (f v) = p u v)
    (second : forall u v, q (g u) (g v) = p u v) :
    f = g := by
  funext u
  obtain ⟨v, hv⟩ := surj (g u)
  have key : p anchor v = p anchor u := calc
    p anchor v = q (f anchor) (f v) := (first anchor v).symm
    _ = q (g anchor) (g u) := by rw [same_anchor, hv]
    _ = p anchor u := second anchor u
  simpa only [separates v u key] using hv

theorem involution_pairs_fibers {Witness Target : Type}
    (valid : Witness -> Prop) (image : Witness -> Target)
    (swap : Witness -> Witness) (involutive : forall w, swap (swap w) = w)
    (preserves : forall w, valid w -> valid (swap w)) (a b : Target)
    (moves_a : forall w, image w = a -> image (swap w) = b)
    (moves_b : forall w, image w = b -> image (swap w) = a) :
    Exists (fun forward : {w // valid w ∧ image w = a} -> {w // valid w ∧ image w = b} =>
      Exists (fun backward : {w // valid w ∧ image w = b} -> {w // valid w ∧ image w = a} =>
        (forall w, backward (forward w) = w) ∧ (forall w, forward (backward w) = w))) := by
  let forward (w : {w // valid w ∧ image w = a}) : {w // valid w ∧ image w = b} :=
    ⟨swap w.val, preserves w.val w.property.1, moves_a w.val w.property.2⟩
  let backward (w : {w // valid w ∧ image w = b}) : {w // valid w ∧ image w = a} :=
    ⟨swap w.val, preserves w.val w.property.1, moves_b w.val w.property.2⟩
  refine ⟨forward, backward, ?_, ?_⟩
  · intro w
    exact Subtype.ext (involutive w.val)
  · intro w
    exact Subtype.ext (involutive w.val)

inductive ByTransitions {Vertex Label : Type}
    (step : Vertex -> Label -> Vertex -> Prop) (anchor : Vertex) : Vertex -> Prop
  | start : ByTransitions step anchor anchor
  | next {u v : Vertex} (label : Label) :
      ByTransitions step anchor u -> step u label v -> ByTransitions step anchor v

theorem same_anchor_forces_reachable_maps {Source Target Label : Type}
    (src : Source -> Label -> Source -> Prop) (dst : Target -> Label -> Target -> Prop)
    (unique : forall u label v w, dst u label v -> dst u label w -> v = w)
    (f g : Source -> Target)
    (preserves_f : forall u label v, src u label v -> dst (f u) label (f v))
    (preserves_g : forall u label v, src u label v -> dst (g u) label (g v))
    {anchor vertex : Source} (agrees : f anchor = g anchor)
    (reachable : ByTransitions src anchor vertex) : f vertex = g vertex := by
  induction reachable with
  | start => exact agrees
  | @next u v label path edge induct =>
    have moved := preserves_f u label v edge
    rw [induct] at moved
    exact unique (g u) label (f v) (g v) moved (preserves_g u label v edge)

end NPFormal.GraphMap.AffineTransport
