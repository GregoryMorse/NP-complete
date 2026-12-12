"""Shared labeled port certificate setup for the graph-cover replays."""


PORT_LAYOUT = r'''
def withPortLayout {m n : Nat} {T : Type} (raw : Edges (m+1)) (base : Edges n) (labels : Edges (m+1))
    (emit : (p : DeletionFan.Fan n) → (layout : DeletionAsymmetricPorts.Layout p) →
      (DeletionAsymmetricPorts.Vertex layout → Fin (m+1)) →
      (DeletionAsymmetricPorts.Arc layout → Fin raw.length) → Option T) : Option T := do
  if simple : base.all (fun e => decide (e.1≠e.2))=true then
    if someArc : 0<raw.length then
      let p : DeletionFan.Fan n := ⟨base,fun _ => 1,
        fun e member => of_decide_eq_true (List.all_eq_true.mp simple e member)⟩
      let core := fun i : Fin n => labels[i.val]?.getD (0,0)
      let ends := fun d : DeletionPorts.Direction p =>
        ((core (DeletionPorts.origin p d)).2,(core (DeletionPorts.destination p d)).1)
      let names := fun d : DeletionPorts.Direction p =>
        (List.finRange (m+1)).filter (fun v =>
          labels.all (fun e => v != e.1 && v != e.2) &&
            decide (((ends d).1,v)∈raw ∧ (v,(ends d).2)∈raw))
      let layout : DeletionAsymmetricPorts.Layout p :=
        ⟨fun d => decide (ends d∈raw), fun d => (names d).length⟩
      let vertex : DeletionAsymmetricPorts.Vertex layout → Fin (m+1)
        | .entry i => (core i).1
        | .exit i => (core i).2
        | .detour d => (names d.1).get d.2
      let arc := fun a : DeletionAsymmetricPorts.Arc layout =>
        let index := raw.idxOf (vertex (DeletionAsymmetricPorts.start a),vertex (DeletionAsymmetricPorts.finish a))
        if valid : index<raw.length then ⟨index,valid⟩ else ⟨0,someArc⟩
      emit p layout vertex arc
    else none
  else none
'''


def edge_tape(edges):
    return '[' + ', '.join(f'({a},{b})' for a, b in edges) + ']'


def port_arguments(source, view):
    """Supply raw internal arc names and the base chosen by the Python view."""
    raw = edge_tape(source.graph.edges)
    base = edge_tape(view.edges)
    labels = edge_tape(source.graph.edges[i] for i in view.original)
    return f'(m:={source.graph.nvertices-1}) (n:={len(view.original)}) {raw} {base} {labels}'
