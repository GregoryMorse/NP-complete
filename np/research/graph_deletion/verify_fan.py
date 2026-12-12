"""Kernel-check deletion graph models and replay their output labels against Python."""

import argparse
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.classic import local_choices
from np.encodings.deletion_layout import emit_cover_layout, from_local_tuple_layout, isolated_pairs
from np.encodings.local_tuples import build as tuple_layout
from np.graphs import Graph
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.transforms.deletions import threecnf_to_deletion

from .tight_cover import from_cover, from_local_tuples_with_arc_division


INPUT = r'''
def input (n : Nat) (es : Edges n) (width : List Nat)
    (loopless : es.all (fun e => decide (e.1 ≠ e.2)) = true) : Fan n :=
  ⟨es,fun i => width[i.val]?.getD 1,
    fun e member => of_decide_eq_true (List.all_eq_true.mp loopless e member)⟩
'''

FAN = r'''
import DeletionFan
open NPFormal.DeletionFan NPFormal.TightCoverBudget
''' + INPUT + r'''

def label {n : Nat} (p : Fan n) : Vertex p → Nat
  | .inl v => v.val
  | .inr s => n + (((List.finRange p.edges.length).map p.width).take s.1.val).sum + s.2.val

def describe {n : Nat} (p : Fan n) : List (List (List Nat)) :=
  let vertices := emittedVertices p
  let edges := emittedEdges p
  let encode (word : Nat) := extend (fun i : Fin n => word.testBit i.val)
  [[[vertices.length, edges.length]], [vertices.map (label p)],
   edges.map (fun (a,b) => [label p a,label p b]),
   (List.range (2^n)).map (fun word => vertices.map (fun v => if encode word v then 1 else 0))]

'''

PORTS = r'''
import DeletionPorts
open NPFormal.DeletionPorts NPFormal.TightCoverBudget
open NPFormal.DeletionFan (Fan)
''' + INPUT + r'''

def label {n : Nat} (p : Fan n) : Vertex p → Nat
  | .entry v => 2 * v.val
  | .exit v => 2 * v.val + 1
  | .detour s =>
    let earlier := ((List.finRange p.edges.length).map (fun e => p.width e-1)).take s.1.1.val
    2*n + 2*earlier.sum + (if s.1.2 then p.width s.1.1-1 else 0) + s.2.val

def describe {n : Nat} (p : Fan n) : List (List (List Nat)) :=
  let vertices := emittedVertices p
  let edges := emittedEdges p
  let encode (word : Nat) : Arc p → Bool := extend (fun i : Fin n => word.testBit i.val)
  [[[vertices.length, edges.length]], [vertices.map (label p)],
   edges.map (fun (a,b) => [label p a,label p b]),
   (List.range (2^n)).map (fun word => (emittedArcs p).map (fun a => if encode word a then 1 else 0))]
'''

TAGS = PORTS.replace('import DeletionPorts', 'import DeletionArcTag') + r'''

def bitCode (b : Bool) : Nat := if b then 1 else 0

def main : IO Unit := do
  let p := NPFormal.DeletionArcTag.pair
  let cases := [(false,false),(false,true),(true,false),(true,true)]
  let edges := (emittedEdges p).map (fun (a,b) => [label p a,label p b])
  let encodeCase (choice : Bool × Bool) := NPFormal.DeletionArcTag.encode choice.1 choice.2
  let words := cases.map (fun choice => (emittedArcs p).map (fun a => bitCode (encodeCase choice a)))
  let decoded := cases.map (fun choice =>
    let (side,tag) := NPFormal.DeletionArcTag.decode (encodeCase choice)
    [bitCode side,bitCode tag])
  IO.println (repr [edges,words,decoded])
'''

CLIQUES = PORTS.replace('import DeletionPorts', 'import DeletionCliqueAdapters') + r'''

open NPFormal.DeletionCliqueAdapters

def blockOwner {n q : Nat} (labels : List (Fin q)) (total : labels.length=n) (v : Fin n) : Fin q :=
  labels[v.val]'(by omega)

def inventory {n q : Nat} (p : Fan n) (d : Partition p q) : List (List (List Nat)) :=
  let fan := fun (mode : NPFormal.DeletionFan.Mode) => fun word =>
    let target := (fanWitnesses p d mode).encode word
    let again := (fanWitnesses p d mode).decode target
    [(List.finRange n).map (fun i => (again.val i).toNat),
      (NPFormal.DeletionFan.emittedVertices p).map (fun v => (target.val v).toNat)]
  let ports := fun word =>
    let target := (portWitnesses p d).encode word
    let again := (portWitnesses p d).decode target
    [(List.finRange n).map (fun i => (again.val i).toNat),
      (NPFormal.DeletionPorts.emittedArcs p).map (fun a => (target.val a).toNat)]
  (List.range (2^n)).filterMap fun bits =>
    let word := fun (i : Fin n) => bits.testBit i.val
    if h : coreCheck (q:=q) p word=true then
      let valid := (core_check_iff p word).mp h
      some (fan .forest ⟨word,valid⟩ ++ fan .oddCycle ⟨word,valid⟩ ++ ports ⟨word,valid⟩)
    else none

def positions {n : Nat} (p : Fan n) : List (List Nat) :=
  (emittedEdges p).map fun (a,b) => [label p a,label p b]

example : partitionCheck (input 2 [(0,1)] [1] (by decide))
    (blockOwner (n:=2) (q:=1) [0,0] (by decide))=false := by decide
'''

SAT_SOURCE = PORTS.replace('import DeletionPorts', 'import DeletionSatDecision') + r'''

open NPFormal NPFormal.DeletionSatSource

def graphShapes {n : Nat} (g : Fan n) : List (List (List Nat)) :=
  let fanLabel : DeletionFan.Vertex g → Nat
    | .inl v => v.val
    | .inr s => n+(((List.finRange g.edges.length).map g.width).take s.1.val).sum+s.2.val
  [[[(DeletionFan.emittedVertices g).length,(emittedVertices g).length]],
    (DeletionFan.emittedEdges g).map (fun (a,b) => [fanLabel a,fanLabel b]),
    (emittedEdges g).map (fun (a,b) => [label g a,label g b])]

def describeSat (p : CNF) : List (List (List Nat)) :=
  let target := output p
  let g := target.graph
  let decision := DeletionSatDecision.output p
  let forest := witnesses _ _ (fun f d => DeletionCliqueAdapters.fanWitnesses f d .forest) p
  let parity := witnesses _ _ (fun f d => DeletionCliqueAdapters.fanWitnesses f d .oddCycle) p
  let arced := witnesses _ _ DeletionCliqueAdapters.portWitnesses p
  let words := (List.range (2^p.n)).filterMap fun word =>
    let bits := fun (i : Fin p.n) => word.testBit i.val
    if h : (p.clauses.all fun row => row.any fun l => l.eval bits)=true then
      let original : Solutions satProblem p := ⟨bits,(PalomarBridge.satisfied_iff_all p bits).mpr h⟩
      let f := forest.encode original
      let o := parity.encode original
      let a := arced.encode original
      let decode := fun (b : Fin p.n → Bool) => (List.finRange p.n).map fun i => (b i).toNat
      let vs := DeletionFan.emittedVertices g
      some [[word],vs.map (fun v => (f.val v).toNat),vs.map (fun v => (o.val v).toNat),
        (emittedArcs g).map (fun e => (a.val e).toNat),
        decode (forest.decode f).val,decode (parity.decode o).val,decode (arced.decode a).val]
    else none
  [[[target.n,target.budget.toNat,if target.budget<0 then 1 else 0,
    if target.budget<0 then 0 else DeletionSatIsolation.unusedCount p]],
    g.edges.map (fun (a,b) => [a.val,b.val]),
    [(List.finRange g.edges.length).map g.width]] ++
    graphShapes g ++ graphShapes decision.graph ++ words
'''


TAGGED = PORTS + r'''

open NPFormal

def describeTagged {n : Nat} (p : CNF) (g : Fan n) (f k dead : Nat) {W : (Arc g → Bool) → Prop}
    (codec : WitnessEquiv {w // W w} (Solutions satProblem p × Fin f)) : List (List (List Nat)) :=
  let models := (List.range (2^p.n)).flatMap fun id =>
    let bits := fun (i : Fin p.n) => id.testBit i.val
    if h : (p.clauses.all fun row => row.any fun l => l.eval bits)=true then
      let source : Solutions satProblem p := ⟨bits,(PalomarBridge.satisfied_iff_all p bits).mpr h⟩
      (List.finRange f).map fun tag =>
        let target := codec.decode (source,tag)
        let decoded := codec.encode target
        [[id,tag.val,BitCodes.encode p.n decoded.1.val,decoded.2.val],
          (emittedArcs g).map (fun a => (target.val a).toNat)]
    else []
  [[[f,(emittedVertices g).length,k,dead]],
    (emittedEdges g).map (fun (a,b) => [label g a,label g b])] ++ models
'''

DIVISION = TAGGED.replace('import DeletionPorts', 'import DeletionSatDivision\nimport Lean.Data.Json') + r'''

def describeDivision (p : CNF) : List (List (List Nat)) :=
  let result := DeletionSatDecision.output p
  describeTagged p result.graph (DeletionSatDivision.factor p) result.budget.toNat
    (if result.budget<0 then 1 else 0) (DeletionSatDivision.witnesses p)
'''

MIXED_PORTS = TAGGED.replace('import DeletionPorts', 'import DeletionSatPortOptimum\nimport Lean.Data.Json') + r'''

def describeMixed (p : CNF) (doubled : List Nat) : List (List (List Nat)) :=
  if live : DeletionSatSource.Live p then
    let width : DeletionSatPortOptimum.Widths p := fun i => if doubled.contains i.val then 2 else 1
    let codec := DeletionSatPortOptimum.witnesses p live width (fun i => by
      dsimp [width]
      split <;> decide)
    describeTagged p (DeletionSatPortOptimum.layout p width) (2^DeletionSatPortOptimum.ThinCount p width)
      (DeletionSatPortOptimum.Budget p) 0 codec
  else []
'''

MIXED_FANS = FAN.replace('import DeletionFan', 'import DeletionSatFanOptimum\nimport Lean.Data.Json') + r'''

open NPFormal
open NPFormal.DeletionSatPortOptimum (Widths layout Budget)

def describeFanMixed (p : CNF) (doubled : List Nat) : List (List (List Nat)) :=
  if live : DeletionSatSource.Live p then
    let width : Widths p := fun i => if doubled.contains i.val then 2 else 1
    let g := layout p width
    let positions := emittedVertices g
    let rows := (List.range (2^p.n)).filterMap fun id =>
      let bits := fun (i : Fin p.n) => id.testBit i.val
      if h : (p.clauses.all fun row => row.any fun l => l.eval bits)=true then
        let source : Solutions satProblem p := ⟨bits,(PalomarBridge.satisfied_iff_all p bits).mpr h⟩
        let core := (DeletionSatSource.coreWitnesses p live).encode source
        let alternatives := (List.finRange g.edges.length).flatMap fun i =>
          if DeletionSatPortOptimum.marked p width i then
            [[i.val],positions.map (fun v => (DeletionFanSingle.splice (i,core.val (edge g i).2) core.val v).toNat)]
          else []
        some ([[id],positions.map (fun v => (extend core.val v).toNat)] ++ alternatives)
      else none
    [[[(emittedVertices g).length,(emittedEdges g).length,Budget p]],
      (emittedEdges g).map (fun (a,b) => [label g a,label g b])] ++ rows
  else []
'''

COUNTED_FANS = FAN.replace('import DeletionFan', 'import DeletionSatFanCounts\nimport Lean.Data.Json') + r'''

open NPFormal
open NPFormal.DeletionSatPortOptimum (Widths layout Budget)

def describeFanCounts (p : CNF) (doubled : List Nat) : List (List (List Nat)) :=
  if live : DeletionSatSource.Live p then
    let width : Widths p := fun i => if doubled.contains i.val then 2 else 1
    let positive (i : Fin (layout p width).edges.length) : 1≤width i := by
      dsimp [width]
      split <;> decide
    let g := layout p width
    let positions := emittedVertices g
    let count := SupportCompression.size (DeletionSatPortOptimum.islands p width).marked
    let forest := DeletionSatFanCounts.witnesses p live width positive .forest
    let parity := DeletionSatFanCounts.witnesses p live width positive .oddCycle
    let rows := (List.range (2^p.n)).flatMap fun id =>
      let bits := fun (i : Fin p.n) => id.testBit i.val
      if h : (p.clauses.all fun row => row.any fun l => l.eval bits)=true then
        let source : Solutions satProblem p := ⟨bits,(PalomarBridge.satisfied_iff_all p bits).mpr h⟩
        (List.finRange (3^count)).map fun tag =>
          let f := forest.decode (source,tag)
          let o := parity.decode (source,tag)
          let fw := forest.encode f
          let ow := parity.encode o
          [[id,tag.val,f.2.val,BitCodes.encode p.n fw.1.val,fw.2.val,o.2.val,BitCodes.encode p.n ow.1.val,ow.2.val],
            positions.map (fun v => (f.1.val v).toNat),positions.map (fun v => (o.1.val v).toNat)]
      else []
    [[[(emittedVertices g).length,(emittedEdges g).length,Budget p,count]],
      (emittedEdges g).map (fun (a,b) => [label g a,label g b])] ++ rows
  else []
'''


ONE_COPY_DECISION = FAN.replace('import DeletionFan', 'import DeletionSatFanDecision\nimport Lean.Data.Json') + r'''

open NPFormal

def describeFanDecision (p : CNF) (masks : List (List Nat)) : List (List (List Nat)) :=
  let target := DeletionSatDecision.output p
  let g := target.graph
  let dead := target.budget < 0
  let count := if dead then 0 else DeletionSatIsolation.unusedCount p
  let repairs := masks.map fun raw =>
    let core := fun (i : Fin target.n) => raw[i.val]?.getD 0 == 1
    (List.finRange target.n).map fun i => (TightCoverBudget.repair g.edges core i).toNat
  [[[(emittedVertices g).length,target.budget.toNat, if dead then 1 else 0,count]],
    g.edges.map (fun (a,b) => [a.val,b.val]),
    (emittedEdges g).map (fun (a,b) => [label g a,label g b]),repairs]
'''


def layouts(kind):
    edge = Graph(2, ((0, 1),), False)
    triangle = Graph(3, ((0, 1), (0, 2), (1, 2)), False)
    for graph, budget, exact in (
        (Graph(0, (), False), 0, True),
        (Graph(2, (), False), 0, True),
        (edge, 0, True),
        (edge, 1, False),
        (edge, 1, True),
        (triangle, 2, True),
    ):
        copies = 2 if exact and budget > 0 else 1
        yield graph, (copies,) * len(graph.edges), from_cover(graph, budget, kind, exact=exact)
    for source in (CNF(1, ((1,),)), CNF(2, ((1,),)), CNF(2, ((1, 2),))):
        layout = tuple_layout(source)
        graph = layout.graph
        counts = tuple(2 if len(graph.adjacency[a]) == len(graph.adjacency[b]) == 1 else 1
                       for a, b in graph.edges)
        yield graph, counts, from_local_tuple_layout(layout, kind)


def replay(lean, work, ports):
    kind = 'directed-feedback-arc-set' if ports else 'feedback-vertex-set'
    candidates = list(layouts(kind))
    expressions = [f'describe (input {graph.nvertices} {list(graph.edges)} {list(width)} (by decide))'
                   for graph, width, _ in candidates]
    path = work / 'GraphFixtures.lean'
    fixture = PORTS if ports else FAN
    main = '\ndef main : IO Unit := do\n  IO.println (repr [CASES])\n'
    path.write_text(fixture + main.replace('CASES', ',\n    '.join(expressions)), encoding='utf-8')
    actual = json.loads(lean('--run', path.name))
    assert len(actual) == len(candidates)
    masks = 0
    for (source, _, layout), (sizes, vertices, edges, words) in zip(candidates, actual):
        target = layout.target.graph
        assert sizes == [[target.nvertices, len(target.edges)]]
        assert vertices == [list(range(target.nvertices))]
        assert sorted(tuple(edge) for edge in edges) == list(target.edges)
        positions = {tuple(edge): i for i, edge in enumerate(edges)}
        order = [positions[edge] for edge in target.edges] if ports else range(target.nvertices)
        assert len(words) == 1 << source.nvertices
        for value, word in enumerate(words):
            core = tuple(bool(value & (1 << i)) for i in range(source.nvertices))
            assert tuple(word[i] for i in order) == layout.extend(core)
        masks += len(words)
    return {'layouts': len(candidates), 'core_words': masks}


def replay_tags(lean, work):
    fixture = work / 'ArcTagFixtures.lean'
    fixture.write_text(TAGS, encoding='utf-8')
    edges, words, decoded = json.loads(lean('--run', fixture.name))
    result = from_local_tuples_with_arc_division(tuple_layout(CNF(1, ())))
    target = result.layout.target
    order = {tuple(edge): i for i, edge in enumerate(edges)}
    assert sorted(order) == list(target.graph.edges)
    assert len(order) == len(words) == len(decoded) == 4 and result.factor == 2
    for word, decoded_bits, (side, tag) in zip(words, decoded,
                                              ((False, 0), (False, 1), (True, 0), (True, 1))):
        mask = tuple(bool(word[order[edge]]) for edge in target.graph.edges)
        cover = (not side, side)
        assert decoded_bits == [side, tag] and target.accepts(mask)
        assert result.encode(cover, tag) == mask
        assert result.decode(mask) == (cover, tag)
    return {'isolated_tag_words': len(words)}


def replay_cliques(lean, work):
    from .check_tight_cover import target_census

    sources = (CNF(0, ()), CNF(1, ()), CNF(1, ((1,),)), CNF(2, ((1,),)),
               CNF(1, ((1,), (-1,))), CNF(2, ((1, 2),)))
    kinds = ('feedback-vertex-set', 'odd-cycle-transversal', 'directed-feedback-arc-set')
    rows = []
    fixture = work / 'CliqueFixtures.lean'
    for i, source in enumerate(sources):
        layout = tuple_layout(source)
        graph = layout.graph
        clauses, choices = local_choices(source)
        owner = [j for j in range(source.nvars) for _ in range(2)]
        owner.extend(source.nvars + j for j, (_, rows) in enumerate(choices) for _ in rows)
        assert len(owner) == graph.nvertices and layout.independent_bound == source.nvars + len(clauses)
        width = [2 if len(graph.adjacency[a]) == len(graph.adjacency[b]) == 1 else 1 for a, b in graph.edges]
        lines = [
            CLIQUES, '\ndef main : IO Unit := do',
            f'  let p := input {graph.nvertices} {list(graph.edges)} {width} (by decide)',
            f'  let owner := blockOwner (n:={graph.nvertices}) (q:={layout.independent_bound}) {owner} (by decide)',
            '  let certificate := checkedPartition p owner (by decide +revert)',
            '  IO.println (repr (positions p :: inventory p certificate))',
        ]
        fixture.write_text('\n'.join(lines) + '\n', encoding='utf-8')
        print(f'Checking clique fixture {i+1} of {len(sources)}', flush=True)
        rows.append(json.loads(lean('--run', fixture.name)))
    compared = 0
    for source, (positions, *inventory) in zip(sources, rows):
        layout = tuple_layout(source)
        expected = {tuple(not bit for bit in layout.encode(word))
                    for word in product((False, True), repeat=source.nvars) if source.accepts(word)}
        for i, kind in enumerate(kinds):
            target = from_local_tuple_layout(layout, kind)
            if target.target.arcs:
                index = {tuple(edge): j for j, edge in enumerate(positions)}
                order = [index[edge] for edge in target.target.graph.edges]
            else:
                order = range(target.target.slots)
            decoded = set()
            encoded = set()
            for masks in inventory:
                core = tuple(map(bool, masks[2*i]))
                word = tuple(bool(masks[2*i+1][j]) for j in order)
                assert word == target.extend(core) and target.restrict(word) == core
                decoded.add(core)
                encoded.add(word)
            assert len(decoded) == len(encoded) == len(inventory)
            assert decoded == expected and encoded == target_census(target.target, independent=True)
            compared += len(encoded)
    isolated = tuple_layout(CNF(1, ()))
    excess = {}
    for kind, one_copy_count in zip(kinds, (3, 3, 4)):
        exact = from_local_tuple_layout(isolated, kind).target
        smaller = from_cover(isolated.graph, 1, kind, exact=False).target
        assert len(target_census(exact, independent=True)) == 2
        assert len(target_census(smaller, independent=True)) == one_copy_count
        assert smaller.graph.nvertices < exact.graph.nvertices
        assert len(smaller.graph.edges) < len(exact.graph.edges)
        excess[kind] = one_copy_count
    return {'source_profiles': len(sources), 'target_inventories': len(sources)*len(kinds),
            'accepted_words': compared, 'isolated_one_copy_counts': excess}


def source_case(source):
    rows = ', '.join('[' + ', '.join(f'⟨{abs(lit)-1}, {str(lit > 0).lower()}⟩' for lit in clause) + ']'
                     for clause in source.clauses)
    return f'(⟨{source.nvars}, [{rows}]⟩ : CNF)'


def replay_sat_source(lean, work):
    from np.families.deletions import oracle_work
    from .check_tight_cover import target_census

    ternaries = tuple(product((1, -1), (2, -2), (3, -3)))
    sources = (CNF(0, ()), CNF(1, ()), CNF(2, ()), CNF(0, ((),)), CNF(1, ((1,), ())),
               CNF(1, ((1,), (-1,))), CNF(2, ((1,),)), CNF(2, ((1, 2),)),
               CNF(2, ((1, 1, -2), (1, -2), (2, -2))), CNF(3, ((3, -2, 1),)), CNF(3, ternaries))
    kinds = ('feedback-vertex-set', 'odd-cycle-transversal', 'directed-feedback-arc-set')
    path = work / 'SatDeletionFixtures.lean'
    rows = []
    for index, source in enumerate(sources):
        fixture = SAT_SOURCE + f'\ndef main : IO Unit := IO.println (repr (describeSat {source_case(source)}))\n'
        path.write_text(fixture, encoding='utf-8')
        print(f'Checking normalized SAT fixture {index+1} of {len(sources)}', flush=True)
        rows.append(json.loads(lean('--run', path.name)))
    full_inventories = 0
    decision_inventories = 0
    compared = 0
    isolated_counts = {}

    def slots_in_order(target, shape):
        vertex_counts, undirected, directed = shape
        assert vertex_counts[0][int(target.arcs)] == target.graph.nvertices
        if target.arcs:
            order = {tuple(edge): i for i, edge in enumerate(directed)}
            assert len(order) == len(directed) and sorted(order) == list(target.graph.edges)
            return [order[e] for e in target.graph.edges]
        assert sorted(tuple(e) for e in undirected) == list(target.graph.edges)
        return range(target.slots)

    for source, row in zip(sources, rows, strict=True):
        header, edges, widths = row[:3]
        exact_shape, decision_shape, maps = row[3:6], row[6:9], row[9:]
        layout = tuple_layout(source)
        graph = layout.graph
        clauses, _ = local_choices(source)
        used = {abs(lit) for row in clauses for lit in row}
        unused = 0 if layout.contradiction else source.nvars-len(used)
        assert edges == [list(e) for e in graph.edges]
        assert widths == [[2 if len(graph.adjacency[a]) == len(graph.adjacency[b]) == 1 else 1
                           for a, b in graph.edges]]
        assert widths[0].count(2) == unused
        positive = {i for i in range(1 << source.nvars)
                    if source.accepts(tuple(bool(i & (1 << v)) for v in range(source.nvars)))}
        assert {row[0][0] for row in maps} == positive
        assert len(positive) == len(maps)
        for i, kind in enumerate(kinds):
            emitted = from_local_tuple_layout(layout, kind)
            target = emitted.target
            registered = threecnf_to_deletion(source, target_id=kind)
            assert registered.target == target
            assert header == [[graph.nvertices, max(0, target.threshold), int(target.threshold < 0), unused]]
            slots = slots_in_order(target, exact_shape)
            decision = from_cover(graph, target.threshold, kind, exact=False).target
            slots_in_order(decision, decision_shape)
            accepted = set()
            for (code,), *transcript in maps:
                bits = tuple(bool(code & (1 << v)) for v in range(source.nvars))
                bitmap = tuple(bool(transcript[i][j]) for j in slots)
                cover = tuple(not selected for selected in layout.encode(bits))
                assert bitmap == emitted.extend(cover) and target.accepts(bitmap)
                assert registered.encode(bits) == bitmap and registered.decode(bitmap) == bits
                assert tuple(map(bool, transcript[i+3])) == bits
                assert layout.decode(tuple(not selected for selected in emitted.restrict(bitmap))) == bits
                accepted.add(bitmap)
            assert len(accepted) == len(positive)
            if oracle_work(target, 40_000) <= 40_000:
                assert accepted == target_census(target, independent=True)
                full_inventories += 1
            if oracle_work(decision, 40_000) <= 40_000:
                relaxed = target_census(decision, independent=True)
                assert bool(relaxed) == bool(accepted) and len(relaxed) >= len(accepted)
                if source == CNF(1, ()):
                    assert len(accepted) == 2 < len(relaxed)
                    isolated_counts[kind] = len(relaxed)
                decision_inventories += 1
            compared += len(accepted)
    return {'source_profiles': len(sources), 'target_profiles': len(sources)*len(kinds),
            'complete_target_inventories': full_inventories, 'accepted_words': compared,
            'decision_target_profiles': len(sources)*len(kinds), 'decision_inventories': decision_inventories,
            'isolated_one_copy_counts': isolated_counts}


def mixed_cases():
    two_free = CNF(2, ())
    return tuple((two_free, doubled) for doubled in ((), (0,), (1,), (0, 1))) + (
        (CNF(3, ((1, -1), (2, 2))), (0,)), (CNF(1, ((1,),)), (1,)),
        (CNF(2, ((1,), (-1,))), ()), (CNF(0, ()), ()),
    )


def fan_fixture(lean, work, template, command, cases):
    fixture = work / 'MixedFanFixtures.lean'
    calls = (f'{command} {source_case(p)} {list(doubled)}' for p, doubled in cases)
    fixture.write_text(template + '\ndef main : IO Unit := do\n' +
                       ''.join(f'  IO.println (Lean.toJson ({call})).compress\n' for call in calls),
                       encoding='utf-8')
    return [json.loads(row) for row in lean('--run', fixture.name).splitlines()]


def replay_fan_optimum(lean, work):
    from .check_tight_cover import target_census

    cases = mixed_cases()
    rows = fan_fixture(lean, work, MIXED_FANS, 'describeFanMixed', cases)
    ordinary = 0
    alternatives = 0
    counts = []
    kinds = ('feedback-vertex-set', 'odd-cycle-transversal')
    for (source, doubled_ids), (header, edges, *records) in zip(cases, rows, strict=True):
        local = tuple_layout(source)
        graph = local.graph
        budget = graph.nvertices - local.independent_bound
        base_edges = graph.edges
        doubled = {base_edges[i] for i in doubled_ids}
        isolated = set(isolated_pairs(graph))
        offsets = {i: graph.nvertices + i + sum(j < i for j in doubled_ids)
                   for i, e in enumerate(base_edges) if e in isolated and e not in doubled}
        models = {}
        for i in range(1 << source.nvars):
            assignment = tuple(bool(i & (1 << v)) for v in range(source.nvars))
            if source.accepts(assignment):
                models[i] = assignment
        assert len(records) == len(models) and {record[0][0] for record in records} == set(models)
        measured = []
        for kind in kinds:
            emitted = emit_cover_layout(graph, budget, kind, doubled)
            target = emitted.target
            exact = threecnf_to_deletion(source, target_id=kind).target
            assert header == [[target.graph.nvertices, len(target.graph.edges), target.threshold]]
            assert sorted(tuple(e) for e in edges) == list(target.graph.edges)
            inventory = target_census(target, independent=True)
            exact_count = len(target_census(exact, independent=True))
            assert exact_count == len(models)
            assert len(inventory) * 2**len(offsets) == exact_count * 3**len(offsets)
            if exact_count and offsets:
                assert len(inventory) > exact_count and len(inventory) % exact_count != 0
            for (source_id,), mask, *extras in records:
                core = tuple(not b for b in local.encode(models[source_id]))
                standard = emitted.extend(core)
                assert tuple(map(bool, mask)) == standard and standard in inventory
                ordinary += 1
                assert len(extras) == 2 * len(offsets)
                assert {index[0] for index in extras[::2]} == offsets.keys()
                for (i,), bits in zip(extras[::2], extras[1::2], strict=True):
                    a, b = base_edges[i]
                    alt = list(standard)
                    alt[a] = alt[b] = False
                    alt[offsets[i]] = True
                    alternative = tuple(alt)
                    assert tuple(map(bool, bits)) == alternative and alternative in inventory
                    alternative_core = emitted.restrict(alternative)
                    assert alternative != standard and not alternative_core[a] and not alternative_core[b]
                    alternatives += 1
            measured.append(len(inventory))
        counts.append(measured)
    return {'source_profiles': len(cases), 'complete_target_inventories': len(cases)*len(kinds),
            'complete_exact_inventories': len(cases)*len(kinds), 'ordinary_witness_checks': ordinary,
            'extra_witness_checks': alternatives, 'target_counts': counts}


def replay_fan_counts(lean, work):
    from .check_tight_cover import target_census

    cases = mixed_cases()
    rows = fan_fixture(lean, work, COUNTED_FANS, 'describeFanCounts', cases)
    kinds = ('feedback-vertex-set', 'odd-cycle-transversal')
    mapped = 0
    ratios = []
    for (source, doubled_ids), (header, edges, *records) in zip(cases, rows, strict=True):
        local = tuple_layout(source)
        graph = local.graph
        budget = graph.nvertices - local.independent_bound
        doubled = {graph.edges[i] for i in doubled_ids}
        isolated = set(isolated_pairs(graph))
        slots = [(a, b, graph.nvertices + i + sum(j < i for j in doubled_ids))
                 for i, (a, b) in enumerate(graph.edges) if (a, b) in isolated and (a, b) not in doubled]
        binary = 2**len(slots)
        ternary = 3**len(slots)
        assignments = {}
        for i in range(1 << source.nvars):
            word = tuple(bool(i & (1 << v)) for v in range(source.nvars))
            if source.accepts(word):
                assignments[i] = tuple(not keep for keep in local.encode(word))
        assert {(row[0][0], row[0][1]) for row in records} == {
            (i, tag) for i in assignments for tag in range(ternary)}
        assert len(records) == len(assignments)*ternary
        for column, kind in enumerate(kinds, start=1):
            emitted = emit_cover_layout(graph, budget, kind, doubled)
            target = emitted.target
            assert header == [[target.graph.nvertices, len(target.graph.edges), target.threshold, len(slots)]]
            assert sorted(tuple(e) for e in edges) == list(target.graph.edges)
            product_masks = set()
            for record in records:
                (source_id, tag, f, fs, ft, o, os, ot) = record[0]
                assert (fs, ft, os, ot) == (source_id, tag, source_id, tag)
                core = assignments[source_id]
                expected = list(emitted.extend(core))
                binary_code = 0
                remaining = tag
                for i, (a, b, satellite) in enumerate(slots):
                    remaining, digit = divmod(remaining, 3)
                    expected[a], expected[b], expected[satellite] = (digit == 0, digit == 1, digit == 2)
                    binary_code += core[b] << i
                mask = tuple(map(bool, record[column]))
                assert mask == tuple(expected) and f == o == binary_code
                product_masks.add((mask, binary_code))
            exact = threecnf_to_deletion(source, target_id=kind).target
            assert len(target_census(exact, independent=True)) == len(assignments)
            actual = target_census(target, independent=True)
            assert product_masks == {(mask, bits) for mask in actual for bits in range(binary)}
            assert len(product_masks) == len(records) == len(actual)*binary
            assert divmod(len(actual)*binary, ternary) == (len(assignments), 0)
            if assignments and slots:
                assert len(actual) > len(assignments) and len(actual) % len(assignments) != 0
            mapped += len(records)
        ratios.append([binary, ternary])
    return {'source_profiles': len(cases), 'complete_target_inventories': len(cases)*len(kinds),
            'complete_exact_inventories': len(cases)*len(kinds), 'tagged_round_trips': mapped,
            'source_multipliers_and_divisors': ratios}


def replay_fan_decision(lean, work):
    from np.lab import oracle_models

    sources = (CNF(0, ()), CNF(1, ()), CNF(2, ()), CNF(3, ((2,),)),
               CNF(2, ((1, -2),)), CNF(2, ((1,), (-1,))),
               CNF(2, ((1, -1), (2, 2), (2,))), CNF(1, ((),)))
    cases = []
    for source, kind in product(sources, ('feedback-vertex-set', 'odd-cycle-transversal')):
        reduction = threecnf_to_deletion(source, target_id=kind, fan_decision=True)
        cases.append((source, reduction, sorted(oracle_models(reduction.target))))
    fixture = work / 'FanDecisionFixtures.lean'
    fixture.write_text(ONE_COPY_DECISION + '\ndef main : IO Unit := do\n' + ''.join(
        f'  IO.println (Lean.toJson (describeFanDecision {source_case(p)} '
        f'{[list(map(int, mask)) for mask in masks]})).compress\n'
        for p, _, masks in cases), encoding='utf-8')
    rows = (json.loads(row) for row in lean('--run', fixture.name).splitlines())
    sections = decoded_total = strict = 0
    for (p, reduction, masks), (header, base, edges, repairs) in zip(cases, rows, strict=True):
        target = reduction.target
        [[vertices, bound, dead, unused]] = header
        assert (vertices, bound, dead) == (target.slots, max(target.threshold, 0), int(target.threshold < 0))
        assert sorted(tuple(e) for e in edges) == list(target.graph.edges)
        layout = tuple_layout(p)
        assert base == [list(e) for e in layout.graph.edges]
        expected = set(oracle_models(p))
        decoded = set()
        for mask, repair in zip(masks, repairs, strict=True):
            assert len(repair) == layout.graph.nvertices
            source = layout.decode(tuple(not bit for bit in repair))
            assert reduction.decode(mask) == source
            decoded.add(source)
        assert decoded == expected
        for source in expected:
            mask = reduction.encode(source)
            assert mask in masks and reduction.decode(mask) == source
        assert len(masks) * 2**unused == len(expected) * 3**unused
        sections += len(expected)
        decoded_total += len(masks)
        strict += len(masks) > len(expected)
    return dict(complete_inventories=len(cases), forward_sections=sections,
                lean_core_repairs=decoded_total, strict_cases=strict)


def replay_division(lean, work, *, mixed=False):
    from np.families.deletions import oracle_work
    from np.reductions import count_factor, decode_with_tag, encode_with_tag
    from .check_tight_cover import target_census

    if mixed:
        cases = mixed_cases()
        commands = (f'describeMixed {source_case(p)} {list(doubled)}' for p, doubled in cases)
    else:
        sources = (CNF(0, ()), CNF(1, ()), CNF(2, ()), CNF(3, ()), CNF(3, ((2,),)),
                   CNF(2, ((1, -2),)), CNF(2, ((1,), (-1,))), CNF(1, ((),)))
        cases = tuple((p, ()) for p in sources)
        commands = (f'describeDivision {source_case(p)}' for p in sources)
    fixture = work / 'DivisionFixtures.lean'
    fixture.write_text((MIXED_PORTS if mixed else DIVISION) + '\ndef main : IO Unit := do\n' +
                       ''.join(f'  IO.println (Lean.toJson ({command})).compress\n' for command in commands),
                       encoding='utf-8')
    raw = [json.loads(row) for row in lean('--run', fixture.name).splitlines()]
    complete = 0
    strict = 0
    words = 0
    exact_inventories = 0
    larger_exact = 0
    factors = []
    for (source, doubled), (header, edges, *records) in zip(cases, raw, strict=True):
        layout = tuple_layout(source)
        result = from_local_tuples_with_arc_division(layout, doubled=(layout.graph.edges[i] for i in doubled))
        target = result.layout.target
        production = None if mixed else threecnf_to_deletion(
            source, target_id='directed-feedback-arc-set', arc_division=True
        )
        if production is not None:
            assert production.target == target and count_factor(production) == result.factor
        assert header == [[result.factor, target.graph.nvertices, max(0, target.threshold), int(target.threshold < 0)]]
        positions = {tuple(edge): i for i, edge in enumerate(edges)}
        assert len(positions) == len(edges) and sorted(positions) == list(target.graph.edges)
        order = [positions[edge] for edge in target.graph.edges]
        accepted = set()
        observed = set()
        for (source_id, tag, decoded_id, decoded_tag), mask in records:
            bits = tuple(bool(source_id & (1 << v)) for v in range(source.nvars))
            assert source.accepts(bits) and (source_id,tag) == (decoded_id,decoded_tag)
            core = tuple(not bit for bit in layout.encode(bits))
            word = tuple(bool(mask[i]) for i in order)
            assert target.accepts(word) and result.encode(core, tag) == word
            assert result.decode(word) == (core, tag)
            if production is not None:
                assert encode_with_tag(production, bits, tag) == word
                assert decode_with_tag(production, word) == (bits, tag)
            accepted.add(word)
            observed.add((source_id,tag))
        source_words = {i for i in range(1 << source.nvars)
                        if source.accepts(tuple(bool(i & (1 << v)) for v in range(source.nvars)))}
        assert observed == {(i,tag) for i in source_words for tag in range(result.factor)}
        assert len(accepted) == len(observed) == len(records) == len(source_words)*result.factor
        assert len(accepted)//result.factor == len(source_words)
        if oracle_work(target, 40_000) <= 40_000:
            assert target_census(target, independent=True) == accepted
            complete += 1
        exact = threecnf_to_deletion(source, target_id='directed-feedback-arc-set').target
        assert exact.threshold == target.threshold
        if oracle_work(exact, 40_000) <= 40_000:
            assert len(target_census(exact, independent=True)) == len(source_words)
            exact_inventories += 1
        sizes = target.graph.nvertices, len(target.graph.edges)
        reference = exact.graph.nvertices, len(exact.graph.edges)
        if sizes < reference:
            assert result.factor > 1 and all(a < b for a, b in zip(sizes, reference, strict=True))
        if source_words and result.factor > 1:
            assert len(accepted) > len(source_words)
            strict += sizes < reference
        elif source_words and sizes > reference:
            larger_exact += 1
        factors.append(result.factor)
        words += len(records)
    return {'source_profiles': len(cases), 'complete_target_inventories': complete,
            'complete_exact_inventories': exact_inventories, 'larger_exact_cases': larger_exact,
            'strict_positive_cases': strict, 'tagged_round_trips': words, 'factors': factors}


def local_proof_closure(modules, source_roots):
    """Topologically order project modules without reading a shared build directory."""
    ordered = {}
    visiting = set()

    def visit(module):
        if module in ordered:
            return
        if module in visiting:
            raise ValueError(f'cyclic Lean import: {module}')
        relative = Path(*module.split('.')).with_suffix('.lean')
        for root in source_roots:
            source = root / relative
            if source.is_file():
                break
        else:
            if module.split('.')[0] not in ('Init', 'Lean', 'Std', 'Lake'):
                raise FileNotFoundError(f'Lean proof source not found: {module}')
            return
        visiting.add(module)
        text = source.read_text(encoding='utf-8-sig')
        for imports in re.findall(r'^(?:public )?import\s+([^\n]+)', text, re.M):
            for dependency in imports.split('--', 1)[0].split():
                visit(dependency)
        visiting.remove(module)
        ordered[module] = (root, source)

    for module in modules:
        visit(module)
    return tuple(ordered.values())


def compile_proof_closure(executable, work, closure):
    """Build from the pinned standard library and the explicit source closure."""
    environment = dict(os.environ, LEAN_PATH=str(work))
    for root, source in closure:
        relative = source.relative_to(root)
        output = work / relative.with_suffix('.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run([str(executable), '-j', '1', '-s', '8192', '-o',
                                 str(output), str(relative)], cwd=root, env=environment,
                                capture_output=True, encoding='utf-8', timeout=120)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--ports', action='store_true', help='audit directed port graphs')
    mode.add_argument('--cliques', action='store_true', help='audit clique-protected heterogeneous bundles')
    mode.add_argument('--sat-source', action='store_true', help='audit the complete SAT-side bundle certificate and codecs')
    mode.add_argument('--division', action='store_true', help='audit the uniform multi-component division codec')
    mode.add_argument('--port-optimum', action='store_true', help='audit exact size lower bounds with mixed port widths')
    mode.add_argument('--fan-optimum', action='store_true', help='audit exact size lower bounds with mixed fan widths')
    mode.add_argument('--fan-counts', action='store_true', help='audit rational count recovery for mixed fan widths')
    mode.add_argument('--fan-decision', action='store_true', help='audit the one-copy production fan codecs')
    cli.add_argument('--memory-mb', type=int, help='override the process-tree cap in decimal MB')
    args = cli.parse_args()
    fans = args.fan_optimum or args.fan_counts or args.fan_decision
    tagged = args.division or args.port_optimum or fans
    uses_formal = args.cliques or args.sat_source or tagged
    default_cap = 1500 if args.sat_source else 1240 if tagged else 1140 if args.cliques else 700
    memory = limit_memory(default_cap if args.memory_mb is None else args.memory_mb)
    here = Path(__file__).resolve().parent
    root = here.parents[1]
    pin = root / 'formal/lean-toolchain'
    toolchain = pin.read_text(encoding='utf-8').strip().replace('/', '--').replace(':', '---')
    installed = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan')) / 'toolchains' / toolchain
    executable = installed / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    modules = ('TightCoverBudget', 'DeletionFan')
    selected = ('DeletionFan',)
    if uses_formal:
        modules += ('DeletionPorts', 'DeletionCliqueBudget', 'DeletionCliqueAdapters')
        if args.sat_source:
            selected = ('DeletionTupleGraph', 'DeletionSatSource', 'DeletionSatIsolationEdges',
                        'DeletionSatIsolation', 'DeletionSatDecision')
            modules += selected
        elif tagged:
            selected = ('DeletionPortInventory', 'DeletionPortSwitches', 'DeletionPortProduct', 'DeletionSatDivision')
            modules += ('DeletionArcTag', 'DeletionTupleGraph', 'DeletionSatSource', 'DeletionSatIsolationEdges',
                        'DeletionSatIsolation',
                        'DeletionSatDecision', *selected)
            if args.port_optimum or fans:
                optimum = ('DeletionPortLayout', 'DeletionSatPortOptimum')
                modules += optimum
                selected += optimum
            if fans:
                fan_modules = ('DeletionFanSingle', 'DeletionFanLayout', 'DeletionFanInventory', 'DeletionSatFanOptimum')
                modules += fan_modules
                selected = fan_modules
            if args.fan_counts or args.fan_decision:
                counted_fans = ('DeletionFanCells', 'DeletionFanCutTransport', 'DeletionFanState', 'DeletionFanProduct',
                                'DeletionSatFanCounts')
                modules += counted_fans
                selected = counted_fans
            if args.fan_decision:
                modules += ('DeletionSatFanDecision',)
                selected = ('DeletionSatDecision', 'DeletionSatFanCounts', 'DeletionSatFanDecision')
        else:
            selected = ('DeletionCliqueBudget', 'DeletionCliqueAdapters')
    elif args.ports:
        selected = ('DeletionPorts', 'DeletionArcTag')
        modules += selected
    proofs = [here / f'{module}.lean' for module in modules]
    isolated = args.fan_decision
    formal_root = root / 'formal'
    closure = local_proof_closure(modules, (here, formal_root, formal_root / 'vendor/palomar')) if isolated else ()
    inputs = [*proofs, pin, Path(__file__).resolve(), here / 'tight_cover.py',
              root / 'encodings/deletion_layout.py', root / 'transforms/deletions.py',
              root / 'encodings/local_tuples.py', root / 'families/deletions.py',
              root / 'graphs.py', root / 'classic.py', root / 'model.py']
    if uses_formal:
        inputs.extend((here / 'check_tight_cover.py', root / 'tests/test_deletion_native.py'))
    if isolated:
        inputs.extend(source for _, source in closure)
        inputs.append(root / 'encodings/deletion_sizes.py')
    elif uses_formal:
        canonical = root / 'formal/verification.json'
        inputs.append(canonical)
        formal_receipt = json.loads(canonical.read_text(encoding='utf-8'))
        assert formal_receipt['successful']
        for name, digest in formal_receipt['sha256'].items():
            if name.startswith('formal/') and name.endswith('.lean'):
                assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest, name
    if args.sat_source:
        inputs.extend((here / 'typed_routes.py', root / 'registry.py', root / 'routing.py', root / 'formulas.py',
                       root / 'routes.json', root / 'reductions.json', root / 'encodings/deletion_sizes.py'))
        inputs.extend(sorted((root / 'formal').glob('generate_*.py')))

    def hashes():
        return {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}

    before = hashes()
    forbidden = re.compile(r'\b(sorry|admit|sorryAx|native_decide)\b|\bdecide\s+\+native|^\s*(axiom|unsafe|partial)\b', re.M)
    audited = []
    typed_routes = []
    scratch = root / 'tmp'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='deletion-fan-lean-', dir=scratch) as temporary:
        work = Path(temporary)
        if isolated:
            compile_proof_closure(executable, work, closure)

        def lean(*arguments):
            paths = (work, formal_root / '.lake/build/lib/lean') if uses_formal and not isolated else (work,)
            run = subprocess.run([str(executable), '-j', '1', '-s', '8192', *arguments], cwd=work,
                                 env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths))), capture_output=True,
                                 encoding='utf-8', timeout=120)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            return run.stdout

        for source in proofs:
            text = source.read_text(encoding='utf-8')
            assert not forbidden.search(text), source.name
            if not isolated:
                (work / source.name).write_text(text, encoding='utf-8')
                lean('-o', f'{source.stem}.olean', source.name)
            if source.stem in selected:
                namespace = re.search(r'^namespace (\S+)', text, re.M)[1]
                declarations = re.findall(r'^(?:structure|inductive|abbrev|def|theorem) ([^\s{:]+)', text, re.M)
                audited.extend(f'{namespace}.{name}' for name in declarations)
        audit_imports = [modules[-1]]
        if args.sat_source:
            from np.registry import registry
            from np.routing import route_registry
            from .typed_routes import NAMESPACE, compile_routes

            code, declared, typed_routes = compile_routes(registry(), route_registry())
            assert not forbidden.search(code)
            (work / f'{NAMESPACE}.lean').write_text(code, encoding='utf-8')
            lean('-o', f'{NAMESPACE}.olean', f'{NAMESPACE}.lean')
            audited.extend(declared)
            audit_imports.append(NAMESPACE)
        audit_file = work / 'GraphAudit.lean'
        audit_file.write_text(''.join(f'import {name}\n' for name in audit_imports) +
                              ''.join(f'#print axioms {name}\n' for name in audited),
                              encoding='utf-8')
        log = lean(audit_file.name)
        pairs = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
        checked = {name: sorted(x.strip() for x in axioms.split(',') if x.strip()) for name, axioms in pairs}
        assert len(audited) == len(pairs) == len(checked) and set(audited) == set(checked)
        assert all(set(used) <= {'propext', 'Classical.choice', 'Quot.sound'} for used in checked.values())
        if args.sat_source:
            comparison = replay_sat_source(lean, work)
            comparison['typed_routes'] = len(typed_routes)
        elif args.fan_decision:
            comparison = replay_fan_decision(lean, work)
        elif args.fan_counts:
            comparison = replay_fan_counts(lean, work)
        elif args.fan_optimum:
            comparison = replay_fan_optimum(lean, work)
        elif tagged:
            comparison = replay_division(lean, work, mixed=args.port_optimum)
        elif args.cliques:
            comparison = replay_cliques(lean, work)
        else:
            comparison = replay(lean, work, args.ports)
            if args.ports:
                comparison.update(replay_tags(lean, work))
    assert hashes() == before
    result = {'successful': True, 'audited_declarations': checked, 'replay': comparison,
              'sha256': before, 'memory': memory, 'peak_job_commit_bytes': peak_memory()}
    if typed_routes:
        result['typed_route_ids'] = typed_routes
    kind = ('sat-source' if args.sat_source else 'fan-decision' if args.fan_decision else
            'fan-counts' if args.fan_counts else 'fan-optimum' if args.fan_optimum else
            'port-optimum' if args.port_optimum else 'division' if args.division else
            'cliques' if args.cliques else 'ports' if args.ports else 'fan')
    ledger = root / f'results/graph-deletion-{kind}-lean.json'
    ledger.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(f"Checked {len(checked)} declarations. Replay {comparison}. Peak bytes {peak_memory()}.")


if __name__ == '__main__':
    main()
