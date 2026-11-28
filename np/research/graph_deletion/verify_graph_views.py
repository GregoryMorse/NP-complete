"""Replay checked raw graph views on labeled deletion graphs."""

import hashlib
from itertools import combinations, product
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.encodings.deletion_layout import emit_cover_layout
from np.families.deletion_views import bidirected, fan, ports
from np.families.deletions import GraphDeletion
from np.families.independent_sets import clique_partition, indices
from np.graphs import Graph
from np.optimality.memory import limit_memory, peak_memory

from .check_tight_cover import target_census


FIXTURE = r'''
import DeletionFanParser
import Lean.Data.Json
open NPFormal.DeletionFan NPFormal.TightCoverBudget NPFormal.DeletionFanParser
open NPFormal.DeletionFanRaw (checkShape check_shape_iff rawMasks)

def describe {m : Nat} (raw : Edges (m+1)) (k q : Nat) (partition : Option (List (Fin (q+1)))) :
    List (List Nat) :=
  let owner := partition.map fun blocks => fun i : Fin (coreLabels raw).length => (blocks[i.val]?).getD 0
  let p := proposedFan raw
  let n := (coreLabels raw).length
  let label := names raw
  let admitted := checked raw k owner
  let masks := if admitted then (List.range (2^(m+1))).filter (fun code =>
    let w := fun (v : Fin (m+1)) => code.testBit v.val
    decide (selectedCount w≤k) && p.edges.all (fun (a,b) => w (label (.inl a)) || w (label (.inl b))))
    else []
  let restored := if ok : checkShape p raw label=true then
    let codec := rawMasks ((check_shape_iff p raw label).mp ok)
    masks.map fun id =>
      let again := codec.decode (codec.encode (fun (v : Fin (m+1)) => id.testBit v.val))
      (List.finRange (m+1)).foldl (fun bits v => if again v then bits+2^v.val else bits) 0
    else []
  [[admitted.toNat, (checkShape p raw label).toNat,
     (checkShape p raw (fun _ => 0)).toNat, (checkShape p (raw.drop 1) label).toNat],
    (coreLabels raw).map Fin.val, p.edges.map (fun (a,b) => a.val*n+b.val),
    (List.finRange p.edges.length).map p.width, masks, restored]
'''

BIDIRECTED = r'''
import DeletionBidirectedView
import Lean.Data.Json
open NPFormal.TightCoverBudget NPFormal.DeletionBidirectedView

def report (n : Nat) (arcs : Edges n) (budget : Int) : List (List Nat) :=
  let edges := base arcs
  let admitted := checked arcs
  let masks := if admitted then (List.range (2^n)).filter (fun code =>
    let w := fun (v : Fin n) => code.testBit v.val
    decide ((selectedCount w : Int)≤budget) && edges.all (fun (a,b) => w a || w b))
    else []
  [[admitted.toNat],edges.map (fun (a,b) => a.val*n+b.val),masks]
'''

PORTS = r'''
import DeletionPortParser
import Lean.Data.Json
open NPFormal.TightCoverBudget NPFormal.DeletionPortParser
open NPFormal.DeletionPortRaw (checkShape checked_shape arcEquiv)
open NPFormal.DeletionAsymmetricPorts (Arc costs width)

def describePorts (m : Nat) (raw : Edges m) (k q : Nat) (partition : Option (List (Fin (q+1))))
    (probes : List Nat) : List (List Nat) :=
  let owner := partition.map fun blocks => fun i : Fin (pairs raw).length => (blocks[i.val]?).getD 0
  let admitted := checked raw k owner
  if someArc : 0<raw.length then
    let l := layout raw
    let label := vertexName raw
    let arcID := arcName raw someArc
    let baseArcs := (base raw).map fun (a,b) => (arcID (.internal a),arcID (.internal b))
    let masks := if admitted then probes.filter (fun code =>
      let w := fun (a : Fin raw.length) => code.testBit a.val
      decide (selectedCount w≤k) && baseArcs.all (fun (a,b) => w a || w b))
      else []
    let roundTrips := if h : checkShape l raw label arcID=true then
      let bij := arcEquiv (checked_shape l raw label arcID h)
      let mapped := (List.finRange raw.length).map (fun i => (i.val,(bij.encode (bij.decode i)).val))
      masks.map fun code => mapped.foldl (fun bits (i,j) => if code.testBit j then bits+2^i else bits) 0
      else []
    let defaultVertex := (raw.get ⟨0,someArc⟩).1
    [[admitted.toNat, (checkShape l raw label arcID).toNat,
       (checkShape l raw (fun _ => defaultVertex) arcID).toNat,
       (checkShape l raw label (fun _ => ⟨0,someArc⟩)).toNat],
      (List.finRange (pairs raw).length).map (fun i => (arcID (.internal i)).val),
      (base raw).map (fun (a,b) => a.val*(pairs raw).length+b.val),
      (List.finRange (base raw).length).flatMap (fun i => [width l (i,false),width l (i,true)]),masks,roundTrips]
  else [[admitted.toNat,0,0,0],[],[],[],[],[]]
'''


def fixtures():
    edge = Graph(2, ((0, 1),), False)
    path = Graph(3, ((0, 1), (1, 2)), False)
    disjoint = Graph(4, ((0, 1), (2, 3)), False)
    kind = 'feedback-vertex-set'
    thick = emit_cover_layout(edge, 1, kind, edge.edges).target.graph
    thin = emit_cover_layout(edge, 1, kind, ()).target.graph
    protected = emit_cover_layout(path, 1, kind, ()).target.graph
    impossible = emit_cover_layout(disjoint, 1, kind, ()).target.graph
    relabel = (4, 0, 3, 2, 1)
    permuted = Graph(5, tuple((relabel[a], relabel[b]) for a, b in protected.edges), False)
    wide = Graph(5, ((0, 1), *((v, s) for v in (0, 1) for s in (2, 3, 4))), False)
    square = Graph(4, ((0, 1), (1, 2), (2, 3), (0, 3)), False)
    return (
        ('expensive_with_slack', wide, 2, None),
        ('tight_with_two_satellites', thick, 1, 'native'),
        ('tight_with_protection', protected, 1, 'native'),
        ('relabeled_protected', permuted, 1, 'native'),
        ('clique_floor_exceeds_budget', impossible, 1, 'native'),
        ('unprotected_thin', thin, 1, [0, 0]),
        ('slack_without_protection', thin, 2, [0, 0]),
        ('no_satellite', edge, 1, [0, 0]),
        ('cycle_has_no_fan', square, 1, None),
        ('zero_budget', thick, 0, None),
        ('wrong_clique', protected, 1, [0, 0, 0]),
    )


def owner_list(view):
    owner = [0] * len(view.original)
    for i, block in enumerate(clique_partition(view.conflicts, (1 << len(owner)) - 1)):
        for v in indices(block):
            owner[v] = i
    return owner


def replay_fans(lean, work):
    cases = fixtures()
    kinds = ('feedback-vertex-set', 'odd-cycle-transversal')
    commands = []
    for _, graph, budget, partition in cases:
        if partition == 'native':
            partition = owner_list(fan(GraphDeletion(graph, budget, kinds[0])))
        rows = ', '.join(f'({a},{b})' for a, b in graph.edges)
        q = max(partition) if partition else 0
        own = 'none' if partition is None else f'(some {partition})'
        commands.append(f'describe (m:={graph.nvertices-1}) [{rows}] {budget} {q} {own}')
    source = work / 'ParserFixtures.lean'
    source.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                      ''.join(f'  IO.println (Lean.toJson ({call})).compress\n' for call in commands),
                      encoding='utf-8')
    observed = [json.loads(row) for row in lean('--run', source.name).splitlines()]
    stats = []
    inventories = 0
    round_trips = 0
    for (name, graph, budget, _), (checks, original, edges, widths, codes, restored) in zip(cases, observed, strict=True):
        admitted, shape, duplicate, missing_edge = map(bool, checks)
        assert not duplicate and not missing_edge, name
        if name == 'wrong_clique':
            assert shape and not admitted, name
            stats.append({'fixture': name, 'admitted': False, 'counts': []})
            continue
        assert codes == restored
        round_trips += len(codes)
        counts = []
        for kind in kinds:
            target = GraphDeletion(graph, budget, kind)
            view = fan(target)
            assert admitted == (view is not None), (name, kind)
            if view is None:
                assert not codes
                continue
            assert shape and tuple(original) == view.original
            n = len(original)
            assert edges == [a*n+b for a, b in view.edges]
            groups = {tuple(sorted((original[a], original[b]))): 0 for a, b in view.edges}
            for v in view.free:
                groups[graph.adjacency[v]] += 1
            assert widths == list(groups.values())
            actual = target_census(target, independent=True)
            masks = {tuple(bool(i & (1 << v)) for v in range(graph.nvertices)) for i in codes}
            assert len(codes) == len(masks) == len(actual) == view.count(budget)
            assert masks == actual == set(view.models(budget))
            counts.append(len(masks))
            inventories += 1
        stats.append({'fixture': name, 'admitted': admitted, 'counts': counts})
    return {'profiles': len(cases), 'complete_raw_inventories': inventories,
            'label_round_trips': round_trips, 'checks': stats}


def replay_bidirected(lean, work):
    cases = []
    for n in range(4):
        possible = tuple((a, b) for a in range(n) for b in range(n) if a != b)
        for bits in product((False, True), repeat=len(possible)):
            graph = Graph(n, tuple(e for e, flag in zip(possible, bits) if flag), True)
            cases.extend((graph, k) for k in range(-1, n+1))
    cases.append((Graph(5, ((0, 1), (1, 0), (2, 3), (3, 2)), True), 3))
    calls = []
    for graph, k in cases:
        arcs = ', '.join(f'({a},{b})' for a, b in graph.edges)
        calls.append(f'report {graph.nvertices} [{arcs}] ({k})')
    calls.append('report 1 [(0,0)] 1')
    source = work / 'BidirectedFixtures.lean'
    records = []
    batch_size = 80
    for start in range(0, len(calls), batch_size):
        batch = calls[start:start+batch_size]
        source.write_text(BIDIRECTED + '\ndef main : IO Unit := do\n' +
                          ''.join(f'  IO.println (Lean.toJson ({call})).compress\n' for call in batch),
                          encoding='utf-8')
        records.extend(json.loads(row) for row in lean('--run', source.name).splitlines())
    *rows, loop = records
    assert loop == [[0], [], []]
    inventories = 0
    for (graph, budget), ([admitted], base, codes) in zip(cases, rows, strict=True):
        target = GraphDeletion(graph, budget, 'directed-feedback-vertex-set')
        view = bidirected(target)
        assert bool(admitted) == (view is not None)
        if view is None:
            assert not codes
            continue
        n = graph.nvertices
        assert base == [a*n+b for a, b in view.edges]
        masks = {tuple(bool(i & (1 << v)) for v in range(n)) for i in codes}
        actual = target_census(target, independent=True)
        assert len(masks) == len(codes) == len(actual) == view.count(budget)
        assert masks == actual == set(view.models(budget))
        inventories += 1
    return {'profiles': len(cases), 'complete_raw_inventories': inventories, 'loop_rejected': True}


def raw_ports(n, edges, overrides=None):
    overrides = overrides or {}
    raw = [(2*i, 2*i+1) for i in range(n)]
    next_vertex = 2*n
    for a, b in edges:
        for u, v in ((a, b), (b, a)):
            direct, detours = overrides.get((u, v), (True, 0))
            if direct:
                raw.append((2*u+1, 2*v))
            for _ in range(detours):
                raw.extend(((2*u+1, next_vertex), (next_vertex, 2*v)))
                next_vertex += 1
    return Graph(next_vertex, tuple(raw), True)


def port_fixtures():
    edge = ((0, 1),)
    cycle = ((0, 1), (0, 3), (1, 2), (2, 3))
    pendant = raw_ports(3, ((0, 1), (1, 2)))
    redirected = raw_ports(4, cycle, {(0, 1): (False, 1), (1, 0): (True, 1)})
    relabeled = Graph(pendant.nvertices, tuple((5-a, 5-b) for a, b in pendant.edges), True)
    wide_asymmetric = raw_ports(2, edge, {(0, 1): (True, 3), (1, 0): (False, 3)})
    return (
        ('path_only', raw_ports(2, edge, {(0, 1): (False, 2), (1, 0): (False, 2)}), 1, None),
        ('expensive_asymmetric_with_slack', wide_asymmetric, 2, None),
        ('mixed_asymmetric_protected', redirected, 2, 'native'),
        ('pendant', pendant, 1, 'native'),
        ('relabeled_pendant', relabeled, 1, 'native'),
        ('clique_floor_exceeds_budget', raw_ports(4, tuple(combinations(range(4), 2))), 1, 'native'),
        ('missing_direction', raw_ports(4, cycle, {(0, 1): (False, 0)}), 2, None),
        ('unit_degree_cycle_without_seed', raw_ports(2, edge), 1, [0, 0]),
        ('slack_width_equals_budget', wide_asymmetric, 3, [0, 0]),
        ('malformed_port_endpoint', Graph(6, pendant.edges + ((1, 3),), True), 1, None),
        ('zero_budget', pendant, 0, None),
        ('no_arcs', Graph(0, (), True), 1, None),
        ('wrong_clique', redirected, 2, [0, 0, 0, 0]),
    )


def replay_ports(lean, work):
    cases = port_fixtures()
    calls = []
    for name, graph, budget, partition in cases:
        view = ports(GraphDeletion(graph, budget, 'directed-feedback-arc-set'))
        if partition == 'native':
            partition = owner_list(view)
        raw = ', '.join(f'({a},{b})' for a, b in graph.edges)
        q = max(partition) if partition else 0
        owner = 'none' if partition is None else f'(some {partition})'
        words = []
        if view is not None and name != 'wrong_clique':
            words = [sum(1 << i for i in cuts) for size in range(min(len(graph.edges), budget)+1)
                     for cuts in combinations(range(len(graph.edges)), size)]
        calls.append(f'describePorts {graph.nvertices} [{raw}] {budget} {q} {owner} {words}')
    source = work / 'PortParserFixtures.lean'
    source.write_text(PORTS + '\ndef main : IO Unit := do\n' +
                      ''.join(f'  IO.println (Lean.toJson ({call})).compress\n' for call in calls),
                      encoding='utf-8')
    observed = [json.loads(row) for row in lean('--run', source.name).splitlines()]
    inventories = 0
    round_trips = 0
    stats = []
    for (name, graph, budget, _), (flags, internal, base, widths, codes, restored) in zip(cases, observed, strict=True):
        accepted, shape, duplicate_vertex, duplicate_arc = map(bool, flags)
        assert not duplicate_vertex and not duplicate_arc, name
        if name == 'wrong_clique':
            assert shape and not accepted, name
            stats.append({'fixture': name, 'admitted': False, 'count': None})
            continue
        target = GraphDeletion(graph, budget, 'directed-feedback-arc-set')
        view = ports(target)
        assert accepted == (view is not None), name
        if view is None:
            assert not codes
            row = {'fixture': name, 'admitted': False, 'count': None}
            if name == 'slack_width_equals_budget':
                raw = target_census(target, independent=True)
                uncovered = sum(not any(mask[i] for i in internal) for mask in raw)
                assert shape and widths == [4, 3] and uncovered > 0
                row['raw_masks_missed_by_cover'] = uncovered
            stats.append(row)
            continue
        assert shape and internal == list(view.original)
        assert restored == codes
        pairs = [graph.edges[i] for i in internal]
        n = len(pairs)
        assert base == [a*n+b for a, b in view.edges]
        auxiliary_vertices = set(range(graph.nvertices)) - {v for pair in pairs for v in pair}
        arcs = set(graph.edges)
        directions = [(pairs[u][1], pairs[v][0]) for a, b in view.edges for u, v in ((a, b), (b, a))]
        measured = [int((u, v) in arcs) + sum((u, i) in arcs and (i, v) in arcs for i in auxiliary_vertices)
                    for u, v in directions]
        assert widths == measured
        masks = {tuple(bool(code & (1 << v)) for v in range(target.slots)) for code in codes}
        raw = target_census(target, independent=True)
        assert len(masks) == len(codes) == len(raw) == view.count(budget)
        assert masks == raw == set(view.models(budget))
        if n - max(owner_list(view)) - 1 == budget:
            assert all(not mask[i] for mask in raw for i in view.free)
        stats.append({'fixture': name, 'admitted': True, 'count': len(raw), 'direction_widths': measured})
        inventories += 1
        round_trips += len(codes)
    return {'profiles': len(cases), 'complete_raw_inventories': inventories,
            'arc_round_trips': round_trips, 'checks': stats}


def main():
    memory = limit_memory(1140)
    here = Path(__file__).resolve().parent
    root = here.parents[1]
    pin = root / 'formal/lean-toolchain'
    release = pin.read_text(encoding='utf-8').strip().replace('/', '--').replace(':', '---')
    elan = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    modules = ('TightCoverBudget', 'DeletionFan', 'DeletionPorts', 'DeletionCliqueBudget', 'DeletionCliqueAdapters',
               'DeletionArcTag', 'DeletionPortInventory', 'DeletionPortSwitches', 'DeletionPortProduct',
               'DeletionFanInventory', 'DeletionFanCells', 'DeletionFanCutTransport')
    selected = ('DeletionCoverGuard', 'DeletionGraphRelabel', 'DeletionFiniteLabels', 'DeletionFanRaw',
                'DeletionFanParser', 'DeletionBidirectedView', 'DeletionAsymmetricPorts',
                'DeletionPortRaw', 'DeletionPortParser')
    proofs = [here / f'{name}.lean' for name in (*modules, *selected)]
    formal = root / 'formal/verification.json'
    canonical = json.loads(formal.read_text(encoding='utf-8'))
    assert canonical['successful']
    for name, value in canonical['sha256'].items():
        if name.startswith('formal/') and name.endswith('.lean'):
            assert hashlib.sha256((root / name).read_bytes()).hexdigest() == value, name
    inputs = [*proofs, formal, pin, Path(__file__).resolve(), here / 'check_tight_cover.py',
              root / 'families/deletion_views.py', root / 'families/independent_sets.py',
              root / 'families/deletions.py', root / 'graphs.py', root / 'encodings/deletion_layout.py',
              root / 'tests/test_deletion_native.py', root / 'optimality/memory.py']

    def hashes():
        return {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}

    before = hashes()
    audited = []
    forbidden = re.compile(r'\b(sorry|admit|sorryAx|native_decide)\b|\bdecide\s+\+native|^\s*(axiom|unsafe|partial)\b', re.M)
    with TemporaryDirectory(prefix='deletion-fan-parser-', dir=root / 'tmp') as temporary:
        work = Path(temporary)
        paths = (work, root / 'formal/.lake/build/lib/lean')

        def lean(*args):
            run = subprocess.run([str(executable), '-j', '1', *args], cwd=work,
                                 env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths))), capture_output=True,
                                 text=True, encoding='utf-8', timeout=120)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            return run.stdout

        for proof in proofs:
            text = proof.read_text(encoding='utf-8')
            assert not forbidden.search(text), proof.name
            (work / proof.name).write_text(text, encoding='utf-8')
            lean('-o', f'{proof.stem}.olean', proof.name)
            if proof.stem in selected:
                declarations = re.findall(r'^(?:structure|inductive|abbrev|def|theorem) ([^\s{:]+)', text, re.M)
                audited.extend(f'NPFormal.{proof.stem}.{name}' for name in declarations)
        probe = work / 'ParserAudit.lean'
        probe.write_text('import DeletionFanParser\nimport DeletionBidirectedView\nimport DeletionPortParser\n' +
                         ''.join(f'#print axioms {name}\n' for name in audited),
                         encoding='utf-8')
        pairs = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                           lean(probe.name))
        axioms = {name: sorted(a.strip() for a in values.split(',') if a.strip()) for name, values in pairs}
        assert len(audited) == len(pairs) == len(axioms) and set(audited) == set(axioms)
        assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())
        comparison = {'fans': replay_fans(lean, work), 'bidirected': replay_bidirected(lean, work),
                      'ports': replay_ports(lean, work)}
    assert before == hashes()
    report = dict(successful=True, audited_declarations=axioms, replay=comparison, sha256=before,
                  memory=memory, peak_job_commit_bytes=peak_memory())
    (root / 'results/graph-deletion-graph-views-lean.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'Checked {len(axioms)} declarations. Replay {comparison}. Peak bytes {peak_memory()}.')


if __name__ == '__main__':
    main()
