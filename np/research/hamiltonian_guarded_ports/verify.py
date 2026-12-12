"""Audit directed guarded-tour proofs and independently enumerate small traces."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, islice, permutations, product
import json
from math import prod
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.graphs import Graph, GraphSize, brute_cycles, canonical_cycle, cycles
from np.hamiltonian import (_compact_cycle_selector, _orient_at_anchor, _port_graph, _port_path,
                            undirected_to_directed_bijective)
from np.reductions import Reduction
from np.optimality.memory import limit_memory, peak_memory
from np.research.graph_deletion.lean_replay import AXIOMS, DECLARATIONS, FORBIDDEN
from np.research.graph_deletion.verify_fan import compile_proof_closure, local_proof_closure


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ('GuardedRowIncidence', 'RowOrientation', 'TourDecoding',
           'SelectorTraversal', 'SelectorPrefix', 'SelectorLabels', 'SelectorGraph',
           'SelectorIncidence', 'SelectorSource', 'SelectorShapes', 'SelectorTourPorts',
           'SelectorExterior', 'SelectorSuffix', 'SelectorPathPositions', 'SelectorPathDecode',
           'SelectorSourceCycle', 'SelectorSourceWitnesses',
           'SelectorWalk', 'SelectorRowWord', 'SelectorTargetWord', 'SelectorEncode',
           'SelectorRowSuccessors', 'SelectorBijection', 'SelectorRoster', 'SelectorSizes',
           'CycleRooting', 'H07Complete', 'H07Selection')


def neighbors(word):
    before = dict(zip(word, word[-1:] + word[:-1], strict=True))
    after = dict(zip(word, word[1:] + word[:1], strict=True))
    return before, after


def replay():
    checks = dict(endpoint_words=0, endpoint_profiles=0, detour_words=0, optional_profiles=0,
                  mandatory_profiles=0, paired_visits=0, forward_bypasses=0, reverse_visits=0, external_clause_visits=0,
                  missing_input_guard_counterexamples=0, missing_output_guard_counterexamples=0)
    left, right, inner_left, inner_right, entry, exit_ = range(6)
    for tail in permutations(range(1, 6)):
        before, after = neighbors((left,) + tail)
        checks['endpoint_words'] += 1
        if not (before[left] in (inner_left, entry) and after[left] in (inner_left, exit_)
                and before[right] in (inner_right, entry) and after[right] in (inner_right, exit_)):
            continue
        assert inner_left in (before[left], after[left])
        assert inner_right in (before[right], after[right])
        assert ((before[left], after[left], before[right], after[right])
                in ((entry, inner_left, inner_right, exit_),
                    (inner_left, exit_, entry, inner_right)))
        checks['endpoint_profiles'] += 1

    enter, leave, before_guard, after_guard, clause, outer_a, outer_b = range(7)
    for tail in permutations(range(1, 7)):
        before, after = neighbors((enter,) + tail)
        checks['detour_words'] += 1
        if not (before[enter] in (before_guard, leave) and after[enter] in (before_guard, leave, clause)
                and before[leave] in (after_guard, enter, clause) and after[leave] in (after_guard, enter)):
            continue
        force_input = before_guard in (before[enter], after[enter])
        force_output = after_guard in (before[leave], after[leave])
        step_in = after[enter] == clause
        step_out = before[leave] == clause
        if force_input and force_output:
            assert step_in == step_out
            checks['optional_profiles'] += 1
            checks['mandatory_profiles'] += after[enter] != leave
            if before[enter] == before_guard:
                assert after[leave] == after_guard
                assert step_in or after[enter] == leave
                checks['paired_visits'] += step_in
                checks['forward_bypasses'] += not step_in
            else:
                assert after[enter] == before_guard and before[leave] == after_guard
                assert before[enter] == leave and after[leave] == enter
                checks['reverse_visits'] += 1
            checks['external_clause_visits'] += {before[clause], after[clause]} == {outer_a, outer_b}
        elif step_in != step_out:
            checks['missing_input_guard_counterexamples'] += not force_input and force_output
            checks['missing_output_guard_counterexamples'] += force_input and not force_output
    assert all(checks.values()), checks
    return checks


def check_layout(graph, layout, mandatory, checks):
    incoming = [set() for _ in range(graph.nvertices)]
    for source, target in graph.edges:
        incoming[target].add(source)
    outgoing = tuple(map(set, graph.adjacency))

    row_order = layout['row_order']
    for index, variable in enumerate(row_order):
        row = layout['rows'][variable]
        entry = 0 if index == 0 else layout['connectors'][index-1]
        exit_ = layout['terminal'] if index == len(row_order)-1 else layout['connectors'][index]
        for end, interior in ((row[0], row[1]), (row[-1], row[-2])):
            assert incoming[end] == {entry, interior}
            assert outgoing[end] == {interior, exit_}
            checks['emitted_endpoints'] += 1
        for position in range(3, len(row)-1, 3):
            guard = row[position]
            adjacent = {row[position-1], row[position+1]}
            assert incoming[guard] == outgoing[guard] == adjacent
            checks['emitted_separators'] += 1

        for slot, (index, positive) in enumerate(layout['occurrences'][variable]):
            start = 3 * slot + 1
            g, enter, leave, h = row[start-1:start+3]
            if not positive:
                g, enter, leave, h = h, leave, enter, g
            clause = layout['clause_vertices'][index]
            assert len({g, enter, leave, h, clause}) == 5
            assert incoming[enter] == {g, leave}
            assert outgoing[leave] == {h, enter}
            onward = {g, clause}
            arriving = {h, clause}
            if not mandatory:
                onward.add(leave)
                arriving.add(enter)
            assert outgoing[enter] == onward
            assert incoming[leave] == arriving
            checks['emitted_occurrences'] += 1


def prefix_selector_reference(graph):
    # Historical H07 emitter for the forced-row deletion and contraction claims.
    n, e = graph.nvertices, len(graph.edges)
    anchor, pairs = selector_input(graph)
    degree = len(graph.adjacency[anchor])
    p = len(pairs)
    zero = 1
    choices = tuple(range(2, p+2))
    constraints = [(zero, zero, -zero)]
    prefixes = []
    next_var, prefix = p+2, choices[0]
    for choice in choices[1:-1]:
        output = next_var
        next_var += 1
        constraints.append((prefix, choice, -output))
        prefixes.append((prefix, choice, output))
        prefix = output
    constraints.append((prefix, choices[-1], zero))
    base_relations = len(constraints)
    # A false choice consumes its entry and exit vertices inside its row.
    constraints.extend((-choice,) for choice in choices for _ in range(2))
    gadget, layout = _port_graph(list(range(1, next_var)), constraints, mandatory=True)
    entry_ports = layout["clause_vertices"][base_relations::2]
    exit_ports = layout["clause_vertices"][base_relations+1::2]
    external = {u: gadget.nvertices+i for i, u in enumerate(u for u in range(n) if u != anchor)}
    arcs = set(gadget.edges)
    arcs.remove((layout["terminal"], 0))
    for u, v in graph.edges:
        if anchor not in (u, v):
            arcs.update(((external[u], external[v]), (external[v], external[u])))
    for (u, v), enter, leave in zip(pairs, entry_ports, exit_ports):
        arcs.update(((layout["terminal"], enter), (enter, external[u]),
                     (external[v], leave), (leave, 0)))
    target = Graph(gadget.nvertices+n-1, tuple(arcs))
    predicted = GraphSize(n+24*p-3, 2*(e-degree)+51*p-6)

    def encode(cycle):
        if not graph.accepts(cycle):
            raise ValueError("invalid source cycle")
        traversal = _orient_at_anchor(tuple(cycle), anchor)
        selected = pairs.index((traversal[1], traversal[-1]))
        values = [None, False] + [i == selected for i in range(p)]
        for a, b, output in prefixes:
            values.append(values[a] or values[b])
        path = _port_path(layout, values)
        result = path + (entry_ports[selected],) + tuple(external[u] for u in traversal[1:]) + (exit_ports[selected],)
        if not target.accepts(result):
            raise AssertionError("selector encoder invariant failed")
        return result

    reverse_external = {v: u for u, v in external.items()}
    def decode(cycle):
        if not target.accepts(cycle):
            raise ValueError("invalid target cycle")
        traversal = (anchor,) + tuple(reverse_external[v] for v in cycle if v in reverse_external)
        result = canonical_cycle(traversal, directed=False)
        if not graph.accepts(result) or encode(result) != tuple(cycle):
            raise AssertionError("selector inverse/traversal invariant failed")
        return result

    return Reduction("H07", "undirected-hamiltonian-cycle", "directed-hamiltonian-cycle",
                     graph, target, "bijective", predicted, decode, encode,
                     layout | {"anchor": anchor, "degree": degree, "pairs": pairs,
                               "choices": choices, "prefixes": tuple(prefixes),
                               "entry_ports": entry_ports, "exit_ports": exit_ports,
                               "external": external, "base_relations": base_relations})


def replay_layouts():
    checks = dict(emitted_layouts=0, emitted_endpoints=0, emitted_separators=0,
                  emitted_occurrences=0, prefix_h07_layouts=0)
    cases = (
        ((), ()),
        ((1,), ()),
        ((1,), ((1,), (-1,))),
        ((1,), ((1, 1, -1),)),
        ((2, 1), ((1, -2, 1), (2,), (-2, -1))),
        ((3, 1, 2), ((1, -1, 2), (-2, 3, -3), (3,))),
        ((1, 2, 3), ((1, -1),)),
    )
    for row_order, constraints in cases:
        for mandatory in (False, True):
            graph, layout = _port_graph(row_order, constraints, mandatory=mandatory)
            check_layout(graph, layout, mandatory, checks)
            checks['emitted_layouts'] += 1
    for n in (5, 6):
        source = Graph(n, tuple(combinations(range(n), 2)), directed=False)
        reduction = prefix_selector_reference(source)
        check_layout(reduction.target, reduction.metadata, True, checks)
        checks['prefix_h07_layouts'] += 1
    return checks


def replay_row_directions():
    checks = dict(row_direction_words=0, row_direction_forward=0, row_direction_reverse=0)
    for tail in permutations(range(1, 7)):
        before, after = neighbors((0,) + tail)
        checks['row_direction_words'] += 1
        direction = []
        for g, left, right, h in ((0, 1, 2, 3), (3, 4, 5, 6)):
            forward = after[g] == left and before[h] == right
            reverse = before[g] == left and after[h] == right
            if forward or reverse:
                assert forward != reverse
                direction.append(forward)
        if len(direction) == 2:
            assert direction[0] == direction[1]
            checks['row_direction_forward'] += direction[0]
            checks['row_direction_reverse'] += not direction[0]
    assert all(checks.values()), checks
    return checks


def rooted_words(graph):
    """Enumerate the directed target directly for the small closed-clause cases."""
    def extend(path, used):
        if len(path) == graph.nvertices:
            if 0 in graph.adjacency[path[-1]]:
                yield path
            return
        for u in graph.adjacency[path[-1]]:
            if u not in used:
                yield from extend(path + (u,), used | {u})

    return extend((0,), {0})


def replay_clauses():
    checks = dict(whole_clause_layouts=0, full_optional_tours=0, full_mandatory_tours=0)
    cases = (
        ((), ()),
        ((), ((),)),
        ((1,), ()),
        ((1,), ((1, 1, -1),)),
        ((1,), ((-1,), (1,))),
        ((2, 1), ((1, -2, 1), (2,), (-2, -1))),
        ((1, 2), ((1, 1), (2, -2))),
        ((1, 2), ((1,), (), (-2,))),
    )
    for row_order, clauses in cases:
        for mandatory in (False, True):
            target, layout = _port_graph(row_order, clauses, mandatory=mandatory)
            expected = Counter()
            for bits in product((False, True), repeat=len(row_order)):
                values = dict(zip(row_order, bits, strict=True))
                choices = [sum(values[abs(lit)] == (lit > 0) for lit in clause)
                           for clause in clauses]
                count = int(all(c == 1 for c in choices)) if mandatory else prod(choices)
                if count:
                    expected[bits] = count
            actual = Counter()
            for tour in rooted_words(target):
                position = {u: i for i, u in enumerate(tour)}
                bits = tuple(position[layout['rows'][v][0]] < position[layout['rows'][v][-1]]
                             for v in row_order)
                actual[bits] += 1
            assert actual == expected, (clauses, mandatory, actual, expected)
            checks['whole_clause_layouts'] += 1
            checks['full_mandatory_tours' if mandatory else 'full_optional_tours'] += actual.total()
    return checks


def replay_selector():
    checks = dict(selector_sources=0, selector_tours=0, selector_port_routes=0,
                  selector_false_sources=0, complete_selector_arc_support=0,
                  selector_direct_target_tours=0, zero_row_arc_deletions=0,
                  contracted_target_tours=0, contracted_vertices=0, contracted_arcs=0)
    for n, missing in ((5, ()), (6, ()), (6, ((0, 1),)), (6, ((0, 1), (2, 3))), (9, None)):
        if missing is None:
            edges = tuple(sorted(set(combinations(range(5), 2)) |
                                 set(combinations((0, *range(5, 9)), 2))))
        else:
            edges = tuple(edge for edge in combinations(range(n), 2) if edge not in missing)
        source = Graph(n, edges, directed=False)
        reduction = prefix_selector_reference(source)
        target, layout = reduction.target, reduction.metadata
        anchor, terminal = layout['anchor'], layout['terminal']
        external = layout['external']
        pair_arcs = tuple(zip(layout['entry_ports'], layout['exit_ports'], layout['pairs'], strict=True))
        supported = set()
        found = set()
        for suffix in permutations(v for v in range(n) if v != anchor):
            if suffix[0] >= suffix[-1]:
                continue
            cycle = (anchor,) + suffix
            if any(v not in source.adjacency[u] for u, v in zip(cycle, cycle[1:] + cycle[:1], strict=True)):
                continue
            canonical = min((cycle[i:] + cycle[:i] for i in range(n)))
            if canonical[1] > canonical[-1]:
                canonical = (canonical[0],) + canonical[:0:-1]
            tour = reduction.encode(canonical)
            assert tour not in found
            found.add(tour)
            assert target.accepts(tour) and reduction.decode(tour) == canonical
            before, after = neighbors(tour)
            live = (suffix[0], suffix[-1])
            assert tuple(v for v in tour if v in external.values()) == tuple(map(external.__getitem__, suffix))
            for enter, leave, (u, v) in pair_arcs:
                if (u, v) == live:
                    assert (before[enter], after[enter], before[leave], after[leave]) == (
                        terminal, external[u], external[v], 0)
                    assert tour[tour.index(terminal)+1:] == (enter, *map(external.__getitem__, suffix), leave)
                else:
                    assert before[enter] != terminal and after[enter] != external[u]
                    assert before[leave] != external[v] and after[leave] != 0
                checks['selector_port_routes'] += 1
            supported.update(zip(tour, tour[1:] + tour[:1], strict=True))
        counted = set(cycles(target))
        assert counted == found, (n, missing, len(counted), len(found))
        checks['selector_direct_target_tours'] += len(counted)

        # A forced-false mandatory row takes just its reverse path and true
        # negative detours. Form the mask from the layout, even on false inputs.
        zero = layout['row_order'][0]
        row = layout['rows'][zero]
        detours = {3*slot+2: layout['clause_vertices'][clause]
                   for slot, (clause, positive) in enumerate(layout['occurrences'][zero])
                   if not positive}
        route = [0]
        for position in reversed(range(len(row))):
            route.append(row[position])
            if position in detours:
                route.append(detours[position])
        route.append(layout['connectors'][0])
        live = set(zip(route, route[1:]))
        row_vertices = set(row)
        dead = {edge for edge in target.edges
                if not row_vertices.isdisjoint(edge) and edge not in live}
        assert len(dead) == 18 and supported.isdisjoint(dead)
        pruned = Graph(target.nvertices, tuple(edge for edge in target.edges if edge not in dead))
        assert set(cycles(pruned)) == counted
        checks['zero_row_arc_deletions'] += len(dead)
        # Contract the compulsory prefix up to and including the first
        # connector. Reattach its outgoing arcs to the root.
        removed = set(route[1:])
        relabel = {u: i for i, u in enumerate(v for v in range(target.nvertices)
                                             if v not in removed)}
        arcs = {(relabel[u], relabel[v]) for u, v in pruned.edges
                if u not in removed and v not in removed}
        arcs.update((0, relabel[v]) for v in pruned.adjacency[route[-1]])
        contracted = Graph(len(relabel), tuple(sorted(arcs)))
        expected = set()
        for tour in counted:
            assert tour[:len(route)] == tuple(route)
            expected.add(tuple(relabel[u] for u in tour if u in relabel))
        assert len(expected) == len(counted) and set(cycles(contracted)) == expected
        assert target.nvertices - contracted.nvertices == 16
        assert len(target.edges) - len(contracted.edges) == 34
        checks['contracted_target_tours'] += len(expected)
        checks['contracted_vertices'] += 16
        checks['contracted_arcs'] += 34
        if missing == ():
            # Every pair can occur on a complete source, so the unused core
            # edges give the exact savings for one degree-uniform deletion mask.
            assert set(target.edges) - supported == dead
            checks['complete_selector_arc_support'] += len(supported)
        checks['selector_sources'] += 1
        checks['selector_tours'] += len(found)
        checks['selector_false_sources'] += not found
    assert all(checks.values()), checks
    return checks


def implicit_sources():
    edges6 = tuple(combinations(range(6), 2))
    # Minimum degree at least four on six vertices means the missing edges
    # form a matching. This generates every labeled graph in the class.
    missing_matchings = (omitted for k in range(4) for omitted in combinations(edges6, k)
                         if len({v for edge in omitted for v in edge}) == 2*k)
    yield Graph(5, tuple(combinations(range(5), 2)), False)
    yield from (Graph(6, tuple(edge for edge in edges6 if edge not in omitted), False)
                for omitted in missing_matchings)
    two_cliques = set(combinations(range(5), 2)) | set(combinations((0, *range(5, 9)), 2))
    yield Graph(9, tuple(sorted(two_cliques)), False)


def selector_input(source):
    anchor = min(range(source.nvertices), key=lambda v: (len(source.adjacency[v]), v))
    return anchor, tuple(combinations(source.adjacency[anchor], 2))


def emitted_selector(source, anchor, pairs):
    if len(source.adjacency[anchor]) <= 3:
        # Exercise the compact gadget at its smallest sizes as well.
        return _compact_cycle_selector(source, anchor, pairs)
    return undirected_to_directed_bijective(source)


def replay_implicit_selector():
    checks = dict(implicit_sources=0, implicit_tours=0, implicit_false_sources=0,
                  implicit_supported_arcs=0)
    for source in implicit_sources():
        anchor, pairs = selector_input(source)
        neighbors = source.adjacency[anchor]
        reduction = emitted_selector(source, anchor, pairs)
        target, layout = reduction.target, reduction.metadata
        external = layout['external']
        entries, exits = layout['entry_ports'], layout['exit_ports']
        p = len(pairs)
        assert target.nvertices == source.nvertices + 11*p
        assert len(target.edges) == 2*(len(source.edges) - len(neighbors)) + 24*p
        expected = set()
        for word in brute_cycles(source):
            start = word.index(anchor)
            rooted = word[start:] + word[:start]
            if rooted[1] > rooted[-1]:
                rooted = (rooted[0],) + rooted[:0:-1]
            choice = pairs.index((rooted[1], rooted[-1]))
            bits = {v: i == choice for i, v in enumerate(layout['row_order'])}
            tour = (_port_path(layout, bits) + (entries[choice],)
                    + tuple(external[v] for v in rooted[1:]) + (exits[choice],))
            assert tour not in expected and target.accepts(tour)
            assert reduction.encode(word) == tour and reduction.decode(tour) == word
            expected.add(tour)
        assert set(cycles(target)) == expected
        if len(source.edges)*2 == source.nvertices*(source.nvertices - 1):
            support = {arc for tour in expected for arc in zip(tour, tour[1:] + tour[:1], strict=True)}
            assert support == set(target.edges)
            checks['implicit_supported_arcs'] += len(support)
        checks['implicit_sources'] += 1
        checks['implicit_tours'] += len(expected)
        checks['implicit_false_sources'] += not expected
    assert all(checks.values()), checks
    return checks


def selector_layout_sources():
    yield from (Graph(n, tuple(combinations(range(n), 2)), False) for n in (3, 4))
    yield from implicit_sources()


def lean_records(executable, work, filename, header, fixtures):
    path = work / filename
    for start in range(0, len(fixtures), 10):
        batch = fixtures[start:start+10]
        path.write_text(header + '\n'.join(line for _, line in batch) + '\n', encoding='utf-8')
        process = subprocess.run([str(executable), '-j', '1', '-s', '8192', path.name], cwd=work,
                                 env=dict(os.environ, LEAN_PATH=str(work)), capture_output=True,
                                 encoding='utf-8', timeout=120)
        if process.returncode:
            raise RuntimeError(process.stdout + process.stderr)
        for (expected, _), line in zip(batch, process.stdout.splitlines(), strict=True):
            yield expected, line


def replay_labeled_emission(executable, work):
    """Compare complete Lean and Python arc sets at production label offsets."""
    header = """import SelectorRoster
open NPFormal.SelectorRoster

def emission (k : Nat) (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1))) : String :=
  let arcs := emitFromSource anchor edges
  s!"{11*(pairTable anchor edges).length+1+k}|" ++
    String.intercalate "," (arcs.map (fun (u,v) => s!"{u.val}:{v.val}"))
"""
    fixtures = []
    for source in selector_layout_sources():
        anchor, pairs = selector_input(source)
        target = emitted_selector(source, anchor, pairs).target
        fixtures.append((target, f'#eval IO.println (emission {source.nvertices - 1} {anchor} '
                                 f'{list(source.edges)})'))
    count = 0
    for expected, line in lean_records(executable, work, 'SelectorEmitterReplay.lean', header, fixtures):
        order, arcs = line.split('|', 1)
        actual = tuple(tuple(map(int, arc.split(':'))) for arc in arcs.split(','))
        assert int(order) == expected.nvertices and tuple(sorted(actual)) == expected.edges
        count += len(actual)
    return dict(lean_emitted_graphs=len(fixtures), lean_emitted_arcs=count)


def replay_selector_codecs(executable, work):
    """Compare every labeled entry of the executable encoder and decoder on the replay tours."""
    header = """import SelectorTargetWord
open NPFormal.SelectorSuffix NPFormal.SelectorPathDecode NPFormal.SelectorTargetWord

def optionalIndex {n : Nat} : Option (Fin n) → String
  | some i => toString i.val
  | none => "-"

def projected (p k : Nat) (word : List (Fin (TargetOrder p k)))
    (size : word.length = TargetOrder p k) : String :=
  let read (j : Fin (TargetOrder p k)) := word.get ⟨j.val, by rw [size]; exact j.isLt⟩
  optionalIndex (projectEntry (p := p) (k := k) read) ++ "|" ++
    String.intercalate "," ((List.finRange k).map (fun i => optionalIndex (projectExterior (p := p) read i)))

def encoded (p k : Nat) (chosen : Fin p) (payload : List (Fin k)) (size : payload.length = k) : String :=
  let order (j : Fin k) := payload.get ⟨j.val, by rw [size]; exact j.isLt⟩
  String.intercalate "," ((encodeWord chosen order).map (fun v => toString v.val))
"""
    fixtures, corruptions = [], []
    checked_vertices = 0
    encoded_labels = 0

    def fixture(p, k, tour, entry, payload, encode=False):
        expected = f'{entry}|' + ','.join(map(str, payload))
        record = f'projected {p} {k} {list(tour)} (by decide)'
        if encode:
            expected += '|' + ','.join(map(str, tour))
            record += f' ++ "|" ++ encoded {p} {k} {entry} {list(payload)} (by decide)'
        return expected, f'#eval IO.println ({record})'

    for source in selector_layout_sources():
        anchor, pairs = selector_input(source)
        reduction = emitted_selector(source, anchor, pairs)
        target, exterior = reduction.target, reduction.metadata['external']
        expand = {v: u for u, v in exterior.items()}
        pack = {v: i for i, v in enumerate(exterior)}
        k = source.nvertices-1
        p = len(pairs)
        complete = len(source.edges)*2 == source.nvertices*k
        for tour in islice(cycles(target), None if complete else 1):
            vertices = tuple(expand[v] for v in tour if v in expand)
            entry = pairs.index((vertices[0], vertices[-1]))
            payload = tuple(pack[v] for v in vertices)
            fixtures.append(fixture(p, k, tour, entry, payload, encode=True))
            checked_vertices += k
            encoded_labels += len(tour)
            if p==1:
                # Swap labels so one read sees a role outside its contract.
                bad_entry = list(tour)
                bad_entry[0], bad_entry[11*p-1] = bad_entry[11*p-1], bad_entry[0]
                corruptions.append(fixture(p, k, bad_entry, '-', payload))
                bad_exterior = list(tour)
                bad_exterior[11*p], bad_exterior[-1] = bad_exterior[-1], bad_exterior[11*p]
                corruptions.append(fixture(p, k, bad_exterior, entry, ('-', *payload[1:])))
    for expected, actual in lean_records(executable, work, 'SelectorProjectionReplay.lean',
                                         header, fixtures + corruptions):
        assert actual == expected, (actual, expected)
    assert fixtures and len(corruptions)==2
    return dict(lean_projected_tours=len(fixtures), lean_projected_vertices=checked_vertices,
                lean_projection_corruptions=len(corruptions), lean_encoded_tours=len(fixtures),
                lean_encoded_labels=encoded_labels)


def replay_public_compiler(executable, work):
    """Run the typed dispatcher from source edges and compare its full target and anchor."""
    header = """import H07Selection
open NPFormal.H07Complete

def anchorLabel : (n : Nat) → List (Fin n × Fin n) → String
  | 0, _ => "-"
  | _+1, edges => toString (chosenAnchor edges).val

def compiled (n : Nat) (edges : List (Fin n × Fin n)) : String :=
  let g := target edges
  let arcs := NPFormal.HamiltonianBounds.arcs g.adjacent
  s!"{anchorLabel n edges}|{g.n}|" ++
    String.intercalate "," (arcs.map (fun (u,v) => s!"{u.val}:{v.val}"))
"""
    sources = []
    for n in range(4):
        edges = tuple(combinations(range(n), 2))
        sources.extend(Graph(n, tuple(e for i, e in enumerate(edges) if mask & (1 << i)), False)
                       for mask in range(1 << len(edges)))
    sources.extend((Graph(4, tuple(combinations(range(4), 2)), False),
                    Graph(5, ((0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)), False)))
    sources.extend(implicit_sources())
    fixtures = [(undirected_to_directed_bijective(g),
                 f'#eval IO.println (compiled {g.nvertices} {list(g.edges)})') for g in sources]
    arcs = nonzero = 0
    for expected, line in lean_records(executable, work, 'H07CompilerReplay.lean', header, fixtures):
        root, order, tape = line.split('|')
        anchor = None if root == '-' else int(root)
        actual = tuple(tuple(map(int, arc.split(':'))) for arc in tape.split(',') if arc)
        assert anchor == expected.metadata['anchor']
        assert int(order) == expected.target.nvertices and tuple(sorted(actual)) == expected.target.edges
        arcs += len(actual)
        nonzero += anchor is not None and anchor != 0
    assert nonzero
    return dict(lean_compiled_graphs=len(fixtures), lean_compiled_arcs=arcs, lean_compiled_nonzero_anchors=nonzero)


def replay_public_normalization(executable, work):
    """Compare every possible anchor for canonical tours through order six."""
    header = """import CycleRooting
import SelectorWalk
open NPFormal
open PermutationMatrix

def word {n : Nat} (p : Permutation n) : String :=
  toString ((List.finRange n).map (fun i => (p.val i).val))

def roundTrip (n : Nat) (large : 3 ≤ n) (a : Fin n) (xs : List (Fin n))
    (size : xs.length = n) (unique : xs.Nodup) (full : ∀ i, i ∈ xs) : String :=
  let p := SelectorWalk.permutationOfWord xs size unique full
  let rooted := CycleRooting.normalize large a p
  let restored := CycleRooting.normalize large (HamiltonianMatrix.zero n (by omega)) rooted
  word rooted ++ "|" ++ word restored
"""
    fixtures = []
    reversals = 0
    for n in range(3, 7):
        g = Graph(n, tuple(combinations(range(n), 2)), False)
        for tour in brute_cycles(g):
            for a in range(n):
                rotated = tour[tour.index(a):] + tour[:tour.index(a)]
                reversals += rotated[1] > rotated[-1]
                rooted = _orient_at_anchor(tour, a)
                line = f'#eval IO.println (roundTrip {n} (by decide) {a} {list(tour)} ' \
                       '(by decide) (by decide) (by decide))'
                fixtures.append(((rooted, tour), line))
    for expected, line in lean_records(executable, work, 'H07NormalizationReplay.lean', header, fixtures):
        assert tuple(tuple(json.loads(word)) for word in line.split('|')) == expected
    assert reversals
    return dict(lean_anchor_round_trips=len(fixtures), lean_anchor_reversals=reversals)


def main():
    memory = limit_memory(1024)
    formal = ROOT / 'formal'
    pin = formal / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/', '--').replace(':', '---')
    cached = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', cached if cached.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')

    roots = (HERE, ROOT / 'research/hamiltonian_edge_support', formal, formal / 'vendor/palomar')
    closure = local_proof_closure(MODULES, roots)
    tracked = tuple(source for _, source in closure) + (
        Path(__file__), pin, ROOT / 'optimality/memory.py', ROOT / 'research/graph_deletion/lean_replay.py',
        ROOT / 'research/graph_deletion/verify_fan.py', ROOT / 'graphs.py', ROOT / 'hamiltonian.py',
    )

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in tracked}

    snapshot = hashes()
    declarations = []
    for module in MODULES:
        module_source = (HERE / f'{module}.lean').read_text(encoding='utf-8')
        assert not FORBIDDEN.search(module_source)
        public_source = re.sub(r"(?m)^(?:(?:@\[[^\]\n]+\]|noncomputable)[ \t]+)+", "", module_source)
        declarations.extend(f'NPFormal.{module}.{name}' for name in DECLARATIONS.findall(public_source))
    scratch = ROOT / 'tmp'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='guarded-row-audit-', dir=scratch) as name:
        work = Path(name)
        compile_proof_closure(executable, work, closure)
        audit = work / 'GuardedRowAudit.lean'
        audit.write_text(''.join(f'import {module}\n' for module in MODULES) + ''.join(f'#print axioms {name}\n' for name in declarations),
                         encoding='utf-8')
        process = subprocess.run([str(executable), '-j', '1', '-s', '8192', audit.name], cwd=work,
                                 env=dict(os.environ, LEAN_PATH=str(work)), capture_output=True,
                                 encoding='utf-8', timeout=120)
        if process.returncode:
            raise RuntimeError(process.stdout + process.stderr)
        rows = AXIOMS.findall(process.stdout)
        binding = (replay_labeled_emission(executable, work) | replay_selector_codecs(executable, work)
                   | replay_public_compiler(executable, work) | replay_public_normalization(executable, work))
    axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in rows}
    assert len(axioms) == len(rows) == len(declarations) and sorted(axioms) == sorted(declarations)
    assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())
    counts = (replay() | replay_layouts() | replay_row_directions() | replay_clauses()
              | replay_selector() | replay_implicit_selector() | binding)
    assert hashes() == snapshot
    peak = peak_memory()
    receipt = dict(successful=True, toolchain=version, audited_declarations=axioms,
                   replay=counts, sha256=snapshot, memory=memory, peak_job_commit_bytes=peak)
    path = ROOT / 'results/hamiltonian-guarded-row-lean.json'
    path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n', encoding='utf-8', newline='\n')
    print(f'{len(axioms)} declarations checked. Replay {counts}. Peak commit {peak} bytes.')


if __name__ == '__main__':
    main()
