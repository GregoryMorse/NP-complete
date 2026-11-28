"""Replay the small deletion bundles against full bounded witness sets."""

from collections import Counter
from itertools import combinations, product
from math import comb

from np.classic import local_choices
from np.encodings.deletion_layout import from_local_tuple_layout
from np.encodings.local_tuples import build as tuple_layout
from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion, KINDS, brute, count, models
from np.graphs import Graph
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.tests.test_deletion_encodings import small_cnfs
from np.tests.test_deletion_native import reference_graph
from np.transforms.deletions import deletion_to_cnf, threecnf_to_deletion

from .tight_cover import from_cover, from_local_tuples_with_arc_division, repair_cover


def is_cover(graph, word):
    return all(word[u] or word[v] for u, v in graph.edges)


def acyclic_by_reachability(graph):
    successors = [[] for _ in range(graph.nvertices)]
    for u, v in graph.edges:
        successors[u].append(v)
    for start, adjacent in enumerate(successors):
        pending = list(adjacent)
        visited = set()
        while pending:
            v = pending.pop()
            if v == start:
                return False
            if v not in visited:
                visited.add(v)
                pending.extend(successors[v])
    return True


def bipartite_by_traversal(graph):
    """Verify parity by coloring each connected component."""
    color = {}
    for root in range(graph.nvertices):
        if root in color:
            continue
        color[root] = False
        pending = [root]
        while pending:
            vertex = pending.pop()
            expected = not color[vertex]
            for neighbor in graph.adjacency[vertex]:
                if neighbor not in color:
                    color[neighbor] = expected
                    pending.append(neighbor)
                elif color[neighbor] != expected:
                    return False
    return True


def target_census(instance, *, independent=False):
    if not independent:
        return set(brute(instance))
    found = set()
    for k in range(min(instance.threshold, instance.slots) + 1):
        for subset in combinations(range(instance.slots), k):
            selected = set(subset)
            word = tuple(i in selected for i in range(instance.slots))
            edges = tuple((u, v) for i, (u, v) in enumerate(instance.graph.edges)
                          if not (word[i] if instance.arcs else word[u] or word[v]))
            residual = Graph(instance.graph.nvertices, edges, instance.graph.directed)
            if residual.directed:
                expected = acyclic_by_reachability(residual)
            elif instance.kind == 'odd-cycle-transversal':
                expected = bipartite_by_traversal(residual)
            else:
                expected = reference_graph(residual, instance.kind)
            assert instance.accepts(word) == expected
            if expected:
                found.add(word)
    return found


def check_graphs():
    stats = Counter()
    for n in range(5):
        slots = tuple(combinations(range(n), 2))
        words = tuple(product((False, True), repeat=n))
        for mask in product((False, True), repeat=len(slots)):
            graph = Graph(n, tuple(e for e, included in zip(slots, mask) if included), False)
            covers = tuple(w for w in words if is_cover(graph, w))
            tight = min(map(sum, covers))
            for budget in sorted({-1, 0, tight - 1, tight}):
                expected = {w for w in covers if sum(w) <= budget}
                for kind in KINDS:
                    exact = from_cover(graph, budget, kind)
                    decision = from_cover(graph, budget, kind, exact=False)
                    exact_models = target_census(exact.target, independent=n < 4)
                    assert exact_models == {exact.extend(w) for w in expected}
                    assert {exact.restrict(w) for w in exact_models} == expected
                    optional = target_census(decision.target, independent=n < 4)
                    assert bool(optional) == bool(expected)
                    for word in optional:
                        repaired = repair_cover(graph, decision.restrict(word))
                        assert repaired in expected
                    for layout, inventory in ((exact, exact_models), (decision, optional)):
                        view = cover_view(layout.target)
                        if view is not None:
                            assert view.count(budget) == len(inventory)
                            assert set(view.models(budget)) == inventory
                            stats['recognized_layouts'] += 1
                    stats['graph_profiles'] += 1
                    stats['target_worlds'] += sum(comb(p.slots, i) for p in (exact.target, decision.target)
                                                  for i in range(min(p.threshold, p.slots) + 1))
                    stats['independent_profiles'] += 2 * (n < 4)
                    stats['exact_models'] += len(exact_models)
                    stats['decision_models'] += len(optional)
    return dict(stats)


def check_incoming():
    stats = Counter()
    saturated = tuple(product((-1, 1), (-2, 2), (-3, 3)))
    cases = list(small_cnfs()) + [CNF(3, group) for width in range(9) for group in combinations(saturated, width)]
    cases += [CNF(3, ()), CNF(3, ((),)), CNF(3, ((1, -1, 2), (3, 3), (-3, -3), (3, 3)))]
    for source in cases:
        layout = tuple_layout(source)
        witnesses = tuple(w for w in product((False, True), repeat=source.nvars) if source.accepts(w))
        graph = layout.graph
        budget = -1 if layout.contradiction else graph.nvertices - layout.independent_bound
        n, m = graph.nvertices, len(graph.edges)
        _, tables = local_choices(source)
        unused = source.nvars - len({v for scope, _ in tables for v in scope})
        covers = {tuple(not bit for bit in layout.encode(word)): word for word in witnesses}
        assert len(covers) == len(witnesses)
        for kind in KINDS:
            new = from_cover(graph, budget, kind)
            thinner = from_local_tuple_layout(layout, kind)
            registered = threecnf_to_deletion(source, target_id=kind)
            target = new.target.graph
            stats['profiles'] += 1
            assert registered.target == thinner.target
            old_r = budget + 1
            old = (0, 0) if budget < 0 else {
                'feedback-vertex-set': (n + old_r * m, (2 * old_r + 1) * m),
                'odd-cycle-transversal': (n + old_r * m, (2 * old_r + 1) * m),
                'directed-feedback-vertex-set': (n, 2 * m),
                'directed-feedback-arc-set': (2 * n + 2 * old_r * m, n + 4 * old_r * m),
            }[kind]
            assert target.nvertices <= old[0] and len(target.edges) <= old[1]
            stats['smaller'] += (target.nvertices, len(target.edges)) != old
            if budget < 0:
                assert not witnesses and thinner.target == new.target == registered.target
                continue
            r = 2 if budget > 0 else 1
            expected_size = {
                'feedback-vertex-set': (n + r * m, (2 * r + 1) * m),
                'odd-cycle-transversal': (n + r * m, (2 * r + 1) * m),
                'directed-feedback-vertex-set': (n, 2 * m),
                'directed-feedback-arc-set': (2 * n + 2 * (r - 1) * m, n + (4 * r - 2) * m),
            }
            assert (target.nvertices, len(target.edges)) == expected_size[kind]
            assert new.target.threshold == budget == registered.target.threshold
            slimmer = {
                'feedback-vertex-set': (n + m + unused, 3 * m + 2 * unused),
                'odd-cycle-transversal': (n + m + unused, 3 * m + 2 * unused),
                'directed-feedback-vertex-set': (n, 2 * m),
                'directed-feedback-arc-set': (2 * n + 2 * unused, n + 2 * m + 4 * unused),
            }
            observed = (thinner.target.graph.nvertices, len(thinner.target.graph.edges))
            assert observed == slimmer[kind] and thinner.target.threshold == budget
            stats['registered_smaller'] += observed != old
            stats['variable_bundle_smaller'] += observed != expected_size[kind]
            words = set()
            thin_words = set()
            for cover, word in covers.items():
                translated = new.extend(cover)
                original = new.restrict(translated)
                assert new.target.accepts(translated)
                assert original == cover and layout.decode(tuple(not bit for bit in original)) == word
                assert sum(translated) == budget
                words.add(translated)
                tight = thinner.extend(cover)
                assert thinner.target.accepts(tight) and thinner.restrict(tight) == cover
                assert registered.encode(word) == tight and registered.decode(tight) == word
                thin_words.add(tight)
                stats['ordinary_inverses'] += 1
            assert len(words) == len(thin_words) == len(witnesses)
            if budget > 0:
                for variant, expected, key in ((new, words, 'native_and_reverse_profiles'),
                                               (thinner, thin_words, 'variable_bundle_reverse_profiles')):
                    assert cover_view(variant.target) is not None, (source, kind, key)
                    assert count(variant.target) == len(expected) and set(models(variant.target)) == expected
                    recovered = deletion_to_cnf(variant.target, width_three=True)
                    assert recovered.target.nvars == source.nvars
                    outputs = {w for w in product((False, True), repeat=source.nvars) if recovered.target.accepts(w)}
                    assert outputs == set(witnesses)
                    assert {recovered.encode(w) for w in expected} == outputs
                    assert {recovered.decode(w) for w in outputs} == expected
                    stats[key] += 1
            work = sum(comb(new.target.slots, k) for k in range(min(new.target.slots, budget) + 1))
            if work <= 1200:
                assert target_census(new.target) == words
                stats['complete_target_profiles'] += 1
            thin_work = sum(comb(thinner.target.slots, k) for k in range(min(thinner.target.slots, budget) + 1))
            if thin_work <= 1200:
                assert target_census(thinner.target) == thin_words
                stats['complete_variable_bundle_profiles'] += 1
            if kind == 'directed-feedback-arc-set':
                stats.update(check_arc_division(layout, covers, unused, thinner.target))
    return dict(stats)


def check_arc_division(layout, covers, unused, exact):
    scoped = from_local_tuples_with_arc_division(layout)
    target = scoped.layout.target
    assert scoped.factor == 1 << unused
    assert target.graph.nvertices + 2 * unused == exact.graph.nvertices
    assert len(target.graph.edges) + 4 * unused == len(exact.graph.edges)
    inventory = set()
    for cover in covers:
        for tag in range(scoped.factor):
            word = scoped.encode(cover, tag)
            assert target.accepts(word) and scoped.decode(word) == (cover, tag)
            inventory.add(word)
    assert len(inventory) == len(covers) * scoped.factor
    stats = Counter(arc_division_profiles=1, arc_division_lifts=len(inventory))
    stats['strict_arc_division'] += unused > 0 and bool(covers)
    work = sum(comb(target.slots, k) for k in range(min(target.slots, target.threshold) + 1))
    if work <= 1800:
        expected = target_census(target, independent=True)
        assert inventory == expected
        assert {scoped.encode(*scoped.decode(word)) for word in expected} == expected
        assert count(target) == len(expected)
        stats['complete_arc_division_profiles'] += 1
    return stats


def division_counterexamples():
    graph = Graph(4, ((0, 1), (1, 2), (2, 3)), False)
    results = {}
    for kind in ('feedback-vertex-set', 'odd-cycle-transversal', 'directed-feedback-arc-set'):
        exact = len(target_census(from_cover(graph, 2, kind).target, independent=True))
        relaxed = len(target_census(from_cover(graph, 2, kind, exact=False).target, independent=True))
        assert exact == 3 and relaxed > exact and relaxed % exact
        results[kind] = [exact, relaxed]
    return results


def zero_bundle_counterexamples():
    graph = Graph(4, ((0, 1), (2, 3)), False)
    assert not any(is_cover(graph, word) for word in product((False, True), repeat=4) if sum(word) <= 1)
    ports = Graph(8, tuple((2 * i, 2 * i + 1) for i in range(4)), True)
    for kind in ('feedback-vertex-set', 'odd-cycle-transversal', 'directed-feedback-arc-set'):
        empty = GraphDeletion(ports if kind.startswith('directed') else graph, 1, kind)
        assert empty.accepts((False,) * empty.slots)
    return 3


def slack_bundle_counterexamples():
    graph = Graph(2, ((0, 1),), False)
    results = {}
    for kind in ('feedback-vertex-set', 'odd-cycle-transversal', 'directed-feedback-arc-set'):
        layout = from_cover(graph, 2, kind)
        assert cover_view(layout.target) is None
        expected = target_census(layout.target, independent=True)
        assert any(not is_cover(graph, layout.restrict(w)) for w in expected)
        assert set(models(layout.target)) == expected
        assert count(layout.target) == len(expected)
        results[kind] = len(expected)
    return results


def check_recognizer_edits():
    stats = Counter()
    for edges, bound in ((((0, 1), (1, 2)), 1), (((0, 1), (0, 2), (1, 2)), 2)):
        base = Graph(3, edges, False)
        for kind in KINDS:
            target = from_cover(base, bound, kind).target
            directed = target.graph.directed
            n = target.graph.nvertices
            present = set(target.graph.edges)
            possible = ((u, v) for u in range(n) for v in range(n) if (u != v if directed else u < v))
            for edge in possible:
                graph = Graph(n, tuple(present ^ {edge}), directed)
                for budget in (bound, bound + 1):
                    edited = GraphDeletion(graph, budget, kind)
                    stats['edited_profiles'] += 1
                    view = cover_view(edited)
                    if view is None:
                        continue
                    inventory = target_census(edited)
                    assert set(view.models(budget)) == inventory
                    assert view.count(budget) == len(inventory)
                    stats['accepted_profiles'] += 1
    return dict(stats)


def main():
    limit_memory(75)
    print('Small graph deletion bundles', check_graphs(), flush=True)
    print('Incoming 3-CNF bundles', check_incoming(), flush=True)
    print('Nonuniform one-copy counts', division_counterexamples(), flush=True)
    print('False-positive zero-copy decisions', zero_bundle_counterexamples(), flush=True)
    print('Short bundles with slack', slack_bundle_counterexamples(), flush=True)
    print('Edited graph recognizer profiles', check_recognizer_edits(), flush=True)
    print('Peak bytes', peak_memory(), flush=True)


if __name__ == '__main__':
    main()
