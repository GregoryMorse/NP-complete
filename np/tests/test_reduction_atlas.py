"""Check the actual offline artifact, including counts, rather than a mock graph."""

import base64
import gzip
from itertools import product
import json
import unittest

from np.atlas.build import HERE, OUTPUT, VERSION, descriptors
from np.lab import oracle_models
from np.registry import registry
from np.testing.fixtures import decode_instance, encode_instance


class ReductionAtlasTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.page = OUTPUT.read_text(encoding="utf-8")
        payload = cls.page.split('<script id="bundle" type="application/octet-stream">', 1)[1]
        cls.db = json.loads(gzip.decompress(base64.b64decode(payload.split("</script>", 1)[0])))
        cls.nodes = cls.db["nodes"]
        cls.routes = {r["id"]: r for r in cls.db["routes"]}

    def example(self, key, name):
        return [self.nodes[i] for i in self.routes[key]["examples"][name]["path"]]

    def test_artifact_contains_current_ui_and_all_registered_choices(self):
        self.assertEqual(self.db["schema"], VERSION)
        mark = base64.b64encode(OUTPUT.with_name("icon.svg").read_bytes()).decode()
        self.assertEqual(self.page.count("data:image/svg+xml;base64," + mark), 2)
        self.assertNotIn("ATLAS_MARK", self.page)
        touch = OUTPUT.with_name("touch.png").read_bytes()
        self.assertEqual(touch[:8], b"\x89PNG\r\n\x1a\n")
        self.assertEqual(touch[16:24], (180).to_bytes(4, "big") * 2)
        for file in ("style.css", "layouts.js", "render.js", "proofs.js", "import.js",
                     "gadgets.js", "studies.js", "gallery.js", "app.js"):
            self.assertIn((HERE / file).read_text(encoding="utf-8").strip(), self.page)
        data = registry()
        selected = data["frontier"]["implemented_problem_ids"]
        self.assertEqual(set(selected), set(self.db["problems"]))
        self.assertEqual(len(self.routes), len(self.db["routes"]))
        self.assertEqual(list(descriptors(data, selected)), [
            {k: r[k] for k in ("id", "source", "target", "counting", "steps")}
            for r in self.routes.values()
        ])
        pairs = {(r["source"], r["target"]) for r in self.routes.values()}
        self.assertFalse(set(product(selected, repeat=2)) - pairs)

    def test_proof_attachments_do_not_remove_programs_or_transfer_to_other_routes(self):
        from np.research.atlas.audit import comparison_index

        self.assertEqual(len(self.routes), 3234)
        star = self.routes['AT-min-K25-verifier-steiner-tree-3sat']
        self.assertIn('computed-star-conflicts', star['compared'])
        with self.assertRaisesRegex(ValueError, 'overlap or wrong contract'):
            comparison_index(dict(self.db, routes=[dict(star, compared=['exact-route-portfolio'])]))
        with self.assertRaisesRegex(ValueError, 'overlap or wrong contract'):
            comparison_index(dict(self.db, routes=[dict(star, scope=[], compared=[])]))

    def test_proof_examples_are_independently_reproducible(self):
        from np.atlas.proof_examples import examples

        teaching = self.db['proofs']['examples']
        self.assertEqual(len(teaching['traces']), 11)
        self.assertEqual(teaching, json.loads(json.dumps(examples(self.db['routes']))))
        for key, entry in teaching['traces'].items():
            route = self.routes[key]
            self.assertNotIn('proof', route['examples'])
            path = entry['trace']['path']
            self.assertEqual(len(path), len(route['steps']) + 1)
            self.assertTrue(all(0 <= i < len(teaching['nodes']) for i in path))

    def test_terminal_comparisons_and_worked_examples(self):
        from np.atlas.proofs import declarations
        from np.research.atlas.scopes import FAMILIES, summary
        from np.research.atlas.audit import comparison_index, DEST

        self.assertEqual(comparison_index(self.db), DEST.read_text(encoding='utf-8'))
        from np.atlas.convert import convert

        anchors = declarations()
        data = registry()
        plans = {}
        list(descriptors(data, data['frontier']['implemented_problem_ids'], plans))
        self.assertEqual(self.db['terminal'], summary(plans))
        self.assertEqual(len(plans), 390)
        manifest = json.loads((HERE.parent / 'optimality_atlas.json').read_bytes())
        expected = {(c['source'],c['target']) for c in manifest['cells']
                    if 'exact-route-portfolio' in c.get('lean_scoped_route_components',())}
        bound = [r for r in self.routes.values() if r['terminal']]
        self.assertEqual({(r['source'],r['target']) for r in bound}, expected)
        self.assertEqual({r['id'] for r in bound}, set(plans))
        links = [proof['link'] for proof in self.db['proofs']['terminal'].values()]
        for name, file, line in links + self.db['proofs']['square'] + self.db['proofs']['orGate']:
            self.assertEqual(anchors[name][:2], (file, line))
        for r in bound:
            self.assertFalse(r['identity'])
            self.assertGreaterEqual(r['programs'],2)
            scope = ['exact-route-portfolio']
            if r['terminal'] in ('clauses', 'gates', 'penalties', 'palette'):
                scope.append('computed-cnf-subsumption')
                proof = self.db['proofs']['records'][scope[-1]]
                goal = 'size_minimum' if r['terminal'] == 'clauses' else 'frontend_minima'
                self.assertIn('NPFormal.AtlasCNF.' + goal, [e[0] for e in proof['links']])
            elif r['terminal'] in ('amounts', 'costs', 'capacity', 'colors', 'conflicts', 'triples'):
                scope.append('computed-interface-' + r['terminal'])
                proof = self.db['proofs']['records'][scope[-1]]
                expected = {
                    'capacity': 'AtlasMatch.capacity', 'conflicts': 'AtlasMatch.minimum',
                    'colors': 'AtlasColors.minimum', 'amounts': 'AtlasScale.multiples',
                    'costs': 'AtlasPrices.minimum', 'triples': 'AtlasTriples.minimum',
                }
                self.assertIn('NPFormal.' + expected[r['terminal']], [e[0] for e in proof['links']])
            elif r['terminal'] == 'sets':
                scope.append('computed-set-obligations')
                proof = self.db['proofs']['records'][scope[-1]]
                for theorem in ('SetBasis.mandatory', 'SetMaps.minimum', 'SetMaps.counts',
                                'SetMaps.packed', 'SetMaps.covered', 'SetMaps.unique_hit', 'SetMaps.hit'):
                    self.assertIn('NPFormal.' + theorem, [e[0] for e in proof['links']])
            elif r['terminal'] == 'covers':
                scope.append('computed-permutation-covers')
                proof = self.db['proofs']['records'][scope[-1]]
                for theorem in ('CoverSupport.alternating_iff', 'CoverLayout.least',
                                'CoverTable.optimum', 'CoverWalks.counts'):
                    self.assertIn('NPFormal.' + theorem, [e[0] for e in proof['links']])
            elif r['terminal'] == 'square':
                scope.append('computed-square-contacts')
                proof = self.db['proofs']['records'][scope[-1]]
                for theorem in ('ContactGuards.minimum', 'SquareMinimum.optimum',
                                'SquareMinimum.feasible', 'SquareCut.counts'):
                    self.assertIn('NPFormal.' + theorem, [e[0] for e in proof['links']])
            elif r['terminal'] == 'bounds':
                scope.append('computed-linear-bounds')
                proof = self.db['proofs']['records'][scope[-1]]
                self.assertIn('NPFormal.AtlasLinear.minima', [e[0] for e in proof['links']])
            if (r['source'], r['target']) == ('steiner-tree', '3sat'):
                scope.append('computed-star-conflicts')
                proof = self.db['proofs']['records'][scope[-1]]
                self.assertIn('NPFormal.AtlasConflict.amo_minimum', [e[0] for e in proof['links']])
            self.assertEqual(r['scope'],scope)
            self.assertEqual(r['compared'],r['scope'])
            self.assertEqual(r['counting'], 'bijective')
            self.assertIn(r['target'], FAMILIES[r['terminal']][0])
            self.assertEqual(r['steps'], plans[r['id']]['steps'])
            example = 'fixture' if 'fixture' in r['examples'] else 'compact'
            a, *_, b = self.example(r['id'], example)
            # Replay the importer, including multi-step plans.
            actual = json.loads(convert(dict(r, text=a['instance'])))
            self.assertEqual(json.loads(actual['stages'][-1]['instance']), json.loads(b['instance']), r['id'])
            self.assertEqual(actual['factors'], ['1']*len(r['steps']))

    def test_scopes_and_proof_anchors(self):
        from np.atlas.proofs import declarations

        manifest = json.loads((HERE.parent / "optimality_atlas.json").read_bytes())
        cells = {(c["source"], c["target"]): c for c in manifest["cells"]}
        proofs = self.db["proofs"]
        self.assertEqual(proofs["scoped"], manifest["scoped_route_optimality_cells"])
        self.assertEqual(proofs["raw"],dict(implemented=2307,proved_impossible=145,
                                            closed=2452,deferred=48,unclassified=0))
        self.assertEqual(proofs["gapCounts"],dict(impossible=145,would_compute_SAT_count_in_FP=48))
        self.assertEqual(proofs["globalCount"], manifest["globally_proven_cells"])
        self.assertEqual(proofs["width"], manifest["witness_width_optimality_cells"])
        anchors = declarations()
        for c in manifest["shared_formal_components"]["components"]:
            record = proofs["records"][c["id"]]
            self.assertEqual(record["scope"], c["scope"])
            self.assertTrue(record["links"] or record["report"])
            if c.get("scoped_route_cells"):
                self.assertTrue(record["links"], c["id"])
            if record["report"]:
                self.assertTrue(json.loads((HERE.parent / record["report"]).read_bytes())["successful"])
            for name, file, line in record["links"]:
                self.assertIn(name, c.get("theorems") or c["lean_theorems"])
                self.assertEqual(anchors[name][:2], (file, line))
        for r in self.routes.values():
            cell = cells.get((r["source"], r["target"]), {})
            self.assertEqual(r["scope"], cell.get("lean_scoped_route_components", []))
            self.assertEqual(r['rawGap'],cell.get('raw_exact_gap'))
            self.assertFalse(set(r["compared"]) - set(r["scope"]))
        diagonal = [r for r in self.routes.values() if r['identity']]
        self.assertEqual(len(diagonal), 50)
        self.assertEqual({r['source'] for r in diagonal}, set(self.db['problems']))
        for r in diagonal:
            self.assertEqual(r['source'], r['target'])
            for t in r['examples'].values():
                self.assertEqual(t['path'][0], t['path'][-1])
        for key in ('identity_optimal', 'three_sat_optimal'):
            name, file, line = proofs['identity'][key]
            self.assertEqual(name, 'NPFormal.AtlasIdentity.' + key)
            self.assertEqual(anchors[name][:2], (file, line))
        self.assertIn("terminal-hamiltonian-ports", self.routes["H06-sat"]["compared"])
        self.assertNotIn("terminal-hamiltonian-ports", self.routes["H06D-sat"]["compared"])
        for key, cost in (("R02P", [5, 4, 10]), ("R02D", [5, 2, 6])):
            attained = self.routes[key]["attained"]
            self.assertEqual(attained["cost"], cost)
            names = [name.split(".")[-1] for name, _, _ in proofs["records"]["or4-projection-helpers"]["links"]]
            self.assertIn(attained["theorem"], names)

    def test_directed_tour_choices_and_sizes(self):
        for src in ('3sat', 'sat'):
            for key, name, size in (
                (f'AT-rings-{src}-dhc', 'binary', (4, 9)),
                (f'AT-port-{src}-dhc', 'binary', (20, 40)),
                (f'H03-{src}', 'binary', (75, 154)),
                (f'AT-rings-{src}-dhp', 'fixture', (1, 0)),
                (f'AT-port-{src}-dhp', 'fixture', (14, 27)),
                (f'C10-{src}-directed-hamiltonian-path', 'fixture', (31, 61)),
            ):
                route = self.routes[key]
                self.assertEqual(set(route['examples']), set(self.routes[f'H03-{src}']['examples']))
                a, *_, b = self.example(key, name)
                params = json.loads(b['parameters'])
                self.assertEqual((params['n_v'], params['m_a']), size)
                self.assertEqual(a['count'], b['count'])
                self.assertEqual(bool(route['tiny']), key.startswith('AT-rings-'))
                if key.startswith('AT-'):
                    self.assertFalse(route['compared'])
            self.assertEqual(self.routes[f'AT-rings-{src}-dhc']['tiny']['checked'], 4166)
            self.assertEqual(self.routes[f'AT-rings-{src}-dhp']['tiny']['checked'], 70)

    def test_count_directed_examples_without_using_the_contract(self):
        from np.graphs import Graph, cycles
        from np.rubin import paths

        for key in ('AT-rings-3sat-dhc', 'AT-port-3sat-dhc', 'H03-3sat', 'H03D-3sat',
                    'AT-rings-3sat-dhp', 'AT-port-3sat-dhp', 'C10-3sat-directed-hamiltonian-path'):
            for name in ('binary', 'fixture'):
                a, *_, b = self.example(key, name)
                p = decode_instance(json.loads(b['instance']))
                tours = set(cycles(p) if isinstance(p, Graph) else paths(p))
                words = b.get('extensions', [[y] for y in b['witnesses']])
                self.assertEqual(tours, {tuple(y) for group in words for y in group})
                self.assertEqual(int(b['count']), len(tours))
                self.assertEqual(len(tours) - int(a['count']), int(key == 'H03D-3sat' and name == 'binary'))

    def test_sat_tour_examples_and_row_directions(self):
        direct = self.routes["H06-sat"]
        for key in ("CREF-sat-dhc-uhc", "CREF-sat-3sat-dhc-uhc"):
            self.assertEqual(set(direct["examples"]), set(self.routes[key]["examples"]))
            for example in ("binary", "equivalent", "signed", "wide"):
                a, b = self.example("H06-sat", example)
                reference = self.example(key, example)
                self.assertEqual(a["instance"], reference[0]["instance"])
                if example == "wide" and "3sat" in key:
                    # Splitting a long clause adds a variable and changes the graph.
                    self.assertNotEqual(b["instance"], reference[-1]["instance"])
                    self.assertEqual(b["count"], reference[-1]["count"])
                    continue
                self.assertEqual(b["instance"], reference[-1]["instance"])
                t = self.routes[key]["examples"][example]
                self.assertEqual(t["ports"][str(len(t["path"])-2)], direct["examples"][example]["ports"]["0"])
        for key in ("H06-sat", "H03-sat", "H06D-sat", "H03D-sat"):
            for name, t in self.routes[key]["examples"].items():
                a, b = self.example(key, name)
                layout = t["ports"].get("0")
                if not layout:
                    continue
                stride = layout["stride"]
                for bits, cycle in zip(a["witnesses"], b["witnesses"]):
                    if stride == 3 and cycle[1] != 1:
                        cycle = cycle[:1] + cycle[:0:-1]
                    logical = [v // stride for v in cycle[::stride]]
                    for x, left, right in layout["spans"]:
                        if x <= layout["inputs"]:
                            self.assertEqual(logical.index(left) < logical.index(right), bits[x-1])
        a, b = self.example("H06-sat", "equivalent")
        self.assertEqual(a["witnesses"], [[False, False], [True, True]])
        self.assertEqual(a["count"], b["count"])

    def test_illustrated_diamonds_and_signed_detours_are_real_arcs(self):
        checked = set()
        for route in self.routes.values():
            for trace in route['examples'].values():
                for step, port in trace['ports'].items():
                    target = trace['path'][int(step)+1]
                    node = self.nodes[target]
                    if port['kind'] != 'rows' or target in checked or node.get('full'):
                        continue
                    checked.add(target)
                    instance = decode_instance(json.loads(node['instance']))
                    graph = getattr(instance,'graph',instance)
                    edges = set(graph.edges)

                    def arc(a,b):
                        if port['stride'] == 3:
                            return tuple(sorted((3*a+2,3*b))) in edges
                        return (a,b) in edges

                    last = max([port['spans'][-1][-1], *port['clauses']])
                    for j,(variable,start,end) in enumerate(port['spans']):
                        for u in (start,end):
                            self.assertTrue(arc(last+j if j else 0,u) and arc(u,last+j+1))
                        for k,(ci,positive) in enumerate(port['occurrences'][str(variable)]):
                            c = port['clauses'][ci]
                            u = start+3*k+1
                            a,b = (u,u+1) if positive else (u+1,u)
                            self.assertTrue(arc(a,c) and arc(c,b) and arc(b,a))
                            self.assertEqual(arc(a,b), port['strategy']=='optional')
        self.assertTrue(checked)

    def test_import_reproduces_registered_outputs(self):
        from np.atlas.convert import convert
        from np.atlas.build import converter_archive
        import io
        import zipfile

        with zipfile.ZipFile(io.BytesIO(base64.b64decode(self.db['converter']))) as bundled, \
             zipfile.ZipFile(io.BytesIO(base64.b64decode(converter_archive()))) as expected:
            self.assertEqual(bundled.namelist(), expected.namelist())
            for path in expected.namelist():
                self.assertEqual(bundled.read(path), expected.read(path), path)

        covered = set()
        for r in self.routes.values():
            if len(r["steps"]) > 1:
                continue
            covered.add(r["source"])
            a, *rest = self.example(r["id"], "fixture" if "fixture" in r["examples"] else "positive")
            result = json.loads(convert(dict(r, text=a["instance"])))
            self.assertEqual(json.loads(result["stages"][-1]["instance"]),
                             json.loads((rest or [a])[-1]["instance"]), r["id"])
        self.assertEqual(covered, set(self.db["problems"]))

    def test_custom_conversion_and_format_errors(self):
        from np.atlas.convert import convert, parse_instance

        def run(key, text):
            return json.loads(convert(dict(self.routes[key], text=text)))

        text = "c signed clause\np cnf 4 1\n1 2\n-3 4 0"
        self.assertEqual(run("R02P", text)["stages"][-1]["count"], "15")
        decision = run("R02D", text)
        self.assertEqual(decision["factors"], [None])
        self.assertEqual(decision["stages"][-1]["count"], "24")
        self.assertEqual(len(decision["stages"][-1]["extensions"]),8)
        self.assertEqual(decision["stages"][0]["count"],"15")
        self.assertEqual(run("R02P", "p cnf 0 1\n0")["stages"][-1]["count"], "0")
        self.assertEqual(run("R02P", "p cnf 0 0")["stages"][-1]["count"], "1")
        self.assertIsNone(run("R02P", "p cnf 100 0")["stages"][-1]["count"])
        self.assertEqual(run("CREF-sat-dhc-uhc", text)["ports"]["1"]["stride"], 3)
        graph = "p edge 3 2\ne 1 2\ne 2 3"
        self.assertEqual(parse_instance(graph, "vertex-cover", "1").threshold, 1)
        for payload, kind in [(text, "3sat"), ("p cnf 1 1\n1", "sat"),
                              ("p cnf 1 1\n2 0", "sat"), ("p cnf 0 1", "sat"),
                              (graph, "vertex-cover"), (graph + "\ne 1 3", "3-coloring"),
                              ("p edge 2 2\ne 1 2\ne 2 1", "3-coloring"),
                              ('{"model":"Other","fields":{}}', "sat"),
                              (" " * 262145, "sat")]:
            with self.assertRaises(ValueError):
                parse_instance(payload, kind)
        with self.assertRaises(ValueError):
            run("R02P", "p cnf 100001 0")

    def test_paths_and_count_contracts(self):
        for r in self.routes.values():
            examples = r["examples"]
            for name in ("positive", "negative"):
                self.assertEqual(int(self.example(r["id"], name)[0]["count"]) > 0, name == "positive")
            for t in examples.values():
                path = [self.nodes[i] for i in t["path"]]
                self.assertEqual(len(path), len(r["steps"]) + 1)
                self.assertEqual(path[0]["relation"], r["source"])
                self.assertEqual(path[-1]["relation"], r["target"])
                self.assertEqual(len(t["factors"]), len(r["steps"]))
                self.assertEqual(len(path[0]["witnesses"]), int(path[0]["count"]))
                self.assertEqual(None in t["factors"], r["counting"] == "decision_only")
                for i, key in enumerate(r["steps"]):
                    step = self.db["steps"][key]
                    a, b = path[i:i+2]
                    self.assertEqual((a["relation"], b["relation"]), (step["source"], step["target"]))
                    self.assertEqual(len(a["witnesses"]), len(b["witnesses"]))
                    factor = t["factors"][i]
                    if step["counting"] == "decision_only":
                        self.assertIsNone(factor)
                        self.assertEqual(int(a["count"]) > 0, int(b["count"]) > 0)
                    else:
                        self.assertGreaterEqual(int(factor), 1)
                        if r["counting"] == "bijective" or step["counting"] == "bijective":
                            self.assertEqual(factor, "1")
                        self.assertEqual(int(a["count"]) * int(factor), int(b["count"]))

    def test_portable_instances_and_witnesses(self):
        for node in self.nodes:
            if "full" in node:
                # The builder round-trips the full object. Check the compressed
                # archive integrity without constructing a huge dense matrix here.
                full = gzip.decompress(base64.b64decode(node["full"]))
                self.assertTrue(full.startswith(b'{"model"'))
                self.assertGreater(len(full), len(node["instance"]))
                continue
            encoded = json.loads(node["instance"])
            p = decode_instance(encoded)
            self.assertEqual(encode_instance(p), encoded)
            self.assertEqual(json.loads(json.dumps(p.parameters)), json.loads(node["parameters"]))
            for word in node["witnesses"]:
                self.assertTrue(p.accepts(tuple(word)), node["relation"])

    def test_decision_only_multiplicities(self):
        for r in self.routes.values():
            if r["counting"] != "decision_only":
                continue
            strict = False
            for name in r["examples"]:
                a, b = self.example(r["id"], name)
                from np.atlas.constructions import make_step
                reduction = make_step(r["steps"][0], decode_instance(json.loads(a["instance"])))
                groups = b["extensions"]
                self.assertEqual(len(groups), int(a["count"]))
                self.assertTrue(all(groups))
                self.assertEqual([g[0] for g in groups], b["witnesses"])
                words = {tuple(y) for group in groups for y in group}
                self.assertEqual(sum(map(len, groups)), len(words))
                self.assertEqual(len(words), int(b["count"]))
                for x, group in zip(a["witnesses"], groups):
                    for y in group:
                        self.assertTrue(reduction.target.accepts(tuple(y)))
                        self.assertEqual(reduction.decode(tuple(y)), tuple(x))
                strict |= len(words) > len(groups)
            self.assertTrue(strict, r["id"])

    def test_known_comparisons_by_independent_count(self):
        for key, name, counts in (
            ("AT-choice-exact-3sat-vertex-cover", "ternary", [7, 7]),
            ("AT-choice-decision-3sat-vertex-cover", "ternary", [7, 12]),
            ("AT-choice-exact-3sat-independent-set", "ternary", [7, 7]),
            ("AT-choice-decision-3sat-independent-set", "ternary", [7, 12]),
            ("AT-choice-exact-3sat-clique", "ternary", [7, 7]),
            ("AT-choice-exact-3sat-set-packing", "ternary", [7, 7]),
            ("K25-color-3sat-3-coloring", "binary", [3, 18]),
            ("K25-color-3sat-normalized-3-coloring", "binary", [3, 3]),
            ("R02P", "wide", [15, 15]), ("R02D", "wide", [15, 24]),
            ("R02D", "eight", [0, 0]), ("R02P", "unused", [2, 2]),
        ):
            nodes = self.example(key, name)
            self.assertEqual([int(n["count"]) for n in nodes], counts)
            for n in nodes:
                p = decode_instance(json.loads(n["instance"]))
                self.assertEqual(sum(1 for _ in oracle_models(p, max_vertices=10)), int(n["count"]))
        wiring = self.routes["K25-color-3sat-3-coloring"]["examples"]["binary"]["ports"]["0"]
        self.assertEqual(wiring["literals"], {"1": 3, "2": 4, "-2": 5})
        self.assertEqual(wiring["gates"][0]["inputs"], [3, 5])

    def test_choice_edges_and_normalization(self):
        from np.atlas.convert import convert
        for kind in ('exact','decision'):
            key = 'AT-choice-'+kind+'-3sat-vertex-cover'
            route = self.routes[key]
            a,b = self.example(key,'ternary')
            self.assertEqual(route['examples']['ternary']['ports']['0']['rows'],[[1,-2,3]])
            q = decode_instance(json.loads(b['instance']))
            self.assertEqual((q.graph.nvertices,q.threshold),(9,5))
            edges = {(0,1),(2,3),(4,5),(6,7),(6,8),(7,8),(0,6),(3,7),(4,8)}
            if kind=='exact':
                edges.update(((1,7),(1,8),(2,8)))
            else:
                self.assertEqual(sorted(map(len,b['extensions'])),[1,1,1,2,2,2,3])
            self.assertEqual(set(q.graph.edges),edges)
            for text,counts in (
                ('p cnf 3 3\n3 -2 1 0\n1 -2 3 0\n1 -1 0',[7,7 if kind=='exact' else 12]),
                ('p cnf 2 1\n1 1 0',[2,2]), ('p cnf 1 0',[2,2]),
                ('p cnf 0 0',[1,1]), ('p cnf 0 1\n0',[0,0])):
                result=json.loads(convert(dict(route,text=text)))
                self.assertEqual([int(stage['count']) for stage in result['stages']],counts)
                self.assertEqual([len(list(oracle_models(decode_instance(json.loads(s['instance'])))))
                                  for s in result['stages']],counts)
