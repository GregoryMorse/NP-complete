"""Cross-check Atlas decisions, complete witnesses and certificates against independent oracles."""
from io import StringIO
from itertools import product
import json
from pathlib import Path
from random import Random
import subprocess
import tempfile
import unittest

from np.competitive_sat import solve as python_solve, verify_drat, write_dimacs
from np.model import CNF
from np.native_sat.bench import checker, executable, run, summary, verify_lrat, verify_model
from np.native_sat.build import EXE, WORK
from np.preprocessing.affine import equations, propose, recover
from np.preprocessing.parity_graph import check_refutation, solve as graph_solve
from np.testing.solver_cases import assignment, disguise, noisy_parities
from np.testing.structure_cases import cubic, unary_case, union, xor_rows
from np.tests.test_competitive_sat import rup


def dimacs(p):
    stream = StringIO()
    write_dimacs(stream, p)
    return stream.getvalue().encode("ascii")


def brute(p):
    return any(p.accepts(bits) for bits in product((False, True), repeat=p.nvars))


CUBE = tuple(tuple(sign * i for i, sign in enumerate(signs, 1))
             for signs in product((-1, 1), repeat=3))
SOLVER = executable("atlas")
CHECKER = WORK / ("drat-trim" + EXE)


def projected_instance(width=6, vertices=4, odd=True, seed=711):
    """Signed, shuffled choice rows. The parity tables exist only implicitly."""
    rng = Random(seed)
    if vertices == 4:
        # K4 and up to five additional coordinates of degree four.
        labels = [[(min(i,j), max(i,j)) for j in range(4) if j != i]
                  + [(4,j) for j in range(width-3)] for i in range(4)]
    else:
        # A connected simple 6-regular graph with a charge at vertex 0.
        assert vertices >= 7 and width == 6
        labels = [[tuple(sorted((i, (i+j) % vertices))) for j in (-3,-2,-1,1,2,3)]
                  for i in range(vertices)]
    domains, wide = {}, []
    next_id = 1
    for bit in sorted({v for row in labels for v in row}):
        size = 10 if vertices == 4 else 3
        domains[bit] = tuple(range(next_id, next_id+size))
        next_id += size
    clauses = list(domains.values())
    for i, support in enumerate(labels):
        rng.shuffle(support)
        options = []
        for mask in range(1 << width):
            if mask.bit_count()%2 != int(odd and i == 0):
                continue
            x = next_id
            next_id += 1
            options.append(x)
            clauses.extend((-x, -domains[v][1-((mask>>j)&1)]) for j, v in enumerate(support))
        wide.append(options)
        clauses.append(tuple(options))
    # Unsupported padding forces the initial unary phase. Small cases also
    # repeat a binary to pass the header predicate, without changing its graph.
    for d in domains.values():
        for v in d[2:]:
            for row in (wide if vertices == 4 else wide[:1]):
                clauses.extend((-v, -x) for x in row)
    n = next_id-1
    clauses.extend([clauses[-1]]*max(0, 64*n-len(clauses)))
    permutation = list(range(1, n+1))
    rng.shuffle(permutation)
    renaming = [0]+[v*rng.choice((-1, 1)) for v in permutation]
    rng.shuffle(clauses)
    lines = [f"p cnf {n} {len(clauses)}"]
    for row in clauses:
        lines.append(" ".join(str(renaming[abs(v)]*(1 if v>0 else -1)) for v in row)+" 0")
    return ("\n".join(lines)+"\n").encode("ascii")


class PrototypeTests(unittest.TestCase):
    def test_v03_regression_record(self):
        from hashlib import sha256
        base = Path(__file__).parents[1]
        raw = (base/"results"/"atlas-sat-v03-engineering.json").read_bytes()
        self.assertEqual(sha256(raw).hexdigest(),
                         "ddb67247ff72293edd8fd67dbed5999e75200129e252db3c5b1ade74e1bf4a76")
        study = json.loads(raw)
        env, rows = study["environment"], study["records"]
        self.assertEqual(len(rows),61)
        self.assertEqual(len({(r["gbd"],r["seed"],r["engine"],r["cap"]) for r in rows}),61)
        self.assertEqual(sum(r["status"]=="SAT" for r in rows),18)
        self.assertEqual(sum(r["status"]=="UNSAT" for r in rows),16)
        killed = {e:set() for e in ("cadical","v02","v03")}
        for r in rows:
            family = env["cases"][r["gbd"]]["family"]
            if r["oom_kills"]:
                self.assertEqual(r["status"],"ERROR")
                killed[r["engine"]].add(r["gbd"])
            if r["status"] in ("SAT","UNSAT"):
                self.assertEqual(r["status"].lower(),env["cases"][r["gbd"]]["expected"])
                self.assertGreaterEqual(r["check_seconds"],0)
                self.assertLessEqual(r["seconds"],30)
                if r["status"]=="UNSAT":
                    self.assertGreater(r["proof_bytes"],0)
                    self.assertEqual(len(r["proof_sha256"]),64)
            if r["engine"]!="v03" or "stats" not in r:
                continue
            stats = r["stats"]
            if family=="p-center":
                self.assertEqual((stats["warmup"],stats["scans"]),(256,0))
            if family=="graceful-production":
                self.assertEqual((stats["stream"],stats["conflicts"],stats["decisions"]),(1,0,0))
            if family=="tseitin-formulas":
                self.assertEqual((stats["path"],stats["proof_steps"]),("graph",8770080))
        self.assertEqual(killed["v03"],killed["cadical"])
        self.assertEqual((len(killed["v03"]),len(killed["v02"])),(8,9))

    def test_signed_parity_is_implied(self):
        for mask in range(256):
            rows = tuple(c for i, c in enumerate(CUBE) if mask >> i & 1)
            p = CNF(3, rows + rows + ((1, 1, -1),))
            recovered = set(equations(p))
            allowed = [sum(bits) % 2 for bits in product((False, True), repeat=3) if p.accepts(bits)]
            self.assertEqual(recovered, {((1, 2, 3), bit) for bit in (0, 1) if 1-bit not in allowed})
        self.assertEqual(set(equations(CNF(2, ((1,), (-1, 2), (-2, 1))))),
                         {((1,), 1), ((1, 2), 0)})

    def test_parity_components(self):
        def encoding(support, rhs):
            return [tuple(-i if b else i for i, b in zip(support, bits))
                    for bits in product((0, 1), repeat=len(support)) if sum(bits) % 2 != rhs]

        # A tetrahedron, then the open graph obtained by dropping one vertex.
        supports = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6)]
        for size in (3, 4):
            for seed, rhs in enumerate(product((0, 1), repeat=size)):
                rows = [c for xs, bit in zip(supports, rhs) for c in encoding(xs, bit)]
                p = disguise(CNF(7, rows), seed)
                answer = graph_solve(p)
                self.assertEqual(answer.model is not None, brute(p))
                if answer.model is not None:
                    self.assertTrue(p.accepts(answer.model))
                    self.assertFalse(answer.refutation)
                else:
                    proof = answer.refutation
                    self.assertTrue(check_refutation(p, proof))
                    self.assertFalse(check_refutation(p, proof[1:]))
                    self.assertFalse(check_refutation(CNF(7, p.clauses[:-1]), proof))
                    self.assertFalse(check_refutation(p, proof + proof))
        for bad in ((), (((1, 1), 1),), (((0,), 1),), (((1,), 2),), (((1,), 1),)):
            self.assertFalse(check_refutation(CNF(1, ((1,),)), bad))
        self.assertEqual(graph_solve(CNF(0, ())).model, ())
        # Residual clauses can invalidate a candidate even on an empty graph.
        miss = graph_solve(CNF(0, ((),)))
        self.assertIsNone(miss.model)
        self.assertFalse(miss.refutation)

    def test_disconnected_hub(self):
        p = cubic(8, 460)
        star = CNF(4, tuple(c for i in range(2, 5) for c in xor_rows((1, i), 0)))
        q = union(star, p)
        self.assertTrue(check_refutation(q, graph_solve(q).refutation))
        for kind in ("sinz", "totalizer"):
            r = unary_case(16, 3, 812, kind)
            witness = propose(r, seed=99)
            self.assertIsNotNone(witness)
            self.assertTrue(r.accepts(witness))

    def test_proposal_and_miss(self):
        p = noisy_parities(16, 3, 7401)
        sources, _, soft = recover(p)
        self.assertEqual(len(sources), 16)
        self.assertGreaterEqual(len(soft), 32)
        self.assertIsNone(propose(p, trials=0))
        model = propose(p, seed=7401)
        self.assertIsNotNone(model)
        self.assertTrue(p.accepts(model))
        self.assertIsNone(propose(CNF(p.nvars, p.clauses + ((),)), seed=7401, trials=8))
        self.assertIsNone(propose(CNF(3, CUBE)))
        self.assertIsNone(propose(CNF(0, ())))

    def test_model_checker(self):
        data = b"c original\np cnf 3 2\n1\n-2 0 2 0\n"
        verify_model(data, ["v 1 2", "v -3 0"])
        for bad in ["1 2 0", "1 2 3", "1 2 3 0 1", "1 2 2 3 0",
                    "1 2 -2 3 0", "1 2 4 0", "-1 2 3 0", "1 -2 3 0"]:
            with self.assertRaises(ValueError):
                verify_model(data, ["v " + bad])
        with self.assertRaises(ValueError):
            verify_model(b"p cnf 0 1\n0\n", ["v 0"])

    def test_new_reports_use_the_original_inputs(self):
        results = Path(__file__).parents[1] / "results"
        binaries = {}
        for old, new, n in (("satlib", "satlib", 192), ("main2025", "main2025", 12),
                            ("robustness", "controls", 137)):
            before = json.loads((results/f"atlas-sat-{old}.json").read_bytes())
            after = json.loads((results/f"atlas-sat-v02-{new}.json").read_bytes())
            self.assertEqual(len(after["records"]), n)
            self.assertEqual(after["proof_format"], "LRAT")
            self.assertEqual(after["summary"], summary(after["records"]))
            for tool, digest in after["sha256"].items():
                self.assertEqual(binaries.setdefault(tool, digest), digest)
            self.assertEqual([r["sha256"] for r in before["records"]],
                             [r["sha256"] for r in after["records"]
                              if new != "controls" or r["family"].startswith("replay/")])
            for case in after["records"]:
                answers = set()
                for r in case["runs"].values():
                    if r["status"] in ("UNKNOWN", "TIMEOUT"):
                        self.assertEqual(r["par2"], 2 * case.get("timeout", after.get("timeout")))
                        self.assertNotIn("check_seconds", r)
                        continue
                    self.assertIn("check_seconds", r)
                    self.assertEqual(r["par2"], r["seconds"])
                    answers.add(r["status"])
                    if r["status"] == "UNSATISFIABLE":
                        self.assertGreater(r["proof_bytes"], 0)
                        self.assertRegex(r["proof_sha256"], "^[0-9a-f]{64}$")
                self.assertLessEqual(len(answers), 1)

    def test_reports(self):
        for name, count in (("satlib", 192), ("main2025", 12), ("robustness", 76)):
            path = Path(__file__).parents[1] / "results" / f"atlas-sat-{name}.json"
            report = json.loads(path.read_bytes())
            self.assertEqual(len(report["records"]), count)
            self.assertEqual(summary(report["records"]), report["summary"])
            for case in report["records"]:
                self.assertEqual(len(case["sha256"]), 64)
                self.assertIn("atlas", case["runs"])
                answers = set()
                for r in case["runs"].values():
                    if r["status"] in ("UNKNOWN", "TIMEOUT"):
                        self.assertNotIn("check_seconds", r)
                        self.assertEqual(r["par2"], 2 * report["timeout"])
                    else:
                        self.assertIn("check_seconds", r)
                        self.assertEqual(r["par2"], r["seconds"])
                        self.assertEqual("proof_bytes" in r, r["status"] == "UNSATISFIABLE")
                        answers.add(r["status"])
                self.assertLessEqual(len(answers), 1)


@unittest.skipUnless(SOLVER.is_file() and CHECKER.is_file() and checker(True).is_file(), "build with python -m np.native_sat.build --fetch")
class NativeTests(unittest.TestCase):
    def checked_flags(self, data, *flags, sat=False, lrat=True):
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            src, proof = Path(tmp)/"input.cnf", Path(tmp)/"proof"
            src.write_bytes(data)
            mode = ["--lrat"] if lrat else []
            r = subprocess.run([SOLVER,*flags,*mode,src,proof],timeout=10,capture_output=True)
            self.assertEqual(r.returncode,10 if sat else 20,r.stderr)
            lines = r.stdout.decode("ascii").splitlines()
            if sat:
                verify_model(data,lines)
            elif lrat:
                verify_lrat(src,proof,timeout=10)
            else:
                verify_drat(CHECKER,src,proof,timeout=10)
            fields = next(line for line in lines if line.startswith("c path ")).split()[1:]
            return dict(zip(fields[::2],fields[1::2],strict=True))

    def test_projected_signed_tables(self):
        for d in range(3, 9):
            with self.subTest(width=d):
                stats = self.checked_flags(projected_instance(d, seed=500+d))
                self.assertEqual(stats["path"], "support")
                self.assertEqual(int(stats["projected"]), 4)
                self.assertEqual(int(stats["gates"]), 4*(d-2))
                self.assertEqual(int(stats["split_steps"]), 4*((1 << d)-8+4*(d-3)))
                self.assertEqual(int(stats["copies"]), d-3)
        self.checked_flags(projected_instance(5), lrat=False)

    def test_large_projected_cores(self):
        for n in (16, 24, 64):
            with self.subTest(vertices=n):
                stats = self.checked_flags(projected_instance(vertices=n))
                self.assertEqual(stats["path"], "support")
                self.assertEqual(int(stats["projected"]), n)
                self.assertEqual(int(stats["gates"]), 4*n)
                self.assertEqual(int(stats["core_rows"]), 4*n)
                self.assertEqual(int(stats["split_steps"]), 68*n)

    def test_projection_fallback(self):
        data = projected_instance(5, odd=False)
        stats = self.checked_flags(data, sat=True)
        self.assertNotEqual(stats["path"], "support")
        self.assertGreater(int(stats["support_rows"]), 0)
        # A contradiction in an ignored part must have a clean CDCL proof.
        lines = data.splitlines()
        head = lines[0].split()
        n = int(head[2])+1
        lines[0] = f"p cnf {n} {int(head[3])+66}".encode()
        # Two opposite units, plus duplicates to retain the header density.
        lines.extend([f"{n} 0".encode()]*65+[f"-{n} 0".encode()])
        result = self.checked_flags(b"\n".join(lines)+b"\n")
        self.assertGreater(int(result["support_rows"]), 0)
        self.assertNotEqual(result["path"], "support")
        for flags in (("--plain",), ("--stream",), ("--no-support",)):
            s = self.checked_flags(data, *flags, sat=True)
            self.assertEqual(int(s["support_rows"]), 0)

    def test_streaming_boundaries(self):
        for p in (CNF(0,()),CNF(0,((),)),CNF(3,((1,),(-1,2),(),(-3,))),
                  CNF(3,((1,),(-1,2),(-2,3),(-3,),(-1,2,3))),
                  CNF(3,CUBE),CNF(3,CUBE[1:]),CNF(4,((1,1,-1),(3,3)))):
            for mode in (False,True):
                stats = self.checked_flags(dimacs(p),"--stream",sat=brute(p),lrat=mode)
                self.assertEqual((stats["stream"],stats["scans"]),("1","0"))
        prefix = b"p cnf 12345 2\r\nc "
        data = prefix+b"x"*(65533-len(prefix))+b"\r\n-12345 0\n1\n2 0\n%\n0"
        self.checked_flags(data,"--stream",sat=True)
        for body in (b"0\n1 0\n",b"0\n#\n",b"- 0",b"1c 0",b"0 1",b"2147483648 0"):
            r = subprocess.run([SOLVER,"--stream","-"],input=b"p cnf 1 1\n"+body,
                               timeout=5,capture_output=True)
            self.assertEqual(r.returncode,1)
            self.assertNotIn(b"s ",r.stdout)

    def test_delayed_proof_ownership(self):
        for mode in (False,True):
            for expected,p in (("hall",assignment([range(10)]*11)),("graph",cubic(80,13))):
                stats = self.checked_flags(dimacs(p),"--after=1",lrat=mode)
                self.assertEqual((stats["path"],stats["scans"]),(expected,"1"))
            resume = self.checked_flags(dimacs(assignment([range(6)]*7)),
                                        "--after=1","--no-hall",lrat=mode)
            self.assertEqual((resume["path"],resume["scans"]),("cdcl","1"))
        early = self.checked_flags(dimacs(CNF(2,((1,),(-1,2),(-2,)))),"--after=256")
        self.assertEqual((early["warmup"],early["scans"]),("256","0"))

    def test_residual_matching_phase_only(self):
        instance = union(cubic(16,13),assignment([range(6)]*6,exact=True))
        flags = ("--after=1","--match-phase","--no-graph","--no-hall")
        r = self.checked_flags(dimacs(instance),*flags)
        self.assertEqual(r["path"],"cdcl")
        self.assertGreater(int(r["match_hints"]),0)
        self.checked_flags(dimacs(union(cubic(16,13,odd=False),assignment([range(6)]*6,exact=True))),
                           *flags,sat=True)

    def test_paired_parity_core(self):
        # A cycle with an extra shared variable. Each rim variable occurs
        # twice and the hub occurs n times. Odd n leaves the hub free.
        for n in (3,4,6,7,16,50):
            for odd in (False,True):
                rows = tuple(c for i in range(n) for c in
                             xor_rows((1,i+2,(i+1)%n+2),int(odd and i==0)))
                p = disguise(CNF(n+1,rows),n+12)
                sat = bool(n%2) or not odd
                for mode in (False,True):
                    r = self.checked_flags(dimacs(p),"--parity-core",lrat=mode,sat=sat)
                    if sat:
                        self.assertEqual(r["core_rows"],"0")
                    else:
                        self.assertEqual(int(r["core_rows"]),n)
                        self.assertEqual(int(r["copies"]),n//2-1)
                        self.assertEqual(int(r["copy_steps"]),10*(n//2-1))
                        if n==50:
                            self.assertGreater(int(r["flips"]),0)

    def test_shared_aliases_and_unrelated_clauses(self):
        supports = [(1,2,3),(1,2,4),(1,3,5),(1,5,6),(2,6,7),(2,7,4)]
        for seed in range(5):
            rows = tuple(c for i,x in enumerate(supports) for c in xor_rows(x,int(i==seed)))
            p = disguise(CNF(8,rows+((1,2,8),)+rows[:1]),seed)
            self.assertFalse(brute(p))
            for mode in (True,False):
                r = self.checked_flags(dimacs(p),"--parity-core",lrat=mode)
                self.assertEqual((r["core_rows"],r["copies"]),("6","2"))
                self.assertLessEqual(int(r["copy_steps"]),20)
            # Remove one entire gate. The remainder is satisfiable.
            self.checked_flags(dimacs(CNF(7,rows[4:])),"--parity-core",sat=True)
        mixed = CNF(8,rows+((8,-8),)*5200)
        r = self.checked_flags(dimacs(mixed),"--parity-core","--after=0")
        self.assertEqual(r["core_rows"],"6")

    def test_small_linear_systems(self):
        rng = Random(6903)
        for trial in range(64):
            n = rng.randint(3,8)
            rows = []
            for _ in range(rng.randint(2,2*n)):
                vs = rng.sample(range(1,n+1),rng.randint(1,3))
                rows.extend(xor_rows(vs,rng.randrange(2)))
            p = disguise(CNF(n,tuple(rows)),trial)
            self.checked_flags(dimacs(p),"--parity-core",lrat=bool(trial%2),sat=brute(p))

    def checked(self, p, expected, engine="atlas", seed=0, *, lrat=False):
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            src, proof = Path(tmp)/"test.cnf", Path(tmp)/"test.drat"
            data = dimacs(p)
            src.write_bytes(data)
            r = run(engine, src, data, proof, timeout=10, seed=seed, lrat=lrat)
            self.assertEqual(r["status"], "SATISFIABLE" if expected else "UNSATISFIABLE")
            self.assertIn("check_seconds", r)
            return r["stats"], proof.read_bytes() if proof.is_file() else b""

    def test_boundaries(self):
        for p in (CNF(0, ()), CNF(0, ((),)), CNF(2, ((1,), (-1,))),
                  CNF(1, ((1, 1), (-1, 1))), CNF(5, ((-5, -5), (1, -1), (2,))),
                  CNF(3, CUBE), CNF(3, CUBE[:-1]), CNF(2, ((2,), (), ()))):
            with self.subTest(p=p):
                self.checked(p, brute(p))
        self.checked(CNF(137, ((-136,),)), True)

    def test_every_cube_subset_and_random_formulas(self):
        rng = Random(180)
        for mask in range(256):
            p = CNF(3, tuple(c for i, c in enumerate(CUBE) if mask >> i & 1))
            self.checked(p, brute(p))
        for _ in range(48):
            n = rng.randint(1, 6)
            p = CNF(n, tuple(tuple(rng.choice((-1, 1))*rng.randint(1, n)
                                   for _ in range(rng.randint(1, 5)))
                             for _ in range(rng.randint(0, 24))))
            self.checked(p, brute(p))

    def test_hall_signed_and_sparse(self):
        for domains in ([range(3)]*4, [range(4), range(3), range(1, 4), (0, 2, 3), range(4), range(5, 9)]):
            for seed in range(3):
                p = disguise(assignment(domains), seed)
                stats, proof = self.checked(p, False)
                self.assertEqual(stats["path"], "hall")
                self.assertEqual(stats["proof_steps"], len(proof.splitlines()))
                if len(domains) == 4:
                    self.assertEqual(stats["proof_steps"], 13)
                rows = list(p.clauses)
                for line in proof.splitlines():
                    *clause, zero = map(int, line.split())
                    self.assertEqual(zero, 0)
                    self.assertTrue(rup(rows, clause))
                    rows.append(tuple(clause))
                self.assertEqual(rows[-1], ())

    def test_missing_edge_and_disabled_paths(self):
        p = assignment([range(3)]*4, exact=True)
        changed = CNF(p.nvars, tuple(c for c in p.clauses if c != (-1, -4)))
        self.assertTrue(brute(changed))
        self.checked(disguise(changed, 7), True)
        stats, _ = self.checked(p, False, "guided-no-hall")
        self.assertEqual(stats["path"], "cdcl")
        self.assertGreater(stats["guided"], 0)
        stats, _ = self.checked(p, False, "plain")
        self.assertEqual(stats["groups"], 0)
        q = assignment([range(4)]*4, exact=True)
        self.checked(q, True)
        stats, _ = self.checked(q, True, "no-guide")
        self.assertEqual(stats["guided"], 0)
        self.checked(assignment([(), range(3)]), False)

    def test_affine_and_fallback(self):
        p = noisy_parities(16, 3, 7401)
        stats, _ = self.checked(p, True, seed=7401)
        self.assertEqual(stats["path"], "affine")
        self.assertEqual(stats["inputs"], 16)
        stats, _ = self.checked(p, True, "no-affine")
        self.assertEqual(stats["path"], "cdcl")
        stats, proof = self.checked(CNF(p.nvars, p.clauses + ((),)), False)
        self.assertEqual(stats["path"], "empty")
        self.assertEqual(proof, b"0\n")
        # Satisfying the residual clause needs at least one true variable.
        # The sampler fills unconstrained bits with false, so CDCL must run.
        q = union(p, CNF(2, ((1, 2),)))
        stats, _ = self.checked(q, True, "phase", lrat=True)
        self.assertEqual(stats["path"], "cdcl")
        self.assertGreater(stats["phases"], 0)

    def test_duplicate_literals_and_counter_encodings(self):
        p = noisy_parities(16, 3, 7401)
        repeated = CNF(p.nvars+1, tuple(c+c for c in p.clauses) + ((p.nvars+1,)*2,))
        for q in (repeated, unary_case(24, 4, 832, "totalizer"), unary_case(24, 4, 832, "sinz")):
            stats, _ = self.checked(q, True, seed=7401)
            self.assertEqual(stats["path"], "affine")
            self.assertEqual(stats["inputs"], 16 if q is repeated else 24)
        multi = union(*(unary_case(16, 1, i+180, "totalizer") for i in range(5)))
        stats, _ = self.checked(multi, True)
        self.assertGreater(stats["inputs"], 64)
        self.assertEqual(stats["path"], "affine")

    def test_empty_overlap_and_masking(self):
        p = assignment([range(3)]*4)
        stats, proof = self.checked(CNF(12, p.clauses + ((),)), False)
        self.assertEqual(stats["path"], "empty")
        self.assertEqual(proof, b"0\n")
        for q in (CNF(12, p.clauses + ((1,4,7,10),)), union(assignment([range(13)]*14), p)):
            for mode in (False, True):
                stats, _ = self.checked(q, False, lrat=mode)
                self.assertEqual(stats["hall"], 4)

    def test_extended_hall(self):
        for p in (assignment([range(10)]*11),
                  assignment([tuple(j for j in range(10) if j != i % 10) for i in range(11)])):
            for mode in (False, True):
                stats, _ = self.checked(disguise(p, 28), False, lrat=mode)
                self.assertEqual(stats["hall"], 11)
                self.assertLess(stats["proof_steps"], 2500)
        stats, _ = self.checked(assignment([range(15)]*16), False, lrat=True)
        self.assertEqual(stats["hall"], 16)

    def test_local_parity_certificates(self):
        star = CNF(4, tuple(c for i in range(2, 5) for c in xor_rows((1, i), 0)))
        for n in (4, 6, 8, 12, 14, 30):
            odd = union(star, cubic(n, n+1))
            for mode in (False, True):
                stats, _ = self.checked(odd, False, lrat=mode)
                self.assertEqual(stats["path"], "graph")
                self.assertEqual(stats["equations"], n)
            self.checked(cubic(n, n+1, odd=False), True, lrat=True)
        # Deleting one parity block opens this connected graph.
        p = cubic(6, 19)
        support = set(map(abs, p.clauses[0]))
        self.checked(CNF(p.nvars,tuple(c for c in p.clauses if set(map(abs,c)) != support)), True)

    def test_mixed_arity_graph(self):
        # Exercise lower-degree merges and parallel edges on all charges.
        for vertices in (((1,2,3), (3,4,5), (1,4), (2,5)),
                         ((1,2,3), (1,2,4), (3,), (4,))):
            for seed, rhs in enumerate(product((0,1), repeat=4)):
                rows = [c for vs, b in zip(vertices, rhs) for c in xor_rows(vs,b)]
                p = disguise(CNF(5, rows), seed)
                expected = brute(p)
                stats, _ = self.checked(p, expected, lrat=True)
                self.assertEqual(stats["path"] == "graph", not expected)

    def test_lrat_original_ids_and_tampering(self):
        # A leading unit shortens later clauses while they are being added.
        # Derived IDs must begin after ALL original clause numbers.
        p = CNF(3, ((1,), (-1, 2), (-2, 3), (-3,), (-1, 2, 3)))
        self.checked(p, False, "plain", lrat=True)
        self.checked(CNF(1, ((),)), False, lrat=True)
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            src, proof = Path(tmp)/"p.cnf", Path(tmp)/"bad.lrat"
            src.write_bytes(dimacs(cubic(6, 17)))
            proof.write_bytes(b"25 0 1 0\n")
            with self.assertRaises(ValueError):
                verify_lrat(src, proof, timeout=5)

    def test_python_frontend_with_same_reference(self):
        backend = executable("cadical")
        p = assignment([range(3)]*4)
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            src, proof = Path(tmp)/"original.cnf", Path(tmp)/"proof.drat"
            src.write_bytes(dimacs(p))
            r = python_solve(p, cadical=backend, matching=True, proof_path=proof, timeout=10)
            self.assertEqual(r.status, "UNSATISFIABLE")
            verify_drat(CHECKER, src, proof, timeout=10)
        r = python_solve(CNF(3, CUBE[:-1]), cadical=backend, gaussian=True, timeout=10)
        self.assertEqual(r.status, "SATISFIABLE")

    def test_cli_and_invalid_proof(self):
        for data in (b"", b"0", b"p cnf -1 0", b"p cnf 1 0\np cnf 1 0",
                     b"p cnf 1 1\n1", b"p cnf 1 1\n-2 0", b"p cnf 1 1\n-2147483648 0",
                     b"p cnf 0 0\n0", b"p cnf 1 2\n1 0", b"p x 2 0"):
            r = subprocess.run([SOLVER, "-"], capture_output=True, input=data, timeout=5)
            self.assertEqual(r.returncode, 1)
            self.assertNotIn(b"s ", r.stdout)
        data = b"c hello\np cnf 2 2\n1\n-2 0 2 0\n%\n0\n"
        r = subprocess.run([SOLVER, "-"], capture_output=True, input=data, timeout=5)
        self.assertEqual(r.returncode, 10)
        verify_model(data, r.stdout.decode().splitlines())
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            src, proof = Path(tmp)/"p.cnf", Path(tmp)/"existing.drat"
            src.write_bytes(b"p cnf 2 1\n1 2 0\n")
            proof.write_bytes(b"0\n")
            r = subprocess.run([SOLVER, src, proof], capture_output=True, timeout=5)
            self.assertEqual(r.returncode, 1)
            self.assertEqual(proof.read_bytes(), b"0\n")
            with self.assertRaises(RuntimeError):
                verify_drat(CHECKER, src, proof, timeout=5)


if __name__ == "__main__":
    unittest.main()
