"""Run a bounded local experiment or replay a saved independent certificate."""
import argparse
import json
from pathlib import Path
from .relations import make_spec
from .memory import limit_memory, peak_memory
from .exact import certify, search, verify_certificate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--relation', default='or4')
    parser.add_argument('--family', choices=('cnf','exact-one','nae'), default='cnf')
    parser.add_argument('--reference', choices=('none','free','anchored'), default='none')
    parser.add_argument('--auxiliary', type=int, default=1)
    parser.add_argument('--width', type=int, default=3)
    parser.add_argument('--contract', choices=('decision', 'exact', 'uniform'), default='exact')
    parser.add_argument('--factor', type=int, default=1)
    parser.add_argument('--backend', choices=('exact', 'gurobi'), default='exact')
    parser.add_argument('--max-clauses', type=int, default=5)
    parser.add_argument('--max-nodes', type=int, default=2_000_000)
    parser.add_argument('--prove-literals', action='store_true')
    parser.add_argument('--proof-method', choices=('subsets','witness_cover'), default='subsets')
    parser.add_argument('--seconds', type=float, default=30)
    parser.add_argument('--memory-mb', type=int, default=2000)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--verify', type=Path)
    args = parser.parse_args()
    budget = limit_memory(args.memory_mb)
    if args.verify:
        saved = json.loads(args.verify.read_text(encoding='utf-8'))
        certificate = saved.get('certificate', saved)
        verify_certificate(certificate, max_nodes=args.max_nodes, seconds=args.seconds)
        result = dict(status='certificate_replayed', independently_proven=True,
                      specification=certificate['specification'], size=certificate.get('size'),
                      claim_kind=certificate['kind'])
    else:
        spec = make_spec(args.relation, auxiliary=args.auxiliary, width=args.width,
                         contract=args.contract, factor=args.factor, family=args.family,
                         reference_mode=args.reference)
        result = dict(specification=spec.json(), resources=spec.resources(), memory=budget)
        if args.backend == 'gurobi':
            from .gurobi import synthesize
            node_dir = Path(__file__).resolve().parents[1] / 'tmp/optimality_nodes'
            node_dir.mkdir(parents=True, exist_ok=True)
            try:
                found = synthesize(spec, seconds=args.seconds, memory_mb=args.memory_mb, node_dir=node_dir)
            except Exception as error:
                result.update(status='solver_error', error_type=type(error).__name__, error=str(error))
                found = None
            result['synthesis'] = found
        else:
            found = search(spec, args.max_clauses, max_nodes=args.max_nodes, seconds=args.seconds)
            result['synthesis'] = found
        if found is not None:
            result['status'] = found.get('status', 'solver_finished')
            if 'clauses' in found:
                result['certificate'] = certify(spec, found['clauses'], max_nodes=args.max_nodes,
                                                seconds=args.seconds, prove_literals=args.prove_literals,
                                                method=args.proof_method)
    result['peak_job_commit_bytes'] = peak_memory()
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2))
    return 1 if result.get('status') == 'solver_error' else 0


if __name__ == '__main__':
    raise SystemExit(main())
