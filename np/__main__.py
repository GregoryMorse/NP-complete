"""Run `python -m np` from the parent directory for a small counting demo."""

import argparse
import json

from .model import CNF
from .reductions import cnf_to_3cnf
from .solvers import count_models
from .verify import audit
from .registry import matrix, expansion_gate


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--matrix", type=int, metavar="K", help="report all ordered cells through rank K")
    parser.add_argument("--gate", type=int, metavar="K", help="check the hard parsimony gate without expanding")
    parser.add_argument("--routes", type=int, metavar="K", help="report direct and reviewed composed coverage")
    parser.add_argument('--recoverable',action='store_true',help='include only proved uniform-factor count recovery in route coverage')
    parser.add_argument('--normalized',action='store_true',help='select explicitly named normalized witness variants')
    parser.add_argument('--families',action='store_true',help='report the currently implemented family set, independent of rank order')
    args = parser.parse_args()
    if args.families:
        from .routing import family_coverage
        print(json.dumps(family_coverage(exact=args.normalized),indent=2))
        return
    if args.routes is not None:
        from .routing import route_coverage
        try:report=route_coverage(args.routes,recoverable=args.recoverable,normalized=args.normalized)
        except ValueError as error:parser.error(str(error))
        print(json.dumps(report,indent=2))
        return
    if args.gate is not None:
        try:
            report = expansion_gate(args.gate)
        except ValueError as error:
            parser.error(str(error))
        print(json.dumps(report, indent=2))
        return
    if args.matrix is not None:
        try:
            report = matrix(args.matrix)
        except ValueError as error:
            parser.error(str(error))
        print(json.dumps(report, indent=2))
        return
    problem = CNF(4, ((1, 2, 3, 4),))
    results = []
    for parsimonious in (False, True):
        reduction = cnf_to_3cnf(problem, parsimonious=parsimonious)
        result = audit(reduction).to_dict()
        result["size"] = vars(reduction.target.size)
        result["dpll_count"] = count_models(reduction.target)
        results.append(result)
    print(json.dumps({"example": "one positive four-literal clause", "audits": results}, indent=2))


if __name__ == "__main__":
    main()
