"""Exercise constant-size false targets on binary-sized universe declarations."""

from np.classic import BinaryILP, ExactCover
from np.families.exact_cover import count
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.research.exact_cover_columns.check import incidence_cases, private_ilp
from np.research.exact_cover_columns.onehot_product import cover_to_cnf
from np.encodings.cover_ilp import compile_cover
from np.solvers import count_models


def main():
    limit_memory(90)
    compared = 0
    for p in incidence_cases():
        assert compile_cover(p) == private_ilp(p)
        compared += 1
    assert compared == 5058
    false_ilp = BinaryILP(0, ((),), (-1,), 1, 1)
    false_cnf = CNF(0, ((),))
    huge_cases = 0
    for u in (129, 1 << 128, (1 << 512) - 1):
        for rows in ((), ((),), ((0, u - 1), (), (u - 1, u - 1))):
            p = ExactCover(u, rows)
            assert count(p) == 0
            assert compile_cover(p) == false_ilp and not false_ilp.accepts(())
            assert cover_to_cnf(p).target == false_cnf and count_models(false_cnf) == 0
            huge_cases += 1
    print(dict(identical_ilp_outputs=compared, sparse_false_cases=huge_cases, peak_bytes=peak_memory()), flush=True)


if __name__ == '__main__':
    main()
