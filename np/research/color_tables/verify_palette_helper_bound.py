"""Independently replay the two-helper OR obstruction and audit its Lean proof."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOFS = tuple('NPFormal.PaletteHelperBound.' + name for name in (
    'conflict_bit','census','two_helpers_impossible',
))


def independent_census():
    edges = tuple(combinations(range(8),2))
    colors = tuple(product(range(3),repeat=2))
    wrong = [(0,1,2,a,b,1-(a or b),*help_colors)
             for a,b in product(range(2),repeat=2) for help_colors in colors]
    histogram = Counter()
    for ff,ft,tf in product(colors,repeat=3):
        chosen = ((0,1,2,0,0,0,*ff),(0,1,2,0,1,1,*ft),(0,1,2,1,0,1,*tf))
        allowed = [(i,j) for i,j in edges if all(w[i]!=w[j] for w in chosen)]
        survives = sum(all(w[i]!=w[j] for i,j in allowed) for w in wrong)
        assert survives > 0
        histogram[survives] += 1
    return dict(potential_edges=len(edges),representative_choices=sum(histogram.values()),
                wrong_words=len(wrong),surviving_wrong_word_histogram=dict(sorted(histogram.items())))


def main():
    memory = limit_memory(1450)
    with checked_build(ROOT, modules=('PaletteHelperBound',), local_roots=(HERE,),
                       inputs=('research/color_tables/verify_palette_helper_bound.py',),receipts=(),
                       namespace='PaletteHelperAudit',generated='import PaletteHelperBound\n',
                       declarations=PROOFS) as (_,metadata):
        counts = independent_census()
    report = dict(successful=True,replay=counts,memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/sat-palette-helper-bound-lean.json').write_text(
        json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8'
    )
    print(counts,flush=True)


if __name__ == '__main__':
    main()
