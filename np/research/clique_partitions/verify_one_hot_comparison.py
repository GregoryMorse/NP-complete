"""Check the complete two-block scenario against both one-hot layouts."""

from itertools import combinations
import json

from np.families.partitions import CliquePartition
from np.graphs import Graph
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.transforms.partitions import clique_partition_to_cnf

from .verify_partition_cnf import HERE, LOCAL, MINIMA, RECEIPT as BINARY, ROOT
from .verify_partition_one_hot import RECEIPT as ONE_HOT


RECEIPT = 'results/clique-partition-layout-comparison-lean.json'
DECLARATIONS = (*MINIMA,*(f'NPFormal.PartitionOneHotCompare.{name}' for name in (
    'positive_rows','unit_row','live_has_clause','binary_dominates',
)))
INPUTS = ('research/clique_partitions/verify_one_hot_comparison.py','transforms/partitions.py')


def sizes(p, narrow, mode):
    q = clique_partition_to_cnf(p,width_three=narrow,domain_encoding=mode).target.parameters
    return tuple(q[k] for k in ('n','m','L','k'))


def main():
    memory = limit_memory(1450)
    profile_count = 0
    for n in range(2,9):
        instance = CliquePartition(Graph(n,tuple(combinations(range(n),2)),False),2)
        for narrow in (False,True):
            binary = sizes(instance,narrow,'binary')
            assert binary==(n-1,0,0,0)
            for mode in ('direct','compact'):
                one_hot = sizes(instance,narrow,mode)
                assert binary[1]<one_hot[1] and all(a<=b for a,b in zip(binary,one_hot))
                profile_count += 1
    namespace = 'AuditedPartitionLayoutComparison'
    program = f'import PartitionOneHotCompare\nnamespace {namespace}\nend {namespace}\n'
    with checked_build(ROOT,modules=('PartitionOneHotCompare',),inputs=INPUTS,receipts=(BINARY,ONE_HOT),
                       local_roots=(HERE,*(ROOT/'research'/name for name in LOCAL)),namespace=namespace,
                       generated=program,declarations=DECLARATIONS) as (_, metadata):
        pass
    result = dict(successful=True,replay=dict(profiles=profile_count),memory=memory,
                  peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
