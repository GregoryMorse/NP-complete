"""Serial synthesis using witness saturation, exact cover and checked transport."""
import time
from .spec import fibers,valid
from .representation import representation_search,certify_unrepresentable
from .cover import cover_search
from .exact import certify


def synthesize_exact(spec,*,initial=None,max_nodes=2_000_000,seconds=30.0):
    """Find an upper bound, then descend until the next bound is excluded.

    Discovery searches share a wall/node budget. Issuing the final certificate
    independently replays its lower bound under a second bounded budget.
    A capped run preserves its checked incumbent and makes no minimum claim.
    """
    started=time.monotonic();remaining=max_nodes;history=[]
    if type(max_nodes) is not int or max_nodes<1 or not 0<seconds<=3600:
        raise ValueError('bounded positive synthesis resources required')
    rows=initial
    if rows is None:
        r=representation_search(spec,max_nodes=remaining,seconds=seconds)
        history.append(r);remaining-=r['nodes']
        if r['status']=='incomplete':
            return dict(status='incomplete',searches=history)
        if r['status']=='infeasible_entire_template':
            # The public constructor replays the completed argument before
            # issuing a certificate; no optimizer status is used as proof.
            proof=certify_unrepresentable(spec,max_nodes=max_nodes,seconds=seconds)
            return dict(status='infeasible',certificate=proof,searches=history)
        rows=r['clauses']
    rows=tuple(tuple(row) for row in rows)
    if not valid(spec,fibers(spec,rows)):
        raise ValueError('initial upper bound violates the fiber contract')
    if len(rows)>64:
        return dict(status='incomplete',clauses=rows,searches=history,
                    reason='upper bound exceeds the proof backend constraint limit')
    while rows:
        left=seconds-(time.monotonic()-started)
        if remaining<1 or left<=0:
            return dict(status='incomplete',clauses=rows,searches=history)
        lower=cover_search(spec,len(rows)-1,max_nodes=remaining,seconds=left)
        history.append(lower);remaining-=lower['nodes']
        if lower['status']=='incomplete':
            return dict(status='incomplete',clauses=rows,searches=history)
        if lower['status']=='no_gadget_within_bound':
            break
        rows=lower['clauses']
    proof=certify(spec,rows,max_nodes=max_nodes,seconds=seconds,
                  method='witness_cover',prove_literals=True)
    if not proof['independently_proven']:
        return dict(status='incomplete',clauses=rows,certificate=proof,searches=history)
    return dict(status='minimum',certificate=proof,searches=history)
