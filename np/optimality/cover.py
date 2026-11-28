"""Exact witness-choice/set-cover proof search in a frozen constraint class."""
import time
from itertools import combinations
from .spec import boundary_masks,full_mask,semantic_catalog,valid,fibers


def cover_search(spec,max_clauses,*,max_literals=None,max_nodes=2_000_000,seconds=30.0,fixed_witnesses=None):
    if type(max_clauses) is not int or not 0<=max_clauses<=64:
        raise ValueError('bounded nonnegative constraint budget required')
    if (type(max_nodes) is not int or max_nodes<1 or not 0<seconds<=3600
        or (max_literals is not None and (type(max_literals) is not int or max_literals<0))):
        raise ValueError('bounded positive proof resources required')
    started=time.monotonic();nodes=0;choices_visited=0;cover_nodes=0
    masks=boundary_masks(spec)
    positive=tuple(m for truth,m in zip(spec.relation,masks) if truth)
    if len(positive)>64:
        raise ValueError('at most 64 positive boundary rows in witness-cover backend')
    full=full_mask(spec);negative=full ^ sum(positive)
    entries=semantic_catalog(spec)
    required=1 if spec.contract=='decision' else spec.factor

    def tick():
        nonlocal nodes
        nodes+=1
        if nodes>max_nodes or time.monotonic()-started>seconds:
            raise TimeoutError

    def bits(mask):
        while mask:
            bit=mask & -mask;mask^=bit;yield bit

    groups=tuple(tuple(bits(mask)) for mask in positive)
    supports={bit:sum(1<<i for i,(_,killed) in enumerate(entries) if not killed & bit)
              for group in groups for bit in group}

    def solve_cover(uncovered,eligible,left,room):
        nonlocal cover_nodes
        tick();cover_nodes+=1
        if not uncovered:
            return ()
        if left==0:
            return None
        active=[];union=0;maximum=0
        for bit in bits(eligible):
            i=bit.bit_length()-1;row,killed=entries[i]
            cover=killed & uncovered
            if cover and (room is None or len(row)<=room):
                active.append((i,cover));union|=cover;maximum=max(maximum,cover.bit_count())
        if union!=uncovered or (uncovered.bit_count()+maximum-1)//maximum>left:
            return None
        options=None
        for bit in bits(uncovered):
            available=[i for i,cover in active if cover & bit]
            if options is None or len(available)<len(options):
                options=available
        options.sort(key=lambda i: -(entries[i][1] & uncovered).bit_count())
        # Partition all covers by their first selected option covering the
        # pivot. Earlier options are forbidden in subsequent branches.
        remaining=eligible
        for i in options:
            remaining &= ~(1<<i)
            row,killed=entries[i]
            found=solve_cover(uncovered & ~killed,remaining,left-1,
                              None if room is None else room-len(row))
            if found is not None:
                return (i,)+found
        return None

    def choose(depth,eligible,selected):
        nonlocal choices_visited
        tick();choices_visited+=1
        killed=0
        for bit in bits(eligible):
            killed|=entries[bit.bit_length()-1][1]
        live=full & ~killed
        if live & negative:
            return None
        if spec.contract!='decision' and any((live & m).bit_count()>required for m in positive):
            return None
        if depth==len(groups):
            forbidden=negative if spec.contract=='decision' else full & ~selected
            return solve_cover(forbidden,eligible,max_clauses,max_literals)
        for selection in combinations(groups[depth],required):
            updated=eligible;extra=0
            for bit in selection:
                updated &= supports[bit];extra|=bit
            answer=choose(depth+1,updated,selected | extra)
            if answer is not None:
                return answer
        return None

    try:
        if fixed_witnesses is None:
            found=choose(0,(1<<len(entries))-1,0)
        else:
            if (type(fixed_witnesses) is not int or fixed_witnesses<0
                or fixed_witnesses & ~full or fixed_witnesses & negative
                or any((fixed_witnesses & mask).bit_count()!=required for mask in positive)):
                raise ValueError('fixed witnesses must meet each positive fiber exactly')
            eligible=sum(1<<i for i,(_,killed) in enumerate(entries) if not killed & fixed_witnesses)
            forbidden=negative if spec.contract=='decision' else full & ~fixed_witnesses
            found=solve_cover(forbidden,eligible,max_clauses,max_literals)
    except TimeoutError:
        return dict(status='incomplete',nodes=nodes,witness_nodes=choices_visited,
                    cover_nodes=cover_nodes,elapsed_seconds=time.monotonic()-started)
    result=dict(status='minimum_found' if found is not None else 'no_gadget_within_bound',
                nodes=nodes,witness_nodes=choices_visited,cover_nodes=cover_nodes,
                elapsed_seconds=time.monotonic()-started,method='witness_cover')
    if found is not None:
        rows=tuple(entries[i][0] for i in found)
        if not valid(spec,fibers(spec,rows)):
            raise AssertionError('cover witness failed independent fiber evaluation')
        result.update(clauses=rows,minimum_clauses=None,
                      warning='Feasible inside this bound; minimality requires smaller-bound exclusion.')
        result['status']='feasible_within_bound'
    return result
