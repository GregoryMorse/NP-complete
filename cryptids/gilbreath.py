"""Gilbreath's conjecture (BB): a 4-symbol logical machine that halts iff some difference row's
leading entry is not 1.

Rows: R_0 = 2, 3, 5, 7, ... (the primes); R_{k}[i] = |R_{k-1}[i+1] - R_{k-1}[i]|.  The conjecture:
R_k[0] = 1 for every k >= 1.

Only the anti-diagonal is stored: after the primes p_0..p_j the array is
    L = [R_0[j], R_1[j-1], ..., R_j[0]],
and the next prime p turns it into  new_0 = p,  new_{k+1} = |new_k - L_k|.  The last entry
new_{j+1} = R_{j+1}[0] is checked against 1.

Tape (blank elsewhere), symbols B M 0 1:

    [prime generator]  B..B  [old L]  B  [new]
     M 1^d M 1^m W          1^v M 1^v M ...    each array entry is 1^v M (v >= 0)

The prime generator is `primes.py`'s mirrored (every move reversed), so it grows leftwards into the
blank tape and its home wall W stays put: the gap to the array never closes, whatever the prime gaps.
It starts at m = 3, so the array starts as [2], and enters `PR` (head on W) once per prime.  `PR`
copies m into a fresh block at the far right (the start of `new`), then each round pairs off the first
old block A against the last new block B (marking both with `0`), appends the leftover D = |A - B| as
`0`s, terminates it, unmarks, and erases A.  When `old` is empty the last block must be exactly
`1 M`, else HALT.  The array drifts right as it is rebuilt, so the gap only grows.
"""
import logic
import primes


def gilbreath(expect=1):
    """expect != 1 gives a test oracle that halts at the first check."""
    g = primes.prime_generator()
    for q in ('n0', 'n1', 'n2', 'n3', 'n4', 'n5', 'n6', 'nret'):
        for x in 'BM01':
            g.d.pop((q, x), None)
    del g.d[('PR', 'M')]
    g.d = {k: (w, 'L' if mv == 'R' else 'R', nx) for k, (w, mv, nx) in g.d.items()}   # mirrored
    g.beep = None
    # ---- init, written right to left:  M11M111W BBBB 11M  (generator d=2, m=3; array [2]) ----
    seq = ['M', '1', '1', 'B', 'B', 'B', 'B', 'M', '1', '1', '1', 'M', '1', '1', 'M']
    for i, sym in enumerate(seq):
        g.t(f'I{i}', 'B', sym, 'L', f'I{i + 1}' if i + 1 < len(seq) else 'Iend')
    g.t('Iend', 'B', '.', 'R', 'WL')          # walk to W, then compare
    g.start = 'I0'
    # ---- transfer the prime m into a new block at the far right ------------------------------
    g.t('PR', 'M', '.', 'L', 'XTA')
    g.t('XTA', '0', '.', 'L', 'XTA')
    g.t('XTA', '1', '0', 'R', 'XT1')
    g.t('XTA', 'M', '.', 'R', 'XTR')
    g.t('XT1', '0M', '.', 'R', 'XT1')         # marked units, W
    g.t('XT1', 'B', '.', 'R', 'XT2')
    g.t('XT2', 'B', '.', 'R', 'XT2')          # gap
    g.t('XT2', '1M', '.', 'R', 'XT3')
    g.t('XT3', '1M', '.', 'R', 'XT3')         # old
    g.t('XT3', 'B', '.', 'R', 'XT4')
    g.t('XT4', '1', '.', 'R', 'XT4')          # new block: insert a 1 before its terminator
    g.t('XT4', 'MB', '1', 'R', 'XT9')
    g.t('XT9', 'B', 'M', 'L', 'XB1')
    g.t('XB1', '1M', '.', 'L', 'XB1')
    g.t('XB1', 'B', '.', 'L', 'XB2')
    g.t('XB2', '1M', '.', 'L', 'XB2')
    g.t('XB2', 'B', '.', 'L', 'XB3')
    g.t('XB3', 'B', '.', 'L', 'XB3')
    g.t('XB3', 'M', '.', 'L', 'XTA')          # W: on to the next unit of m
    g.t('XTR', '0', '1', 'R', 'XTR')          # m copied: restore it, go to A
    g.t('XTR', 'M', '.', 'R', 'XG2')
    g.t('XG2', 'B', '.', 'R', 'XG2')
    g.t('XG2', '1', '0', 'R', 'PE')
    g.t('XG2', 'M', '.', 'R', 'CBg')
    # ---- pairing: mark a unit of A (old's first block), then one of B (new's last) ----------
    g.t('SA', '0', '.', 'R', 'SA')
    g.t('SA', '1', '0', 'R', 'PE')
    g.t('SA', 'M', '.', 'R', 'CBg')           # A exhausted: copy the rest of B
    g.t('SA', 'B', '.', 'R', 'CK0')           # (after erasing A) old is empty: check
    g.t('PE', '01M', '.', 'R', 'PE')
    g.t('PE', 'B', '.', 'R', 'PE2')
    g.t('PE2', '01M', '.', 'R', 'PE2')
    g.t('PE2', 'B', '.', 'L', 'E1')
    g.t('E1', '0', '.', 'L', 'E1')
    g.t('E1', 'M', '.', 'L', 'E2')
    g.t('E2', '0', '.', 'L', 'E2')
    g.t('E2', '1', '0', 'L', 'PA1')
    g.t('E2', 'MB', '.', 'R', 'AP')           # B exhausted: D gets the A unit just marked ...
    g.t('PA1', '01M', '.', 'L', 'PA1')
    g.t('PA1', 'B', '.', 'L', 'PA2')
    g.t('PA2', '01M', '.', 'L', 'PA2')
    g.t('PA2', 'B', '.', 'R', 'SA')
    g.t('AP', '01M', '.', 'R', 'AP')
    g.t('AP', 'B', '0', 'L', 'CA1')           # ... and then the rest of A
    # ---- copy the rest of A ----------------------------------------------------------------
    g.t('CA1', '01M', '.', 'L', 'CA1')
    g.t('CA1', 'B', '.', 'L', 'CA2')
    g.t('CA2', '01M', '.', 'L', 'CA2')
    g.t('CA2', 'B', '.', 'R', 'SA2')
    g.t('SA2', '0', '.', 'R', 'SA2')
    g.t('SA2', '1', '0', 'R', 'CAe')
    g.t('SA2', 'M', '.', 'R', 'FG')           # done
    g.t('CAe', '01M', '.', 'R', 'CAe')
    g.t('CAe', 'B', '.', 'R', 'CAe2')
    g.t('CAe2', '01M', '.', 'R', 'CAe2')
    g.t('CAe2', 'B', '0', 'L', 'CA1')
    # ---- copy the rest of B ----------------------------------------------------------------
    g.t('CBg', '01M', '.', 'R', 'CBg')
    g.t('CBg', 'B', '.', 'R', 'CBg2')
    g.t('CBg2', '01M', '.', 'R', 'CBg2')
    g.t('CBg2', 'B', '.', 'L', 'E1c')
    g.t('E1c', '0', '.', 'L', 'E1c')
    g.t('E1c', 'M', '.', 'L', 'E3')
    g.t('E3', '0', '.', 'L', 'E3')
    g.t('E3', '1', '0', 'R', 'CBa')
    g.t('E3', 'MB', '.', 'R', 'FN')           # done
    g.t('CBa', '01M', '.', 'R', 'CBa')
    g.t('CBa', 'B', '0', 'L', 'E1c')
    # ---- finish the round: terminate D, unmark D and B, erase A ------------------------------
    g.t('FG', '01M', '.', 'R', 'FG')
    g.t('FG', 'B', '.', 'R', 'FN')
    g.t('FN', '01M', '.', 'R', 'FN')
    g.t('FN', 'B', 'M', 'L', 'F2')
    g.t('F2', '0', '1', 'L', 'F2')
    g.t('F2', 'M', '.', 'L', 'F3')
    g.t('F3', '0', '1', 'L', 'F3')
    g.t('F3', '1', '.', 'L', 'F3')
    g.t('F3', 'M', '.', 'L', 'F4')
    g.t('F3', 'B', '.', 'L', 'F5')
    g.t('F4', '1M', '.', 'L', 'F4')
    g.t('F4', 'B', '.', 'L', 'F5')
    g.t('F5', '01M', '.', 'L', 'F5')
    g.t('F5', 'B', '.', 'R', 'ER')
    g.t('ER', '01', 'B', 'R', 'ER')
    g.t('ER', 'M', 'B', 'R', 'SA')
    # ---- old is empty: the last entry must be exactly `expect` -------------------------------
    g.t('CK0', '1M', '.', 'R', 'CK0')
    g.t('CK0', 'B', '.', 'L', 'CK1')
    g.t('CK1', 'M', '.', 'L', 'K0')
    halts = set()
    for i in range(expect + 1):
        if i < expect:
            g.t(f'K{i}', '1', '.', 'L', f'K{i + 1}')
            halts.add((f'K{i}', 'M'))
        else:
            g.t(f'K{i}', 'M', '.', 'L', 'BA1')
            halts.add((f'K{i}', '1'))
    g.t('BA1', '1M', '.', 'L', 'BA1')         # back to the generator, next candidate
    g.t('BA1', 'B', '.', 'L', 'BA2')
    g.t('BA2', 'B', '.', 'L', 'BA2')
    g.t('BA2', 'M', '.', 'L', 'NC1')          # W
    return g, halts


def array(tape):
    """The array entries (old and new regions concatenated) and the generator's m."""
    lo, hi = min(tape), max(tape)
    s = ''.join(tape.get(i, 'B') for i in range(lo, hi + 1)).strip('B')
    gen, _, rest = s.partition('B')
    arr = rest.replace('B', '')
    return [len(x) for x in arr.split('M')[:-1]]
