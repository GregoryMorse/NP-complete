"""Graceful tree (BB): a 4-symbol logical machine that halts iff some tree has no graceful
labeling (the conjecture: every tree has one).

For n = 2, 3, ...: every tree on n vertices is a parent array p_i = i - r_i, 1 <= r_i <= i
(vertex 0 is the root), tried in odometer order; for each, every labeling L in {0..n-1}^n is
tried in odometer order.  L is graceful iff the labels are a permutation and so are the edge
differences d_i = |L_i - L_(p_i)| together with d_0 = 0.  A graceful L means the next tree; if
the labelings run out, the tree has none: HALT.  If the trees run out, the next n.

Tape (blank elsewhere):

    T M N  M f G G ... G  M f G ... G  ...         (n rows of n - 1 groups)

  T     signed unary tally (0 = -1, 1 = +1) at the left end;
  N     n in unary; its first cell is also the check mode (0: labels, 1: differences);
  rows  row i is vertex i: M, a flag f, then n - 1 groups G = m v d e r of thermometer codes
        (the value is the number of 1's, and they come first): v = L_i, d = d_i, e = i (fixed),
        r = r_i (r <= e), m a mark.

  check     a column sweep: for each column k, T gets x - e of every row (x = v, then d), and
            must end up empty.  Thermometer column counts fix a multiset, so this says
            {x_i} = {e_i} = {0, ..., n-1};
  d_i       a cursor walks from row i - 1 up r_i - 1 rows to the parent; then the two rows are
            compared column by column, and d_i is incremented at every column where they
            differ (|a - b| is the Hamming distance of thermometer codes a, b);
  next L    the last row's v is incremented; a full row is zeroed with a carry to the row
            above; a carry out of row 0 (e = 0) means no labeling worked: HALT;
  next tree the same for r (bounded by e), rows 1..n-1; a carry into row 0 means the next n:
            N += 1 is written over the rows, and they are rebuilt (row i copies row i - 1, with
            one more e and r_i = 1).
"""
import logic


def skip(t, name, n, then):
    """n states that step right over 0/1 cells, the last one going to `then`."""
    for j in range(1, n + 1):
        t(f'{name}{j}', '01', '.', 'R', then if j == n else f'{name}{j + 1}')


def graceful(n0=2, never=False):
    """never=True (a test oracle) treats a graceful labeling as a failure: it halts on the first
    tree (n = 2) once its 4 labelings are spent."""
    g = logic.LTM('I0')
    t = g.t
    cells = 'M' + '1' * n0
    for i, c in enumerate(cells):
        t(f'I{i}', 'B', c, 'R', 'BA' if i == len(cells) - 1 else f'I{i + 1}')
    # ---- build: row 0, one group per unit of N but one ----------------------------------------
    t('BA', 'B', 'M', 'R', 'BA2')
    t('BA2', 'B', '0', 'L', 'BA3')
    t('BA3', 'M', '.', 'L', 'BA4')
    t('BA4', '1', '.', 'L', 'BA4')
    t('BA4', 'M', '.', 'R', 'BA5')
    t('BA5', '1', '0', 'R', 'B1n')
    t('B1n', '0', '.', 'R', 'B1n')
    t('B1n', '1', '0', 'R', 'B1a')
    t('B1n', 'M', '.', 'L', 'RS')
    t('B1a', '01M', '.', 'R', 'B1a')
    t('B1a', 'B', '0', 'R', 'B1b')
    t('B1b', 'B', '0', 'R', 'B1c')
    t('B1c', 'B', '0', 'R', 'B1d')
    t('B1d', 'B', '0', 'R', 'B1e')
    t('B1e', 'B', '0', 'L', 'B1')
    t('B1', '01M', '.', 'L', 'B1')
    t('B1', 'B', '.', 'R', 'B1t')
    t('B1t', 'M', '.', 'R', 'B1n')
    t('RS', '0', '1', 'L', 'RS')
    t('RS', 'M', '.', 'R', 'RS2')
    t('RS2', '1', '0', 'L', 'RW')
    # ---- build: a row per further unit of N, copying the last row ------------------------------
    t('RW', '01M', '.', 'L', 'RW')
    t('RW', 'B', '.', 'R', 'RWt')
    t('RWt', 'M', '.', 'R', 'RWn')
    t('RWn', '0', '.', 'R', 'RWn')
    t('RWn', '1', '0', 'R', 'RWa')
    t('RWn', 'M', '.', 'L', 'RN')
    t('RWa', '01M', '.', 'R', 'RWa')
    t('RWa', 'B', 'M', 'R', 'RWb')
    t('RWb', 'B', '0', 'L', 'CPY')
    t('CPY', '01', '.', 'L', 'CPY')
    t('CPY', 'M', '.', 'L', 'CPY2')
    t('CPY2', '01', '.', 'L', 'CPY2')
    t('CPY2', 'M', '.', 'R', 'CPf')
    t('CPf', '01', '.', 'R', 'CPm')
    t('CPm', '1', '.', 'R', 'CPk1')
    skip(t, 'CPk', 4, 'CPm')
    t('CPm', '0', '1', 'R', 'CPv')
    t('CPm', 'M', '.', 'R', 'FE')                 # copied: fix the new row
    t('CPv', '01', '.', 'R', 'CPd')
    t('CPd', '01', '.', 'R', 'CPe')
    for x in '01':                                # append m v d e r = 0 0 0 x 0
        t('CPe', x, '.', 'R', f'CPa{x}')
        t(f'CPa{x}', '01M', '.', 'R', f'CPa{x}')
        t(f'CPa{x}', 'B', '0', 'R', f'CPb{x}')
        t(f'CPb{x}', 'B', '0', 'R', f'CPc{x}')
        t(f'CPc{x}', 'B', '0', 'R', f'CPx{x}')
        t(f'CPx{x}', 'B', x, 'R', 'CPw')
    t('CPw', 'B', '0', 'L', 'CPY')
    t('FE', '0', '.', 'R', 'FE0m')                # r_i = 1, e gets one more unit
    t('FE0m', '0', '.', 'R', 'FE0v')
    t('FE0v', '0', '.', 'R', 'FE0d')
    t('FE0d', '0', '.', 'R', 'FE0e')
    t('FE0e', '0', '1', 'R', 'FE0r1')
    t('FE0e', '1', '.', 'R', 'FE0r2')
    t('FE0r1', '0', '1', 'L', 'RW')
    t('FE0r2', '0', '1', 'R', 'FEm')
    t('FEm', '0', '.', 'R', 'FEv')
    t('FEv', '0', '.', 'R', 'FEd')
    t('FEd', '0', '.', 'R', 'FEe')
    t('FEe', '1', '.', 'R', 'FEr')
    t('FEe', '0', '1', 'L', 'RW')
    t('FEr', '0', '.', 'R', 'FEm')
    t('RN', '0', '1', 'L', 'RN')
    t('RN', 'M', '.', 'L', 'CA')
    # ---- a candidate: clear T, flags, marks; d := v; mode 0 ------------------------------------
    t('CA', '01M', '.', 'L', 'CA')
    t('CA', 'B', '.', 'R', 'CAt')
    t('CAt', '01', 'B', 'R', 'CAt')
    t('CAt', 'M', '.', 'R', 'CAn')
    t('CAn', '01', '0', 'R', 'CAn2')
    t('CAn2', '1', '.', 'R', 'CAn2')
    t('CAn2', 'M', '.', 'R', 'CAf')
    t('CAf', '01', '0', 'R', 'CAm')
    t('CAm', '01', '0', 'R', 'CAv')
    t('CAm', 'M', '.', 'R', 'CAf')
    t('CAm', 'B', '.', 'L', 'SW')
    for x in '01':
        t('CAv', x, '.', 'R', f'CAd{x}')
        t(f'CAd{x}', '01', x, 'R', 'CAe')
    t('CAe', '01', '.', 'R', 'CAr')
    t('CAr', '01', '.', 'R', 'CAm')
    # ---- the column sweep (x = d) ---------------------------------------------------------------
    t('SW', '01M', '.', 'L', 'SW')
    t('SW', 'B', '.', 'R', 'SWt')
    t('SWt', '01', '.', 'R', 'SWt')
    t('SWt', 'M', '.', 'R', 'SWn')
    t('SWn', '01', '.', 'R', 'SWn')
    t('SWn', 'M', '.', 'R', 'SWf')
    t('SWf', '1', '.', 'R', 'SWs')                # row done in this column
    t('SWf', '0', '1', 'R', 'SWm')
    t('SWs', '01', '.', 'R', 'SWs')
    t('SWs', 'M', '.', 'R', 'SWf')
    t('SWs', 'B', '.', 'L', 'CHK')                # column done
    t('SWm', '1', '.', 'R', 'SWk1')
    skip(t, 'SWk', 4, 'SWm')
    t('SWm', '0', '1', 'R', 'SWv')
    t('SWm', 'MB', '.', 'L', 'DN')                # every column done
    t('SWv', '01', '.', 'R', 'SWd')
    for x in '01':
        t('SWd', x, '.', 'R', f'SWe{x}')
    t('SWe0', '0', '.', 'L', 'SW')
    t('SWe0', '1', '.', 'L', 'TN')
    t('SWe1', '1', '.', 'L', 'SW')
    t('SWe1', '0', '.', 'L', 'TP')
    for u, x, y in (('TP', '1', '0'), ('TN', '0', '1')):
        t(u, '01M', '.', 'L', u)
        t(u, 'B', '.', 'R', u + '2')
        t(u + '2', y, 'B', 'R', 'SWt')            # cancel an opposite unit
        t(u + '2', x + 'M', '.', 'L', u + '3')
        t(u + '3', 'B', x, 'R', 'SWt')
    t('CHK', '01M', '.', 'L', 'CHK')
    t('CHK', 'B', '.', 'R', 'CHK2')
    t('CHK2', 'M', '.', 'R', 'CF')                # T empty: clear the flags, next column
    t('CHK2', '01', '.', 'R', 'NL')               # not: next labeling
    t('CF', '01', '.', 'R', 'CF')
    t('CF', 'M', '.', 'R', 'CFf')
    t('CFf', '01', '0', 'R', 'CFs')
    t('CFs', '01', '.', 'R', 'CFs')
    t('CFs', 'M', '.', 'R', 'CFf')
    t('CFs', 'B', '.', 'L', 'SW')
    t('DN', '01M', '.', 'L', 'DN')
    t('DN', 'B', '.', 'R', 'DN1')
    t('DN1', 'M', '.', 'R', 'DN2')
    t('DN2', '0', '1', 'R', 'CLn')                # labels a permutation: the differences
    t('DN2', '1', '.', 'R', 'NL' if never else 'GRn')    # graceful: next tree
    # ---- the differences: clear flags, marks and d; start at row 1 ----------------------------
    t('CLn', '1', '.', 'R', 'CLn')
    t('CLn', 'M', '.', 'R', 'CLf')
    t('CLf', '01', '0', 'R', 'CLm')
    t('CLm', '01', '0', 'R', 'CLv')
    t('CLm', 'M', '.', 'R', 'CLf')
    t('CLm', 'B', '.', 'L', 'CLz')
    t('CLv', '01', '.', 'R', 'CLd')
    t('CLd', '01', '0', 'R', 'CLe')
    t('CLe', '01', '.', 'R', 'CLr')
    t('CLr', '01', '.', 'R', 'CLm')
    t('CLz', '01M', '.', 'L', 'CLz')
    t('CLz', 'B', '.', 'R', 'CLz1')
    t('CLz1', 'M', '.', 'R', 'CLz2')
    t('CLz2', '1', '.', 'R', 'CLz2')
    t('CLz2', 'M', '.', 'R', 'CLz3')
    t('CLz3', '01', '.', 'R', 'CLz4')
    t('CLz4', '01', '.', 'R', 'CLz4')
    t('CLz4', 'M', '.', 'R', 'DLa')
    # row i: flag it, spend r's first unit, flag row i - 1
    t('DLa', '0', '1', 'R', 'DLb')
    t('DLb', '0', '1', 'L', 'DLc')
    t('DLc', '1', '.', 'L', 'DLd')
    t('DLd', 'M', '.', 'L', 'DLe')
    t('DLe', '01', '.', 'L', 'DLe')
    t('DLe', 'M', '.', 'R', 'DLf')
    t('DLf', '0', '1', 'L', 'WK')
    # walk: per further unit of r_i the upper flag moves up a row
    t('WK', '01M', '.', 'L', 'WK')
    t('WK', 'B', '.', 'R', 'WK1')
    t('WK1', 'M', '.', 'R', 'WK2')
    t('WK2', '1', '.', 'R', 'WK2')
    t('WK2', 'M', '.', 'R', 'WKf')
    t('WKf', '0', '.', 'R', 'WKs')
    t('WKf', '1', '.', 'R', 'WKs2')
    t('WKs', '01', '.', 'R', 'WKs')
    t('WKs', 'M', '.', 'R', 'WKf')
    t('WKs2', '01', '.', 'R', 'WKs2')
    t('WKs2', 'M', '.', 'R', 'WKg')
    t('WKg', '0', '.', 'R', 'WKs2')
    t('WKg', '1', '.', 'R', 'WKm')                # row i
    t('WKm', '1', '.', 'R', 'WKa1')
    skip(t, 'WKa', 4, 'WKm')
    t('WKm', '0', '1', 'R', 'WKb1')
    skip(t, 'WKb', 3, 'WKr')
    t('WKm', 'MB', '.', 'L', 'CM')
    t('WKr', '1', '.', 'L', 'MV')
    t('WKr', '0', '.', 'L', 'CM')                 # r_i spent
    t('MV', '01M', '.', 'L', 'MV')
    t('MV', 'B', '.', 'R', 'MV1')
    t('MV1', 'M', '.', 'R', 'MV2')
    t('MV2', '1', '.', 'R', 'MV2')
    t('MV2', 'M', '.', 'R', 'MVf')
    t('MVf', '0', '.', 'R', 'MVs')
    t('MVf', '1', '0', 'L', 'MV3')
    t('MVs', '01', '.', 'R', 'MVs')
    t('MVs', 'M', '.', 'R', 'MVf')
    t('MV3', 'M', '.', 'L', 'MV4')
    t('MV4', '01', '.', 'L', 'MV4')
    t('MV4', 'M', '.', 'R', 'MV5')
    t('MV5', '01', '1', 'L', 'WK')
    t('CM', '01', '.', 'L', 'CM')                 # unmark row i
    t('CM', 'M', '.', 'R', 'CMf')
    t('CMf', '01', '.', 'R', 'CMm')
    t('CMm', '01', '0', 'R', 'CMa1')
    skip(t, 'CMa', 4, 'CMm')
    t('CMm', 'MB', '.', 'L', 'HA')
    # compare the parent (upper flag) with row i column by column
    t('HA', '01M', '.', 'L', 'HA')
    t('HA', 'B', '.', 'R', 'HA1')
    t('HA1', 'M', '.', 'R', 'HA2')
    t('HA2', '1', '.', 'R', 'HA2')
    t('HA2', 'M', '.', 'R', 'HAf')
    t('HAf', '0', '.', 'R', 'HAs')
    t('HAf', '1', '.', 'R', 'HAm')
    t('HAs', '01', '.', 'R', 'HAs')
    t('HAs', 'M', '.', 'R', 'HAf')
    t('HAm', '1', '.', 'R', 'HAk1')
    skip(t, 'HAk', 4, 'HAm')
    t('HAm', '0', '1', 'R', 'HAv')
    t('HAm', 'M', '.', 'L', 'FN')                 # parent used up: d_i done
    for a in '01':
        t('HAv', a, '.', 'R', f'HB{a}')
        t(f'HB{a}', '01', '.', 'R', f'HB{a}')
        t(f'HB{a}', 'M', '.', 'R', f'HBf{a}')
        t(f'HBf{a}', '0', '.', 'R', f'HB{a}')
        t(f'HBf{a}', '1', '.', 'R', f'HBm{a}')
        t(f'HBm{a}', '1', '.', 'R', f'HBk{a}1')
        skip(t, f'HBk{a}', 4, f'HBm{a}')
        t(f'HBm{a}', '0', '1', 'R', f'HBv{a}')
        t(f'HBv{a}', a, '.', 'L', 'HA')
        t(f'HBv{a}', '1' if a == '0' else '0', '.', 'L', 'DI')
    t('DI', '01', '.', 'L', 'DI')                 # d_i += 1
    t('DI', 'M', '.', 'R', 'DI1')
    t('DI1', '01', '.', 'R', 'DIm')
    t('DIm', '01', '.', 'R', 'DIv')
    t('DIv', '01', '.', 'R', 'DId')
    t('DId', '1', '.', 'R', 'DIe')
    t('DId', '0', '1', 'L', 'HA')
    t('DIe', '01', '.', 'R', 'DIr')
    t('DIr', '01', '.', 'R', 'DIm')
    # unflag and unmark both rows, next row (or, past the last, the sweep with x = d)
    t('FN', '01M', '.', 'L', 'FN')
    t('FN', 'B', '.', 'R', 'FN1')
    t('FN1', 'M', '.', 'R', 'FN2')
    t('FN2', '1', '.', 'R', 'FN2')
    t('FN2', 'M', '.', 'R', 'FNf')
    t('FNf', '0', '.', 'R', 'FNs')
    t('FNf', '1', '0', 'R', 'FPm')
    t('FNs', '01', '.', 'R', 'FNs')
    t('FNs', 'M', '.', 'R', 'FNf')
    t('FPm', '01', '0', 'R', 'FPa1')
    skip(t, 'FPa', 4, 'FPm')
    t('FPm', 'M', '.', 'R', 'FNg')
    t('FNg', '0', '.', 'R', 'FNs2')
    t('FNg', '1', '0', 'R', 'FQm')
    t('FNs2', '01', '.', 'R', 'FNs2')
    t('FNs2', 'M', '.', 'R', 'FNg')
    t('FQm', '01', '0', 'R', 'FQa1')
    skip(t, 'FQa', 4, 'FQm')
    t('FQm', 'M', '.', 'R', 'DLa')
    t('FQm', 'B', '.', 'L', 'SW')
    # ---- next labeling ------------------------------------------------------------------------
    t('NL', '01M', '.', 'R', 'NL')
    t('NL', 'B', '.', 'L', 'NL2')
    t('NL2', '01', '.', 'L', 'NL2')
    t('NL2', 'M', '.', 'R', 'NLf')
    t('NLf', '01', '.', 'R', 'NLm')
    t('NLm', '01', '.', 'R', 'NLv')
    t('NLm', 'MB', '.', 'L', 'NZ')                # the row's v is full
    t('NLv', '0', '1', 'L', 'CA')
    t('NLv', '1', '.', 'R', 'NLk1')
    skip(t, 'NLk', 3, 'NLm')
    t('NZ', '01', '.', 'L', 'NZ')                 # zero it, carry upwards
    t('NZ', 'M', '.', 'R', 'NZf')
    t('NZf', '01', '.', 'R', 'NZ0m')
    t('NZ0m', '01', '.', 'R', 'NZ0v')
    t('NZ0v', '01', '0', 'R', 'NZ0d')
    t('NZ0d', '01', '.', 'R', 'NZ0e')
    t('NZ0e', '1', '.', 'R', 'NZr')
    # (NZ0e, 0): row 0 overflowed, no labeling is graceful -> HALT
    t('NZr', '01', '.', 'R', 'NZm')
    t('NZm', '01', '.', 'R', 'NZv')
    t('NZm', 'MB', '.', 'L', 'NP')
    t('NZv', '01', '0', 'R', 'NZd')
    t('NZd', '01', '.', 'R', 'NZe')
    t('NZe', '01', '.', 'R', 'NZr')
    t('NP', '01', '.', 'L', 'NP')
    t('NP', 'M', '.', 'L', 'NP2')
    t('NP2', '01', '.', 'L', 'NP2')
    t('NP2', 'M', '.', 'R', 'NLf')
    # ---- next tree: v := 0 everywhere, then increment r ------------------------------------------
    t('GRn', '1', '.', 'R', 'GRn')
    t('GRn', 'M', '.', 'R', 'GRf')
    t('GRf', '01', '.', 'R', 'GRm')
    t('GRm', '01', '.', 'R', 'GRv')
    t('GRm', 'M', '.', 'R', 'GRf')
    t('GRm', 'B', '.', 'L', 'TI')
    t('GRv', '01', '0', 'R', 'GRd')
    t('GRd', '01', '.', 'R', 'GRe')
    t('GRe', '01', '.', 'R', 'GRr')
    t('GRr', '01', '.', 'R', 'GRm')
    t('TI', '01', '.', 'L', 'TI')
    t('TI', 'M', '.', 'R', 'TIf')
    t('TIf', '01', '.', 'R', 'TIm')
    t('TIm', '01', '.', 'R', 'TIv')
    t('TIm', 'MB', '.', 'L', 'TR')
    t('TIv', '01', '.', 'R', 'TId')
    t('TId', '01', '.', 'R', 'TIe')
    for x in '01':
        t('TIe', x, '.', 'R', f'TIr{x}')
    t('TIr1', '1', '.', 'R', 'TIm')
    t('TIr1', '0', '1', 'L', 'CA')
    t('TIr0', '0', '.', 'L', 'TR')                # r_i = i: reset to 1, carry upwards
    t('TR', '01', '.', 'L', 'TR')
    t('TR', 'M', '.', 'R', 'TRf')
    t('TRf', '01', '.', 'R', 'TR0m')
    t('TR0m', '01', '.', 'R', 'TR0v')
    t('TR0v', '01', '.', 'R', 'TR0d')
    t('TR0d', '01', '.', 'R', 'TR0e')
    t('TR0e', '1', '.', 'R', 'TR0r')
    t('TR0e', '0', '.', 'L', 'SU')                # row 0: every tree done
    t('TR0r', '01', '1', 'R', 'TRm')
    t('TRm', '01', '.', 'R', 'TRv')
    t('TRm', 'MB', '.', 'L', 'TRp')
    t('TRv', '01', '.', 'R', 'TRd')
    t('TRd', '01', '.', 'R', 'TRe')
    t('TRe', '01', '.', 'R', 'TRr')
    t('TRr', '01', '0', 'R', 'TRm')
    t('TRp', '01', '.', 'L', 'TRp')
    t('TRp', 'M', '.', 'L', 'TRp2')
    t('TRp2', '01', '.', 'L', 'TRp2')
    t('TRp2', 'M', '.', 'R', 'TIf')
    # ---- next n ---------------------------------------------------------------------------------
    t('SU', '01M', '.', 'L', 'SU')
    t('SU', 'B', '.', 'R', 'SU1')
    t('SU1', 'M', '.', 'R', 'SU2')
    t('SU2', '1', '.', 'R', 'SU2')
    t('SU2', 'M', '1', 'R', 'SU6')
    t('SU6', '01M', 'B', 'R', 'SU6')
    t('SU6', 'B', '.', 'L', 'SU8')
    t('SU8', 'B', '.', 'L', 'SU8')
    t('SU8', '1', '.', 'R', 'BA')
    g.states()
    return g, {('NZ0e', '0')}


def trees(n):
    """r = (r_1, ..., r_(n-1)), 1 <= r_i <= i, in odometer order (the last one fastest)."""
    import itertools
    return itertools.product(*[range(1, i + 1) for i in range(1, n)])


def is_graceful(r, L):
    n = len(L)
    d = [0] + [abs(L[i] - L[i - r[i - 1]]) for i in range(1, n)]
    return sorted(L) == list(range(n)) and sorted(d) == list(range(n))


def events(maxn):
    """Reference: (n, r, first graceful L) for every tree with n <= maxn."""
    import itertools
    out = []
    for n in range(2, maxn + 1):
        for r in trees(n):
            L = next(L for L in itertools.product(range(n), repeat=n) if is_graceful(r, L))
            out.append((n, r, L))
    return out
