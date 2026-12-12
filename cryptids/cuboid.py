"""Perfect cuboid (BB): a 4-symbol logical machine that halts iff some cuboid with positive integer
edges a, b, c has all three face diagonals and the space diagonal integral, i.e. iff
a^2+b^2, a^2+c^2, b^2+c^2 and a^2+b^2+c^2 are all perfect squares.  No multiplication anywhere:
squares are built as sums of odd numbers and tested by subtracting odd numbers.

Tape (blank elsewhere), symbols B M 0 1:

    S  W0  a  W1  b  W2  c  W3  T  W4  O  W5
    1^s M 1^a M 1^b M 1^c M 1^t M 1^o M

  S  a scratch sum, growing/shrinking at its *left* end (left of S is blank)
  a,b,c  the edges (all >= 1).  Every composition a+b+c = N of N = 3, 4, 5, ... is visited, so
         every triple is reached; moving a wall one cell is all the enumeration ever does
  T  the step counter of the current test (1..14), O the odd number in use

Per triple the steps T = 1..14 are:   A B Q   A C Q   B C Q   A B C Q   HALT
  X in {A,B,C}:  S += x^2   (mark x's units left to right; per unit add O to S, then O += 2)
  Q:             subtract O = 1, 3, 5, ... from S; S runs out exactly at a round's end iff square.
                 not a square -> next composition; square -> next step.
After a successful step T += 1 and O := 1; the counter T is read by walking over it (states C<k>).

Marks: the unit of x being squared and the used units of O are marked `0`; O is used from the right,
so a walk left from O meets a `0` only inside x (squaring) and none at all (square test) - one
walker serves both: it appends to S if it saw a `0`, erases from S otherwise.
"""
import logic

STEPS = 'ABQACQBCQABCQ'          # T = 1..13; T = 14 halts


def cuboid(halt_at=14):
    """The machine.  halt_at < 14 halts earlier (a test oracle: halt_at=4 halts at the first
    composition with a^2+b^2 square).  Returns (LTM, set of specified-halt (state, symbol))."""
    g = logic.LTM('IN')
    ANY = 'BM01'
    # ---- init: write W0, then the tail chain writes a=b=c=T=O=1 and all walls ----------------
    g.t('IN', 'B', 'M', 'R', 't0')
    chain = ['t0', 't1', 't2', 't3', 't4', 't5', 't6', 't7', 't8', 't9']
    for i, q in enumerate(chain):
        g.t(q, ANY, '1' if i % 2 == 0 else 'M', 'R', chain[i + 1] if i + 1 < 10 else 'ER')
    # t5 writes W3, t6 T=1, t7 W4, t8 O=1, t9 W5; then erase the stale tail, back to T, count it
    g.t('ER', 'M01', 'B', 'R', 'ER')
    g.t('ER', 'B', '.', 'L', 'BK')
    g.t('BK', 'B', '.', 'L', 'BK')
    g.t('BK', 'M', '.', 'L', 'BK2')
    g.t('BK2', '1', '.', 'L', 'BK2')
    g.t('BK2', 'M', '.', 'L', 'C0')
    # ---- read T and dispatch (head arrives on W3) --------------------------------------------
    halts = set()
    for k in range(0, halt_at + 1):
        if k < halt_at:
            g.t(f'C{k}', '1', '.', 'L', f'C{k + 1}')
        if k == halt_at:
            halts.add((f'C{k}', 'M'))       # every test passed: a perfect cuboid
        elif k >= 1:
            st = STEPS[k - 1]
            if st == 'Q':
                g.t(f'C{k}', 'M', '.', 'R', 'CP')
            else:
                g.t(f'C{k}', 'M', '.', 'L', {'C': 'Nav1', 'B': 'Nav2', 'A': 'Nav3'}[st])
    # walk left from W3 to the chosen edge, mark its first unit
    g.t('Nav3', '1', '.', 'L', 'Nav3')
    g.t('Nav3', 'M', '.', 'L', 'Nav2')
    g.t('Nav2', '1', '.', 'L', 'Nav2')
    g.t('Nav2', 'M', '.', 'L', 'Nav1')
    g.t('Nav1', '1', '.', 'L', 'Nav1')
    g.t('Nav1', 'M', '.', 'R', 'MK')
    g.t('MK', '1', '0', 'R', 'CP')          # mark the next unit of x
    g.t('MK', 'M', '.', 'L', 'RX')          # x exhausted: restore it, step done
    g.t('RX', '0', '1', 'L', 'RX')
    g.t('RX', 'M', '.', 'R', 'SD')
    # ---- one unit of O: go to O's right end, mark its rightmost unused unit -----------------
    g.t('CP', 'M01', '.', 'R', 'CP')
    g.t('CP', 'B', '.', 'L', 'CP2')
    g.t('CP2', 'M', '.', 'L', 'CS')
    g.t('CS', '0', '.', 'L', 'CS')
    g.t('CS', '1', '0', 'L', 'W')
    g.t('CS', 'M', '.', 'R', 'RA')          # O used up: restore it, O += 2
    # the walker: to S's left end; a `0` on the way means we are squaring (append), else erase
    g.t('W', 'M1', '.', 'L', 'W')
    g.t('W', '0', '.', 'L', 'W0')
    g.t('W', 'B', '.', 'R', 'IE')
    g.t('W0', 'M01', '.', 'L', 'W0')
    g.t('W0', 'B', '1', 'R', 'CP')          # S += 1
    g.t('IE', '1', 'B', 'R', 'CP')          # S -= 1
    g.t('IE', 'M', '.', 'R', 'N0')          # S ran out mid-round: not a square -> next triple
    # ---- O used up: restore O, O += 2, then look left for the next unit of x ------------------
    g.t('RA', '0', '1', 'R', 'RA')
    g.t('RA', 'M', '1', 'R', 'RA2')
    g.t('RA2', 'B', '1', 'R', 'RA3')
    g.t('RA3', 'B', 'M', 'L', 'LF')
    g.t('LF', 'M1', '.', 'L', 'LF')
    g.t('LF', '0', '.', 'R', 'MK')          # squaring: the next unit of x
    g.t('LF', 'B', '.', 'R', 'IY')          # testing: round over; is S empty?
    g.t('IY', 'M', '.', 'R', 'SD')          # S ran out exactly: a square -> step done
    g.t('IY', '1', '.', 'R', 'CP')          # next round
    # ---- step done: T += 1, O := 1 -----------------------------------------------------------
    g.t('SD', 'M01', '.', 'R', 'SD')
    g.t('SD', 'B', '.', 'L', 'SDa')
    g.t('SDa', 'M', '.', 'L', 'SDb')
    g.t('SDb', '1', '.', 'L', 'SDb')
    g.t('SDb', 'M', '1', 'R', 't7')
    # ---- next composition (head on W0, S empty) ----------------------------------------------
    g.t('N0', '1', '.', 'R', 'N0')
    g.t('N0', 'M', '.', 'R', 'N1')
    g.t('N1', '1', '.', 'R', 'N1')
    g.t('N1', 'M', '1', 'R', 'N2')          # erase W2 (every case moves it)
    g.t('N2', '1', '.', 'R', 'N3')
    g.t('N3', '1', '.', 'L', 'N4')          # c >= 2: (a, b+1, c-1)
    g.t('N4', '1', 'M', 'R', 'TO3')
    g.t('N3', 'M', '.', 'L', 'NL')          # c == 1
    g.t('NL', '1', '.', 'L', 'NL')
    g.t('NL', 'M', '1', 'R', 'NA1')         # W1 moves right one cell
    g.t('NA1', '1', 'M', 'R', 'NA2')
    g.t('NA2', '1', '.', 'R', 'NA3')
    g.t('NA3', '1', '.', 'R', 'NA4')
    g.t('NA4', '1', '.', 'L', 'NA5')        # b >= 2: (a+1, 1, b-1)
    g.t('NA5', '1', 'M', 'R', 'TO3')
    g.t('NA4', 'M', '1', 'R', 'NB2')        # b == 1: (1, 1, a+1), N += 1
    g.t('NB2', '1', 'M', 'L', 'NB3')
    g.t('NB3', '1', '.', 'L', 'NB3')
    g.t('NB3', 'M', '1', 'L', 'NB4')
    g.t('NB4', '1', '.', 'L', 'NB4')
    g.t('NB4', 'M', '.', 'R', 'NB5')
    g.t('NB5', '1', '.', 'R', 'NB6')
    g.t('NB6', '1', 'M', 'R', 'NB7')
    g.t('NB7', '1', '.', 'R', 'NB8')
    g.t('NB8', '1', 'M', 'R', 'TO3')
    g.t('TO3', '1', '.', 'R', 'TO3')
    g.t('TO3', 'M', 'M', 'R', 't6')         # on W3: rewrite the tail T = O = 1
    return g, halts


def decode(tape):
    """(a, b, c) from a tape dict (logical symbols)."""
    cells = [tape.get(i, 'B') for i in range(min(tape), max(tape) + 1)]
    s = ''.join(cells).strip('B')
    parts = s.split('M')
    return tuple(len(p) for p in parts[1:4])
