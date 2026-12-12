"""196 / Lychrel (BB): a 4-symbol logical machine that halts iff the reverse-and-add trajectory of
196 (196, 887, 1675, 7436, ...) reaches a palindrome (the conjecture: it never does).

Decimal digit d is the block 1^(d+1) M.  The tape holds the number x twice, LSD first (S) and
reversed (P = the digits of rev(x), LSD first, i.e. x's digits MSD first), with M's between:

    0 M  P  M...M  S          (the leading "0 M" is a separator; the M run is spent garbage)

so x + rev(x) is a plain zip: digit j of the sum is P_j + S_j + carry.

  compare   P_j against S_j unit by unit (marks 0), for every j: all equal -> x is a palindrome:
            HALT; else every mark is undone;
  add       for j = 0, 1, ...: each unit of P_j (marked 0), then of S_j (turned to M: spent), is
            appended at the right end; the new block, with a carry unit already in it, holds
            P_j + S_j + c + 2 units; counting back 12 units decides the carry: the block drops
            one unit (no carry) or 11 (carry; one of them starts the next block); the finished
            block is copied unit by unit (marks 0) to the left end;
  round end a pending carry becomes a digit-1 block; P's units turn to M, the old separator
            joins the garbage and a new one is written: the new P is the left copy, S the right.

The machine starts with P = 0...0 (one zero per digit) and S = 196: its first round copies 196
into place.
"""
import logic


def lychrel(start=196):
    digits = [int(c) for c in str(start)][::-1]          # LSD first
    cells = '0M' + '1M' * len(digits) + 'M' + ''.join('1' * (d + 1) + 'M' for d in digits)
    g = logic.LTM('I0')
    t = g.t
    for i, c in enumerate(cells):
        last = i == len(cells) - 1
        t(f'I{i}', 'B', c, 'L' if last else 'R', 'RS' if last else f'I{i + 1}')
    # ---- compare P with S ------------------------------------------------------------------------
    t('CQ', '0', '.', 'R', 'CQ')
    t('CQ', 'M', '.', 'R', 'CQm')
    t('CQ', '1', '0', 'R', 'CK')
    t('CQm', '0', '.', 'R', 'CQ')
    t('CQm', '1', '0', 'R', 'CK')
    # (CQm, M): every pair matched -> HALT
    t('CK', '1', '.', 'R', 'XN')                  # P_j goes on
    t('CK', 'M', '.', 'R', 'XAm')                 # P_j ended
    for f in 'NA':
        t(f'X{f}', '01', '.', 'R', f'X{f}')
        t(f'X{f}', 'M', '.', 'R', f'X{f}m')
        t(f'X{f}m', '01', '.', 'R', f'X{f}')
        t(f'X{f}m', 'M', '.', 'R', f'X{f}g')      # P's end
        t(f'X{f}g', '0M', '.', 'R', f'X{f}g')
        t(f'X{f}g', '1', '0', 'R', f'Y{f}')
    t('YN', '1', '.', 'L', 'CL')
    t('YN', 'M', '.', 'L', 'RS')                  # S_j ended first: no palindrome
    t('YA', 'M', '.', 'L', 'CL')
    t('YA', '1', '.', 'L', 'RS')                  # P_j ended first
    t('CL', '01M', '.', 'L', 'CL')
    t('CL', 'B', '.', 'R', 'CQ')
    t('RS', '0', '1', 'L', 'RS')                  # undo the marks (the separator's 0 too) ...
    t('RS', '1M', '.', 'L', 'RS')
    t('RS', 'B', '.', 'R', 'RS2')
    t('RS2', '1', '0', 'R', 'AF')                 # ... and put that one back
    # ---- add: transfer P_j, then S_j -------------------------------------------------------------
    t('AF', 'M', '.', 'R', 'AU')
    t('AU', '1', '0', 'R', 'AK')
    t('AU', 'M', '.', 'R', 'ER')                  # P used up: round end
    t('AK', '1', '.', 'R', 'TRm')
    t('AK', 'M', '.', 'R', 'TSm')                 # P_j's last unit
    t('TRm', '01M', '.', 'R', 'TRm')
    t('TRm', 'B', '1', 'L', 'TLm')
    t('TLm', '1M', '.', 'L', 'TLm')
    t('TLm', '0', '.', 'R', 'AU')                 # P_j's next unit follows its last 0
    t('TSm', '01M', '.', 'R', 'TSm')
    t('TSm', 'B', '1', 'L', 'TSL')
    t('TSL', '1', '.', 'L', 'TSL')                # S_j's next unit follows the first M M
    t('TSL', 'M', '.', 'L', 'TSL2')
    t('TSL2', '1', '.', 'L', 'TSL')
    t('TSL2', 'M', '.', 'R', 'SM')
    t('SM', 'M', '.', 'R', 'SU')
    t('SU', '1', 'M', 'R', 'SK')
    t('SK', '1', '.', 'R', 'TSm')
    t('SK', 'M', '.', 'R', 'TSl')                 # S_j's last unit
    t('TSl', '01M', '.', 'R', 'TSl')
    t('TSl', 'B', '1', 'L', 'K1')
    # ---- the new block: 12 units or more -> carry -------------------------------------------------
    for i in range(1, 11):
        t(f'K{i}', '1', '.', 'L', f'K{i + 1}')
    for i in range(2, 12):
        t(f'K{i}', 'M', '.', 'R', 'NC1')
    t('K11', '1', '.', 'R', 'C1')
    t('C1', '1', 'M', 'R', 'C2')                  # close the block 11 units early ...
    t('C2', '1', '.', 'R', 'E')                   # ... keep a carry unit ...
    t('E', '1', 'B', 'R', 'E')                    # ... and drop the other 9
    t('E', 'B', '.', 'L', 'E2')
    t('E2', 'B', '.', 'L', 'E2')
    t('E2', '1', '.', 'L', 'CL0')
    t('NC1', '1', '.', 'R', 'NC1')
    t('NC1', 'B', '.', 'L', 'NC2')
    t('NC2', '1', 'M', 'L', 'CL0')                # close the block one unit early
    # ---- copy it to the left end ---------------------------------------------------------------
    t('CL0', '01M', '.', 'L', 'CL0')
    t('CL0', 'B', 'M', 'R', 'CR')
    t('CR', '01M', '.', 'R', 'CR')
    t('CR', 'B', '.', 'L', 'CY0')
    t('CY0', '1', '.', 'L', 'CY0')                # past a carry unit
    t('CY0', 'M', '.', 'L', 'CY1')
    t('CY1', '0', '.', 'L', 'CY1')
    t('CY1', '1', '0', 'L', 'CLc')
    t('CY1', 'M', '.', 'R', 'RR')
    t('CLc', '01M', '.', 'L', 'CLc')
    t('CLc', 'B', '1', 'R', 'CR')
    t('RR', '0', '1', 'R', 'RR')
    t('RR', 'M', '.', 'L', 'TLx')
    t('TLx', '1M', '.', 'L', 'TLx')
    t('TLx', '0', '.', 'R', 'AF')                 # P_(j+1) follows P_j's last 0 and M
    # ---- round end ----------------------------------------------------------------------------
    t('ER', '01M', '.', 'R', 'ER')
    t('ER', 'B', '.', 'L', 'ER2')
    t('ER2', '1', '.', 'R', 'ER3')                # a carry unit: make it the digit 1 and copy it
    t('ER3', 'B', '1', 'R', 'ER4')
    t('ER4', 'B', 'M', 'L', 'CL0')
    t('ER2', 'M', '.', 'L', 'SW')
    t('SW', '0', 'M', 'L', 'SW')
    t('SW', '1M', '.', 'L', 'SW')
    t('SW', 'B', 'M', 'L', 'SW2')
    t('SW2', 'B', '0', 'R', 'CQ')
    g.states()
    return g, {('CQm', 'M')}


def decode(tape):
    """(P, S) digit lists, LSD first, from a tape at the start of a compare pass."""
    s = ''.join(tape.get(i, 'B') for i in range(min(tape), max(tape) + 1)).strip('B')
    assert s.startswith('0M'), s
    p, _, rest = s[2:].partition('MM')
    blk = lambda x: [len(b) - 1 for b in x.split('M') if b]
    return blk(p + 'M'), blk(rest.lstrip('M'))


def trajectory(x, rounds):
    out = [x]
    for _ in range(rounds):
        x += int(str(x)[::-1])
        out.append(x)
    return out
