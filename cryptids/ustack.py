"""A unary stack language compiled to 4-symbol logical Turing machines (B M 0 1).

Tape:   [queue] B..B 0 M [s_1] M [s_2] M ... [s_top] M B ...
        `0` is HOME, the `M` after it an empty dummy block (the left wall of the bottom slot);
        each stack value v is `1^v M` (the M is its terminator, T_j for the slot at depth j,
        depth 0 = top).  A FIFO queue of values lives left of HOME as blocks `1^v M` and drifts
        left: `popq` takes its rightmost block, `pushq` adds one at its left end.

Between operations there are no `0` marks on the stack and the head is on T_0 (an op's state
`o<i>m`) or on the blank right of it (state `o<i>`).

A program is a list of operations over *named* slots; the compiler tracks the layout, resolves
names to depths and checks that every label is reached with one layout.

    ('label', L)          ('goto', L)
    ('push', c, name)     ('dup', src, name)     ('drop',)     ('remove', name)
    ('inc', name)         ('dec', name)          in place, any depth (dec needs name >= 1)
    ('add', name)         pop x, y; push x + y   ('sub', name)  pop x, y; push x - y (x >= y)
    ('mul', name)         top *= name            ('div', name)  top //= name    ('mod', name)
    ('replace', name)     name := top; pop
    ('jz', name, L)       branch if name == 0 (no pop)
    ('jzp', L)            pop top, branch if it was 0     ('jeq1p', L)  pop, branch if it was 1
    ('jltp', name, L)     pop top X, branch if X < name
    ('mulnew', x, y, n)   push x * y    ('divnew', x, y, n)  push x // y   ('modnew', x, y, n)
    ('addnew', x, y, n)   push x + y    ('jeq1', name, L)  branch if name == 1 (no pop)
    ('dropn', k)          pop k slots
    ('popq', name)        push the queue's rightmost value     ('pushq',)  move top to the queue
    ('beepn', name)       enter the beep state once per unit of name    ('boop',)
    ('halt',)             a specified halt
"""
import logic


class Compiler:
    def __init__(self):
        self.g = None
        self.halts = set()
        self.beep = None
        self.boop = None

    def t(self, q, syms, w, m, n):
        self.g.t(q, syms, w, m, n)

    def walk(self, q, d, on_blank, syms='01M'):
        """q walks in direction d over syms; on a blank does on_blank."""
        self.t(q, syms, '.', d, q)
        self.t(q, 'B', *on_blank)

    def chain_left(self, p, first, last, on_last, enter=None):
        """States p+'c<j>' (j = first..last) walking left over 0/1 and counting terminators:
        the M read in state c<j> is the j-th; reading c<last>'s M does on_last."""
        for j in range(first, last + 1):
            q = f'{p}c{j}'
            self.t(q, '01', '.', 'L', q)
            if j < last:
                self.t(q, 'M', '.', 'L', f'{p}c{j + 1}')
            else:
                self.t(q, 'M', *on_last)
        return f'{p}c{first}'

    def chain_right(self, p, first, last, on_last):
        for j in range(first, last + 1):
            q = f'{p}r{j}'
            self.t(q, '01', '.', 'R', q)
            if j < last:
                self.t(q, 'M', '.', 'R', f'{p}r{j + 1}')
            else:
                self.t(q, 'M', *on_last)
        return f'{p}r{first}'

    # ---------------------------------------------------------------- gadgets
    # Each gadget gets its prefix p (blank entry p, T_0 entry p+'m'), and exit names:
    # nb (next op, blank entry) and nm (next op, T_0 entry).

    def push(self, p, c, nb):
        seq = ['1'] * c + ['M']
        for i, s in enumerate(seq):
            q = p if i == 0 else f'{p}w{i}'
            self.t(q, 'B', s, 'R', f'{p}w{i + 1}' if i + 1 < len(seq) else nb)

    def drop(self, p, nb):
        self.t(p + 'm', 'M', 'B', 'L', p + 'd')
        self.t(p + 'd', '01', 'B', 'L', p + 'd')
        self.t(p + 'd', 'M', '.', 'R', nb)

    def to_wall(self, p, k, action):
        """from T_0 (state p+'m', reading M) to the left wall T_{k+1} of the slot at depth k."""
        self.t(p + 'm', 'M', '.', 'L', p + 'c1')
        self.chain_left(p, 1, k + 1, action)

    def dup(self, p, k, nb):
        self.to_wall(p, k, ('.', 'R', p + 'S'))
        self.t(p + 'S', '0', '.', 'R', p + 'S')
        self.t(p + 'S', '1', '0', 'R', p + 'C')
        self.t(p + 'S', 'M', '.', 'L', p + 'U')
        self.walk(p + 'C', 'R', ('1', 'L', p + 'K'))
        self.t(p + 'K', '1', '.', 'L', p + 'K')        # over the copy, onto T_0
        self.t(p + 'K', 'M', '.', 'L', p + 'c1')
        self.t(p + 'U', '0', '1', 'L', p + 'U')
        self.t(p + 'U', 'M', '.', 'R', p + 'E')
        self.walk(p + 'E', 'R', ('M', 'R', nb))

    def inc(self, p, k, nb):
        if k == 0:
            self.t(p + 'm', 'M', '1', 'R', p + 'CM')
        else:
            self.t(p + 'm', 'M', '.', 'L', p + 'c1')
            self.chain_left(p, 1, k, ('1', 'R', p + 'CM'))
        self.t(p + 'CM', '1', 'M', 'R', p + 'C1')
        self.t(p + 'CM', 'M', 'M', 'R', p + 'CM')
        self.t(p + 'CM', 'B', 'M', 'R', nb)
        self.t(p + 'C1', '1', '1', 'R', p + 'C1')
        self.t(p + 'C1', 'M', '1', 'R', p + 'CM')

    def carry_left(self, p, k, at_tk):
        """Erase T_0 and shift everything right of T_k one cell left; T_k's cell receives the
        symbol right of it, then at_tk = (move, next)."""
        self.t(p + 'm', 'M', 'B', 'L', p + 'L0M')
        for j in range(k):
            for c in '1M':
                q = f'{p}L{j}{c}'
                self.t(q, '1', c, 'L', f'{p}L{j}1')
                if j < k - 1:
                    self.t(q, 'M', c, 'L', f'{p}L{j + 1}M')
                else:
                    self.t(q, 'M', c, *at_tk)

    def dec(self, p, k, nb, nm):
        if k == 0:
            self.t(p + 'm', 'M', 'B', 'L', p + 'F')
            self.t(p + 'F', '1', 'M', 'R', nb)
            return
        self.carry_left(p, k, ('L', p + 'F'))
        self.t(p + 'F', '01', 'M', 'R', p + 'W')
        self.walk(p + 'W', 'R', ('B', 'L', nm))

    def remove(self, p, k, nm):
        self.carry_left(p, k, ('L', p + 'G'))
        self.t(p + 'G', '01', 'M', 'R', p + 'Wa')     # a unit was left: one more pass
        self.t(p + 'G', 'M', '.', 'R', p + 'Wb')      # the slot is gone
        self.walk(p + 'Wa', 'R', ('B', 'L', p + 'm'))
        self.walk(p + 'Wb', 'R', ('B', 'L', nm))

    def add(self, p, nm):
        self.carry_left(p, 1, ('R', p + 'W'))
        self.walk(p + 'W', 'R', ('B', 'L', nm))

    def jz(self, p, k, nm, zm):
        if k == 0:
            self.t(p + 'm', 'M', '.', 'L', p + 'Z')
        else:
            self.t(p + 'm', 'M', '.', 'L', p + 'c1')
            self.chain_left(p, 1, k, ('.', 'L', p + 'Z'))
        self.t(p + 'Z', '1', '.', 'R', p + 'Wn')
        self.t(p + 'Z', 'M', '.', 'R', p + 'Wz')
        self.walk(p + 'Wn', 'R', ('B', 'L', nm))
        self.walk(p + 'Wz', 'R', ('B', 'L', zm))

    def jzp(self, p, eq1, nb, tb):
        self.t(p + 'm', 'M', 'B', 'L', p + 'Z')
        if not eq1:
            self.t(p + 'Z', 'M', '.', 'R', tb)
            self.t(p + 'Z', '1', 'B', 'L', p + 'E')
        else:
            self.t(p + 'Z', 'M', '.', 'R', nb)
            self.t(p + 'Z', '1', 'B', 'L', p + 'Y')
            self.t(p + 'Y', 'M', '.', 'R', tb)
            self.t(p + 'Y', '1', 'B', 'L', p + 'E')
        self.t(p + 'E', '1', 'B', 'L', p + 'E')
        self.t(p + 'E', 'M', '.', 'R', nb)

    def jltp(self, p, k, nb, tm):
        """pop X (top); branch (to tm) if X < K (slot k >= 1)."""
        self.to_wall(p, k, ('.', 'R', p + 'S'))
        self.t(p + 'S', '0', '.', 'R', p + 'S')
        self.t(p + 'S', '1', '0', 'R', p + 'G')
        self.t(p + 'S', 'M', '.', 'L', p + 'UG')       # K used up: X >= K
        self.walk(p + 'G', 'R', ('B', 'L', p + 'X0'))
        self.t(p + 'X0', 'M', 'B', 'L', p + 'X1')
        self.t(p + 'X1', '1', 'M', 'L', p + 'c1')     # X -= 1, back to K's wall
        self.t(p + 'X1', 'M', '.', 'L', p + 'v2' if k > 1 else p + 'UL')   # X empty: X < K
        if k > 1:
            for j in range(2, k + 1):                  # count T_2..T_k (X is gone)
                q = f'{p}v{j}'
                self.t(q, '01', '.', 'L', q)
                self.t(q, 'M', '.', 'L', f'{p}v{j + 1}' if j < k else p + 'UL')
        self.t(p + 'UL', '0', '1', 'L', p + 'UL')
        self.t(p + 'UL', '1', '.', 'L', p + 'UL')
        self.t(p + 'UL', 'M', '.', 'R', p + 'WL')
        self.walk(p + 'WL', 'R', ('B', 'L', tm))
        self.t(p + 'UG', '0', '1', 'L', p + 'UG')
        self.t(p + 'UG', 'M', '.', 'R', p + 'WG')
        self.walk(p + 'WG', 'R', ('B', 'L', p + 'D'))
        self.t(p + 'D', 'M', 'B', 'L', p + 'D2')
        self.t(p + 'D2', '01', 'B', 'L', p + 'D2')
        self.t(p + 'D2', 'M', '.', 'R', nb)

    def mul(self, p, k, nm):
        """top T *= S (slot k >= 1): the product is built right of T_0, then T is removed."""
        self.to_wall(p, k, ('.', 'R', p + 'SS'))
        self.t(p + 'SS', '0', '.', 'R', p + 'SS')
        self.t(p + 'SS', '1', '0', 'R', p + 'r1')
        self.t(p + 'SS', 'M', '.', 'L', p + 'US')
        self.chain_right(p, 1, k, ('.', 'R', p + 'ST'))   # T_k .. T_1, onto T's first cell
        self.t(p + 'ST', '0', '.', 'R', p + 'ST')
        self.t(p + 'ST', '1', '0', 'R', p + 'CR')
        self.t(p + 'ST', 'M', '.', 'L', p + 'UT')
        self.walk(p + 'CR', 'R', ('1', 'L', p + 'BT'))
        self.t(p + 'BT', '1', '.', 'L', p + 'BT')
        self.t(p + 'BT', 'M', '.', 'L', p + 'BT2')
        self.t(p + 'BT2', '1', '.', 'L', p + 'BT2')
        self.t(p + 'BT2', '0M', '.', 'R', p + 'ST')
        self.t(p + 'UT', '0', '1', 'L', p + 'UT')
        self.t(p + 'UT', 'M', '.', 'L', p + 'u2')        # T_1; on to S's wall T_{k+1}
        for j in range(2, k + 2):
            q = f'{p}u{j}'
            self.t(q, '01', '.', 'L', q)
            self.t(q, 'M', '.', 'L' if j < k + 1 else 'R', f'{p}u{j + 1}' if j < k + 1 else p + 'SS')
        self.t(p + 'US', '0', '1', 'L', p + 'US')
        self.t(p + 'US', 'M', '.', 'R', p + 'TE')
        self.walk(p + 'TE', 'R', ('M', 'R', p + 'Rb'))
        self.t(p + 'Rb', 'B', '.', 'L', p + 'Rm')
        self.remove(p + 'R', 1, nm)

    def divmod(self, p, k, nm, want):
        """top T := T // D or T % D (slot k >= 1, D >= 1).  T's units are consumed (marked)
        one at a time, each marking one unit of D; a full D adds one to the quotient (built
        right of T_0) and is unmarked.  For `mod` the marks left in D at the end are the
        remainder."""
        self.t(p + 'm', 'M', '.', 'L', p + 'A')
        self.t(p + 'A', '01', '.', 'L', p + 'A')
        self.t(p + 'A', 'M', '.', 'R', p + 'ST')         # T_1 -> T's first cell
        self.t(p + 'ST', '0', '.', 'R', p + 'ST')
        self.t(p + 'ST', '1', '0', 'L', p + 'g1')
        self.t(p + 'ST', 'M', '.', 'L', p + 'f1')        # T used up
        for j in range(1, k + 2):                        # T_1 .. T_{k+1}: D's wall
            q = f'{p}g{j}'
            self.t(q, '01', '.', 'L', q)
            self.t(q, 'M', '.', 'L' if j <= k else 'R', f'{p}g{j + 1}' if j <= k else p + 'SD')
        self.t(p + 'SD', '0', '.', 'R', p + 'SD')
        self.t(p + 'SD', '1', '0', 'R', p + 'CK')
        self.t(p + 'CK', '1', '.', 'R', p + 'r1')        # D not full: back to T
        self.t(p + 'CK', 'M', '.', 'R' if want == 'div' else 'L',
               p + 'CQ' if want == 'div' else p + 'UU')  # D full
        self.chain_right(p, 1, k, ('.', 'R', p + 'ST'))  # T_k .. T_1
        if want == 'div':
            self.walk(p + 'CQ', 'R', ('1', 'L', p + 'h0'))
            for j in range(0, k + 1):                    # Q units, T_0 .. T_k
                q = f'{p}h{j}'
                self.t(q, '01', '.', 'L', q)
                self.t(q, 'M', '.', 'L', f'{p}h{j + 1}' if j < k else p + 'UU')
        self.t(p + 'UU', '0', '1', 'L', p + 'UU')        # unmark D
        self.t(p + 'UU', 'M', '.', 'R', p + 'r1')
        # finish: T used up.  f1..fk: T_1 .. T_k, then D's units from the right
        for j in range(1, k + 1):
            q = f'{p}f{j}'
            self.t(q, '01', '.', 'L', q)
            self.t(q, 'M', '.', 'L', f'{p}f{j + 1}' if j < k else p + 'FU')
        if want == 'div':
            self.t(p + 'FU', '0', '1', 'L', p + 'FU')
            self.t(p + 'FU', '1', '.', 'L', p + 'FU')
        else:                                            # each mark: unmark it, append a unit
            self.t(p + 'FU', '1', '.', 'L', p + 'FU')
            self.t(p + 'FU', '0', '1', 'R', p + 'FA')
            self.walk(p + 'FA', 'R', ('1', 'L', p + 'e0'))
            for j in range(0, k + 1):                    # R units, T_0 .. T_k
                q = f'{p}e{j}'
                self.t(q, '01', '.', 'L', q)
                self.t(q, 'M', '.', 'L', f'{p}e{j + 1}' if j < k else p + 'FU')
        self.t(p + 'FU', 'M', '.', 'R', p + 'FE')
        self.walk(p + 'FE', 'R', ('M', 'R', p + 'Rb'))
        self.t(p + 'Rb', 'B', '.', 'L', p + 'Rm')
        self.remove(p + 'R', 1, nm)

    # ---- fused two-operand ops: the result is built right of T_0 as a new slot -----------
    def chain(self, q0, n, d, action):
        """q0..: walk in direction d over 0/1 counting n terminators; the n-th does action."""
        qs = [q0] + [f'{q0}_{j}' for j in range(1, n)]
        for j, q in enumerate(qs):
            self.t(q, '01', '.', d, q)
            if j < n - 1:
                self.t(q, 'M', '.', d, qs[j + 1])
            else:
                self.t(q, 'M', *action)
        return q0

    @staticmethod
    def from_inside(s, w):
        """inside slot s (or the new slot right of T_0: s = -1) to wall T_w: (dir, count)."""
        return ('L', w - s) if w > s else ('R', s - w + 1)

    @staticmethod
    def from_wall(v, w):
        """standing on T_v (just read) to wall T_w (w != v): (dir, count)."""
        return ('L', w - v) if w > v else ('R', v - w)

    def go(self, q, how, action):
        d, n = how
        return self.chain(q, n, d, action)

    def entry_to(self, p, w, action):
        """op entry on T_0 -> wall T_w (w >= 1)."""
        self.t(p + 'm', 'M', '.', 'L', p + 'e')
        self.go(p + 'e', ('L', w), action)

    def mulnew(self, p, kx, ky, nb):
        assert kx != ky
        self.entry_to(p, ky + 1, ('.', 'R', p + 'YS'))
        d, _ = self.from_inside(ky, kx + 1)
        self.t(p + 'YS', '0', '.', 'R', p + 'YS')
        self.t(p + 'YS', '1', '0', d, p + 'yx')
        self.t(p + 'YS', 'M', '.', 'L', p + 'UY')
        self.go(p + 'yx', self.from_inside(ky, kx + 1), ('.', 'R', p + 'XS'))
        self.t(p + 'XS', '0', '.', 'R', p + 'XS')
        self.t(p + 'XS', '1', '0', 'R', p + 'CR')
        self.t(p + 'XS', 'M', '.', 'L', p + 'UX')
        self.walk(p + 'CR', 'R', ('1', 'L', p + 'bk'))
        self.go(p + 'bk', self.from_inside(-1, kx + 1), ('.', 'R', p + 'XS'))
        self.t(p + 'UX', '0', '1', 'L', p + 'UX')
        d, _ = self.from_wall(kx + 1, ky + 1)
        self.t(p + 'UX', 'M', '.', d, p + 'xy')
        self.go(p + 'xy', self.from_wall(kx + 1, ky + 1), ('.', 'R', p + 'YS'))
        self.t(p + 'UY', '0', '1', 'L', p + 'UY')
        self.t(p + 'UY', 'M', '.', 'R', p + 'TE')
        self.walk(p + 'TE', 'R', ('M', 'R', nb))

    def addnew(self, p, kx, ky, nb):
        """push X + Y: copy X's units, then Y's, into one new slot."""
        self.entry_to(p, kx + 1, ('.', 'R', p + 'XS'))
        for S, k, nxt in (('X', kx, 'Y'), ('Y', ky, None)):
            self.t(p + S + 'S', '0', '.', 'R', p + S + 'S')
            self.t(p + S + 'S', '1', '0', 'R', p + S + 'CR')
            self.t(p + S + 'S', 'M', '.', 'L', p + S + 'U')
            self.walk(p + S + 'CR', 'R', ('1', 'L', p + S + 'bk'))
            self.go(p + S + 'bk', self.from_inside(-1, k + 1), ('.', 'R', p + S + 'S'))
            self.t(p + S + 'U', '0', '1', 'L', p + S + 'U')
            if nxt:
                d, _ = self.from_wall(kx + 1, ky + 1)
                self.t(p + S + 'U', 'M', '.', d, p + 'xy')
                self.go(p + 'xy', self.from_wall(kx + 1, ky + 1), ('.', 'R', p + 'YS'))
            else:
                self.t(p + S + 'U', 'M', '.', 'R', p + 'TE')
        self.walk(p + 'TE', 'R', ('M', 'R', nb))

    def divmodnew(self, p, kx, ky, want, nb):
        """push X // D or X % D (D = slot ky >= 1 unit).  X's units are marked one by one, each
        marking a unit of D; a full D adds a unit to the quotient and is unmarked."""
        assert kx != ky
        self.entry_to(p, kx + 1, ('.', 'R', p + 'XS'))
        d, _ = self.from_inside(kx, ky + 1)
        self.t(p + 'XS', '0', '.', 'R', p + 'XS')
        self.t(p + 'XS', '1', '0', d, p + 'xd')
        self.t(p + 'XS', 'M', '.', 'L', p + 'UXf')          # X used up
        self.go(p + 'xd', self.from_inside(kx, ky + 1), ('.', 'R', p + 'SD'))
        self.t(p + 'SD', '0', '.', 'R', p + 'SD')
        self.t(p + 'SD', '1', '0', 'R', p + 'CK')
        d, _ = self.from_inside(ky, kx + 1)
        self.t(p + 'CK', '1', '.', d, p + 'dx')              # D not full: back to X
        self.go(p + 'dx', self.from_inside(ky, kx + 1), ('.', 'R', p + 'XS'))
        if want == 'div':
            self.t(p + 'CK', 'M', '.', 'R', p + 'CQ')        # D full: quotient += 1
            self.walk(p + 'CQ', 'R', ('1', 'L', p + 'qb'))
            self.go(p + 'qb', self.from_inside(-1, ky), ('.', 'L', p + 'UD'))
        else:
            self.t(p + 'CK', 'M', '.', 'L', p + 'UD')
        self.t(p + 'UD', '0', '1', 'L', p + 'UD')
        d, _ = self.from_wall(ky + 1, kx + 1)
        self.t(p + 'UD', 'M', '.', d, p + 'wx')
        self.go(p + 'wx', self.from_wall(ky + 1, kx + 1), ('.', 'R', p + 'XS'))
        # finish: unmark X, then D (div) / turn D's marks into the remainder (mod)
        self.t(p + 'UXf', '0', '1', 'L', p + 'UXf')
        d, _ = self.from_wall(kx + 1, ky + 1)
        self.t(p + 'UXf', 'M', '.', d, p + 'fd')
        self.go(p + 'fd', self.from_wall(kx + 1, ky + 1), ('.', 'R', p + 'MD'))
        if want == 'div':
            self.t(p + 'MD', '0', '1', 'R', p + 'MD')
        else:
            self.t(p + 'MD', '0', '1', 'R', p + 'MA')
            self.walk(p + 'MA', 'R', ('1', 'L', p + 'mb'))
            self.go(p + 'mb', self.from_inside(-1, ky + 1), ('.', 'R', p + 'MD'))
        self.t(p + 'MD', '1', '.', 'R', p + 'MD')
        self.t(p + 'MD', 'M', '.', 'R', p + 'TE')
        self.walk(p + 'TE', 'R', ('M', 'R', nb))

    def jeq1(self, p, k, nm, tm):
        """branch (no pop) if slot k == 1."""
        if k == 0:
            self.t(p + 'm', 'M', '.', 'L', p + 'Z')
        else:
            self.t(p + 'm', 'M', '.', 'L', p + 'e')
            self.go(p + 'e', ('L', k), ('.', 'L', p + 'Z'))
        self.t(p + 'Z', '1', '.', 'L', p + 'Z2')
        self.t(p + 'Z', 'M', '.', 'R', p + 'Wn')
        self.t(p + 'Z2', '1', '.', 'R', p + 'Wn')
        self.t(p + 'Z2', 'M', '.', 'R', p + 'Wy')
        self.walk(p + 'Wn', 'R', ('B', 'L', nm))
        self.walk(p + 'Wy', 'R', ('B', 'L', tm))

    def dropn(self, p, n, nb):
        self.t(p + 'm', 'M', 'B', 'L', p + 'd1' if n > 1 else p + 'dz')
        for j in range(1, n):
            q = f'{p}d{j}'
            self.t(q, '01', 'B', 'L', q)
            self.t(q, 'M', 'B', 'L', f'{p}d{j + 1}' if j + 1 < n else p + 'dz')
        self.t(p + 'dz', '01', 'B', 'L', p + 'dz')
        self.t(p + 'dz', 'M', '.', 'R', nb)

    def popq(self, p, nb):
        self.t(p + 'm', '1M', '.', 'L', p + 'm')
        self.t(p + 'm', '0', '.', 'L', p + 'P1')
        self.t(p + 'P1', 'B', '.', 'L', p + 'P1')
        self.t(p + 'P1', 'M', '.', 'L', p + 'P2')
        self.t(p + 'P2', '1', 'M', 'R', p + 'P3')
        self.t(p + 'P2', 'MB', '.', 'R', p + 'P4')
        self.t(p + 'P3', 'M', 'B', 'R', p + 'P5')
        self.t(p + 'P4', 'M', 'B', 'R', p + 'P6')
        for a, b, w, nx in ((p + 'P5', p + 'P5b', '1', p + 'm'), (p + 'P6', p + 'P6b', 'M', nb)):
            self.t(a, 'B', '.', 'R', a)
            self.t(a, '0', '.', 'R', b)
            self.walk(b, 'R', (w, 'L' if w == '1' else 'R', nx), syms='1M')

    def pushq(self, p, nb):
        for a, b, c, w in ((p + 'm', p + 'Q1', p + 'Q2', 'M'), (p + 'QA', p + 'QB', p + 'QC', '1')):
            self.t(a, 'B1M', '.', 'L', a)
            self.t(a, '0', '.', 'L', b)
            self.t(b, 'B', '.', 'L', b)
            self.t(b, '1M', '.', 'L', c)
            self.t(c, '1M', '.', 'L', c)
            self.t(c, 'B', w, 'R', p + 'Q3')
        self.t(p + 'Q3', '1M', '.', 'R', p + 'Q3')
        self.t(p + 'Q3', 'B', '.', 'R', p + 'Q4')
        self.t(p + 'Q4', 'B', '.', 'R', p + 'Q4')
        self.t(p + 'Q4', '0', '.', 'R', p + 'Q5')
        self.walk(p + 'Q5', 'R', ('B', 'L', p + 'Q6'), syms='1M')
        self.t(p + 'Q6', 'M', 'B', 'L', p + 'Q7')
        self.t(p + 'Q7', '1', 'M', 'R', p + 'QA')
        self.t(p + 'Q7', 'M', '.', 'R', nb)

    def beepn(self, p, k, nm):
        self.to_wall(p, k, ('.', 'R', p + 'BS'))
        self.t(p + 'BS', '1', '.', 'R', p + 'BEEP')
        self.t(p + 'BS', 'M', '.', 'R', p + 'BW')
        self.t(p + 'BEEP', '1', '.', 'R', p + 'BEEP')
        self.t(p + 'BEEP', 'M', '.', 'R', p + 'BW')
        self.walk(p + 'BW', 'R', ('B', 'L', nm))
        assert self.beep is None, 'one beepn per program'
        self.beep = p + 'BEEP'


def expand(prog):
    """Rewrite composite ops (sub, replace) into primitives with private labels."""
    out, n = [], 0
    for op in prog:
        if op[0] == 'sub':
            n += 1
            l1, l2 = f'_s{n}a', f'_s{n}b'
            out += [('label', l1), ('jz', '_TOP', l2), ('dec', '_TOP'), ('dec', '_NOS'),
                    ('goto', l1), ('label', l2), ('drop',), ('_rename', op[1])]
        elif op[0] == 'replace':
            n += 1
            l1, l2, l3 = f'_r{n}a', f'_r{n}b', f'_r{n}c'
            v = op[1]
            out += [('label', l1), ('jz', v, l2), ('dec', v), ('goto', l1),
                    ('label', l2), ('jz', '_TOP', l3), ('dec', '_TOP'), ('inc', v), ('goto', l2),
                    ('label', l3), ('drop',)]
        else:
            out.append(op)
    return out


def build(prog, queue=(), start_layout=()):
    """Compile a program.  The machine first writes the initial queue (values, leftmost
    first), HOME and the dummy slot, then runs prog from an empty stack.  Returns
    (LTM, halts, beep_state, boop_state, info) where info maps op index -> (op, layout)."""
    C = Compiler()
    C.g = logic.LTM('i0')
    prog = expand(prog)
    # ---- layout pass ---------------------------------------------------------
    lay = list(start_layout)
    at_label = {}
    layouts = []
    reach = True
    for i, op in enumerate(prog):
        if op[0] == 'label':
            if op[1] in at_label:
                if reach:
                    assert at_label[op[1]] == lay, ('layout mismatch at', op[1], lay, at_label[op[1]])
                lay = list(at_label[op[1]])
            else:
                assert reach, ('unreachable label', op[1])
                at_label[op[1]] = list(lay)
            reach = True
            layouts.append(list(lay))
            continue
        layouts.append(list(lay))
        if not reach:
            raise AssertionError(('unreachable op', i, op))
        k = None

        def depth(name):
            if name == '_TOP':
                return 0
            if name == '_NOS':
                return 1
            return len(lay) - 1 - lay.index(name)
        kind = op[0]
        if kind == 'push':
            lay.append(op[2])
        elif kind == 'dup':
            lay.append(op[2])
        elif kind in ('drop', 'pushq', 'jzp', 'jeq1p', 'jltp'):
            lay.pop()
        elif kind == 'remove':
            lay.remove(op[1])
        elif kind in ('add', 'sub'):
            lay.pop(); lay.pop(); lay.append(op[1])
        elif kind == '_rename':
            lay[-1] = op[1]
        elif kind == '_rename_all':
            assert len(op[1]) == len(lay), (op, lay)
            lay = list(op[1])
        elif kind == 'popq':
            lay.append(op[1])
        elif kind in ('mulnew', 'divnew', 'modnew', 'addnew'):
            lay.append(op[3])
        elif kind == 'dropn':
            del lay[len(lay) - op[1]:]
        if kind in ('goto', 'halt'):
            reach = False
        # branch targets
        tgt = {'goto': 1, 'jz': 2, 'jzp': 1, 'jeq1p': 1, 'jltp': 2, 'jeq1': 2}.get(kind)
        if tgt is not None:
            L = op[tgt]
            if L in at_label:
                assert at_label[L] == lay, ('layout mismatch jumping to', L, lay, at_label[L])
            else:
                at_label[L] = list(lay)
    # ---- resolve labels to op indices (skipping labels/gotos/renames) --------
    def real(i):
        seen = set()
        while i < len(prog):
            op = prog[i]
            if op[0] in ('label', '_rename', '_rename_all'):
                i += 1
            elif op[0] == 'goto':
                assert i not in seen, 'goto loop'
                seen.add(i)
                i = label_at[op[1]]
            else:
                return i
        raise AssertionError('falls off the end')
    label_at = {op[1]: i for i, op in enumerate(prog) if op[0] == 'label'}
    name = lambda i: f'o{real(i)}'
    # ---- init: queue, HOME, dummy slot ----------------------------------------
    cells = []
    for v in queue:
        cells += ['1'] * v + ['M']
    cells += ['B', '0', 'M']
    for j, s in enumerate(cells):
        C.t(f'i{j}', 'B', s, 'R', f'i{j + 1}' if j + 1 < len(cells) else name(0))
    # ---- ops -------------------------------------------------------------------
    for i, op in enumerate(prog):
        kind = op[0]
        if kind in ('label', 'goto', '_rename', '_rename_all'):
            continue
        lay = layouts[i]

        def depth(n_):
            if n_ == '_TOP':
                return 0
            if n_ == '_NOS':
                return 1
            return len(lay) - 1 - lay.index(n_)
        p = f'o{i}'
        nb, nm = name(i + 1) if kind not in ('halt',) else None, None
        if nb:
            nm = nb + 'm'
        # blank entry: step onto T_0
        if kind != 'push' and kind != 'boop':
            C.t(p, 'B', '.', 'L', p + 'm')
        L = lambda lab: name(label_at[lab])
        if kind == 'push':
            C.push(p, op[1], nb)
            C.t(p + 'm', 'M', '.', 'R', p)
        elif kind == 'dup':
            C.dup(p, depth(op[1]), nb)
        elif kind == 'drop':
            C.drop(p, nb)
        elif kind == 'remove':
            C.remove(p, depth(op[1]), nm)
        elif kind == 'inc':
            C.inc(p, depth(op[1]), nb)
        elif kind == 'dec':
            C.dec(p, depth(op[1]), nb, nm)
        elif kind == 'add':
            C.add(p, nm)
        elif kind == 'jz':
            C.jz(p, depth(op[1]), nm, L(op[2]) + 'm')
        elif kind in ('jzp', 'jeq1p'):
            C.jzp(p, kind == 'jeq1p', nb, L(op[1]))
        elif kind == 'jltp':
            C.jltp(p, depth(op[1]), nb, L(op[2]) + 'm')
        elif kind == 'mul':
            C.mul(p, depth(op[1]), nm)
        elif kind in ('div', 'mod'):
            C.divmod(p, depth(op[1]), nm, kind)
        elif kind == 'mulnew':
            C.mulnew(p, depth(op[1]), depth(op[2]), nb)
        elif kind == 'addnew':
            C.addnew(p, depth(op[1]), depth(op[2]), nb)
        elif kind in ('divnew', 'modnew'):
            C.divmodnew(p, depth(op[1]), depth(op[2]), kind[:3], nb)
        elif kind == 'jeq1':
            C.jeq1(p, depth(op[1]), nm, L(op[2]) + 'm')
        elif kind == 'dropn':
            C.dropn(p, op[1], nb)
        elif kind == 'popq':
            C.popq(p, nb)
        elif kind == 'pushq':
            C.pushq(p, nb)
        elif kind == 'beepn':
            C.beepn(p, depth(op[1]), nm)
        elif kind == 'boop':
            C.t(p, 'B', '.', 'L', nm)                   # the boop state: entered on the blank
            C.t(p + 'm', 'M', '.', 'R', p)
            C.boop = p
        elif kind == 'halt':
            C.t(p + 'm', 'M', '.', 'R', p + 'H')
            C.halts.add((p + 'H', 'B'))
        else:
            raise ValueError(op)
    g = prune(C.g, C.halts)
    g.beep = C.beep
    return g, C.halts, C.beep, C.boop, list(zip(prog, layouts))


def prune(g, halts):
    """Drop states unreachable from the start."""
    seen, todo = {g.start}, [g.start]
    while todo:
        q = todo.pop()
        for s in 'BM01':
            tr = g.d.get((q, s))
            if tr and tr[2] not in seen:
                seen.add(tr[2])
                todo.append(tr[2])
    g2 = logic.LTM(g.start)
    g2.d = {k: v for k, v in g.d.items() if k[0] in seen}
    return g2


def run(g, steps, tape=None, watch=None):
    """Simulate; watch(q, tape, h) is called on every step.  Returns (how, q, tape, h, n)."""
    tape = {} if tape is None else tape
    h, q = 0, g.start
    for n in range(steps):
        if watch:
            watch(q, tape, h)
        tr = g.d.get((q, tape.get(h, 'B')))
        if tr is None:
            return 'halt', q, tape, h, n
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    return 'steps', q, tape, h, steps


def stack(tape):
    """(queue values, stack values) read from a tape between operations."""
    lo, hi = min(tape), max(tape)
    s = ''.join(tape.get(i, 'B') for i in range(lo, hi + 1))
    q, _, st = s.partition('0')
    qv = [len(x) for x in q.strip('B').split('M')[:-1]] if q.strip('B') else []
    sv = [len(x) for x in st.rstrip('B').split('M')[1:-1]]
    return qv, sv
