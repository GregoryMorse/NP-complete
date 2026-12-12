"""Reusable 4-symbol (B M 0 1) unary gadgets for the cryptid machines.

Each gadget is a `native.logic.LTM` fragment with documented tape and head-position contracts. They
are composed (by renaming states and sharing entry/exit positions) into whole machines, which are
then compiled to 2-symbol tables (`cryptids/compile42.py`) and golfed (`cryptids/tm.py`).

Convention: unary numbers are blocks of `1`, delimited by `M`. "Head on the left wall" means the
head sits on the `M` immediately left of the first operand.
"""
import logic


def copy_block(p='cp', done='done'):
    """`M 1^n M B...` (head on left wall) -> `M 1^n M 1^n M` (head on left wall, state `done`).

    States are prefixed with `p`.  Copies the source block to a fresh block on the right and walls
    it off with `M`, leaving the source intact.
    """
    m = logic.LTM(p + '0')
    s = lambda x: p + x
    m.t(s('0'), 'M', '.', 'R', s('find'))
    m.t(s('find'), '1', '0', 'R', s('carry'))      # mark a source 1, carry a unit right
    m.t(s('find'), '0', '.', 'R', s('find'))
    m.t(s('find'), 'M', '.', 'R', s('rwall'))      # source done -> place right wall, restore
    m.t(s('carry'), '1', '.', 'R', s('carry'))
    m.t(s('carry'), '0', '.', 'R', s('carry'))
    m.t(s('carry'), 'M', '.', 'R', s('carry'))
    m.t(s('carry'), 'B', '1', 'L', s('back'))      # append to dest end
    m.t(s('back'), '1', '.', 'L', s('back'))
    m.t(s('back'), '0', '.', 'L', s('back'))
    m.t(s('back'), 'M', '.', 'L', s('back2'))
    m.t(s('back2'), '1', '.', 'L', s('back2'))
    m.t(s('back2'), '0', '.', 'L', s('back2'))
    m.t(s('back2'), 'M', '.', 'R', s('find'))
    m.t(s('rwall'), '1', '.', 'R', s('rwall'))
    m.t(s('rwall'), 'B', 'M', 'L', s('rest'))      # dest end -> right wall
    m.t(s('rest'), '1', '.', 'L', s('rest'))
    m.t(s('rest'), '0', '1', 'L', s('rest'))
    m.t(s('rest'), 'M', '.', 'L', s('rest2'))
    m.t(s('rest2'), '1', '.', 'L', s('rest2'))
    m.t(s('rest2'), '0', '1', 'L', s('rest2'))
    m.t(s('rest2'), 'M', '.', 'R', done)           # head ends at cell right of left wall
    return m


def mod_block(p='md', div='DIV', ndiv='NDIV'):
    """`M 1^m M 1^d M` (head on left wall, m>=1, d>=1) -> state `div` if d|m else `ndiv`.

    Tape restored to `M 1^m M 1^d M`, head one cell right of the left wall.  A single hole walks the
    d-block, advancing once per 1 of m (wrapping at the right wall); the remainder is the hole's
    final position.  States prefixed with `p`.
    """
    m = logic.LTM(p + 'init')
    s = lambda x: p + x
    m.t(s('init'), 'M', '.', 'R', s('i1'))
    m.t(s('i1'), '1', '.', 'R', s('i1'))
    m.t(s('i1'), 'M', '.', 'R', s('i2'))
    m.t(s('i2'), '1', '0', 'L', s('tolw'))         # d[0] := hole
    m.t(s('tolw'), '1', '.', 'L', s('tolw'))
    m.t(s('tolw'), '0', '.', 'L', s('tolw'))
    m.t(s('tolw'), 'M', '.', 'L', s('tolw2'))
    m.t(s('tolw2'), '1', '.', 'L', s('tolw2'))
    m.t(s('tolw2'), '0', '.', 'L', s('tolw2'))
    m.t(s('tolw2'), 'M', '.', 'R', s('scan'))
    m.t(s('scan'), '1', '0', 'R', s('adv'))        # consume an m-unit
    m.t(s('scan'), '0', '.', 'R', s('scan'))
    m.t(s('scan'), 'M', '.', 'R', s('fin'))        # all consumed
    m.t(s('adv'), '1', '.', 'R', s('adv'))
    m.t(s('adv'), '0', '.', 'R', s('adv'))
    m.t(s('adv'), 'M', '.', 'R', s('hole'))
    m.t(s('hole'), '1', '.', 'R', s('hole'))
    m.t(s('hole'), '0', '1', 'R', s('adv2'))       # fill current hole, look right
    m.t(s('adv2'), '1', '0', 'L', s('ret'))        # next cell is the new hole
    m.t(s('adv2'), 'M', '.', 'L', s('wrap'))       # right wall -> wrap
    m.t(s('wrap'), '1', '.', 'L', s('wrap'))
    m.t(s('wrap'), 'M', '.', 'R', s('wrap0'))
    m.t(s('wrap0'), '1', '0', 'L', s('ret'))       # d[0] := hole
    m.t(s('ret'), '1', '.', 'L', s('ret'))
    m.t(s('ret'), '0', '.', 'L', s('ret'))
    m.t(s('ret'), 'M', '.', 'L', s('ret2'))
    m.t(s('ret2'), '1', '.', 'L', s('ret2'))
    m.t(s('ret2'), '0', '.', 'L', s('ret2'))
    m.t(s('ret2'), 'M', '.', 'R', s('scan'))
    m.t(s('fin'), '0', '1', 'R', s('dR'))          # hole at d[0] -> divisible
    m.t(s('fin'), '1', '.', 'R', s('nF'))
    m.t(s('nF'), '1', '.', 'R', s('nF'))
    m.t(s('nF'), '0', '1', 'R', s('nR'))           # fill the hole
    for pre, res in ((s('d'), div), (s('n'), ndiv)):
        m.t(pre + 'R', '1', '.', 'R', pre + 'R')
        m.t(pre + 'R', 'M', '.', 'L', pre + 'L')
        m.t(pre + 'L', '1', '.', 'L', pre + 'L')
        m.t(pre + 'L', 'M', '.', 'L', pre + 'L2')
        m.t(pre + 'L2', '1', '.', 'L', pre + 'L2')
        m.t(pre + 'L2', '0', '1', 'L', pre + 'L2')
        m.t(pre + 'L2', 'M', '.', 'R', res)
    return m


def cmp_block(p='cm', eq='EQ', neq='NEQ'):
    """`M 1^m M 1^d M` (head on left wall, m,d>=1) -> state `eq` if m==d else `neq`.

    Tape restored, head one cell right of the left wall.  Pairs ones from the two blocks until one
    is exhausted.  States prefixed with `p`.
    """
    m = logic.LTM(p + '0')
    s = lambda x: p + x
    m.t(s('0'), 'M', '.', 'R', s('M'))
    m.t(s('M'), '1', '0', 'R', s('gd'))          # mark an m-one, go mark a d-one
    m.t(s('M'), '0', '.', 'R', s('M'))
    m.t(s('M'), 'M', '.', 'R', s('de'))          # m exhausted -> is d empty?
    m.t(s('gd'), '1', '.', 'R', s('gd'))
    m.t(s('gd'), '0', '.', 'R', s('gd'))
    m.t(s('gd'), 'M', '.', 'R', s('d'))
    m.t(s('d'), '0', '.', 'R', s('d'))
    m.t(s('d'), '1', '0', 'L', s('ret'))         # mark a d-one
    m.t(s('d'), 'M', '.', 'L', s('neqR'))        # d exhausted, m had one -> neq
    m.t(s('ret'), '1', '.', 'L', s('ret'))
    m.t(s('ret'), '0', '.', 'L', s('ret'))
    m.t(s('ret'), 'M', '.', 'L', s('ret2'))
    m.t(s('ret2'), '1', '.', 'L', s('ret2'))
    m.t(s('ret2'), '0', '.', 'L', s('ret2'))
    m.t(s('ret2'), 'M', '.', 'R', s('M'))
    m.t(s('de'), '1', '.', 'R', s('neqR0'))      # d nonempty -> neq
    m.t(s('de'), '0', '.', 'R', s('de'))
    m.t(s('de'), 'M', '.', 'L', s('eqR'))        # d empty too -> eq

    def restore(entry, res):
        m.t(entry, '1', '.', 'R', entry)
        m.t(entry, '0', '.', 'R', entry)
        m.t(entry, 'M', '.', 'L', entry + 'b')
        m.t(entry + 'b', '1', '.', 'L', entry + 'b')
        m.t(entry + 'b', '0', '1', 'L', entry + 'b')
        m.t(entry + 'b', 'M', '.', 'L', entry + 'c')
        m.t(entry + 'c', '1', '.', 'L', entry + 'c')
        m.t(entry + 'c', '0', '1', 'L', entry + 'c')
        m.t(entry + 'c', 'M', '.', 'R', res)
    restore(s('neqR'), neq)
    restore(s('eqR'), eq)
    m.t(s('neqR0'), '1', '.', 'R', s('neqR0'))
    m.t(s('neqR0'), '0', '.', 'R', s('neqR0'))
    m.t(s('neqR0'), 'M', '.', 'L', s('neqR') + 'b')
    return m
