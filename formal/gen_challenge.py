#!/usr/bin/env python3
"""Generate Challenge.lean and ZP/AllDefs.lean (and, the same way for the cryptids, ChallengeCryptids.lean
and ZP/Cryptid/AllDefs.lean): a self-contained module (Lean core only) made of the trusted
definition files in the import closure of the old Challenge, followed by `challenge_statements.lean.in`.

Palomar compiles the Challenge alone against Lean core, so it may not import project modules.
ZP/AllDefs.lean is the same definition block as a project module, so that the development and
the Challenge elaborate the definitions identically (Lean reuses equal `match` helpers within one
module, which would otherwise make the compiled terms differ).  The per-file sources ZP/Defs*.lean,
ZP/Table*.lean are the generator inputs; nothing imports them.
`python3 gen_challenge.py --check` verifies that Challenge.lean is up to date."""
import re, sys
from pathlib import Path

ROOT = Path(__file__).parent
ROOTS = ['ZP.Defs', 'ZP.Table', 'ZP.DefsPP', 'ZP.DefsBPP', 'ZP.DefsMH', 'ZP.DefsLP', 'ZP.DefsLNL', 'ZP.TablePoly', 'ZP.TableLP', 'ZP.TableLNL', 'ZP.TableMM', 'ZP.DefsPS', 'ZP.DefsF', 'ZP.DefsD', 'ZP.DefsG',
         'ZP.DefsNTT', 'ZP.TableNTT', 'ZP.DefsTwin', 'ZP.TableTwin', 'ZP.DefsMul', 'ZP.DefsMM', 'ZP.TableMul',
         'ZP.DefsConp', 'ZP.TableConp', 'ZP.DefsPoly']
# the cryptids (`cryptids/`, namespace ZC) have their own Challenge, ChallengeCryptids.lean
CROOTS = ['ZP.Cryptid.Defs', 'ZP.Cryptid.DefsMersenne', 'ZP.Cryptid.DefsLychrel', 'ZP.Cryptid.DefsCuboid', 'ZP.Cryptid.DefsErdosMoser', 'ZP.Cryptid.DefsErdosStraus', 'ZP.Cryptid.DefsHadamard', 'ZP.Cryptid.DefsBeal', 'ZP.Cryptid.DefsGraceful', 'ZP.Cryptid.DefsGilbreath', 'ZP.Cryptid.DefsSingmaster', 'ZP.Cryptid.DefsABC', 'ZP.Cryptid.DefsTwin', 'ZP.Cryptid.DefsCollatz',
          'ZP.Cryptid.TableMersenne', 'ZP.Cryptid.TableLychrel', 'ZP.Cryptid.TableCuboid', 'ZP.Cryptid.TableErdosMoser',
          'ZP.Cryptid.TableErdosStraus', 'ZP.Cryptid.TableHadamard', 'ZP.Cryptid.TableBeal', 'ZP.Cryptid.TableGraceful', 'ZP.Cryptid.TableGilbreath', 'ZP.Cryptid.TableSingmaster', 'ZP.Cryptid.TableABC',
          'ZP.Cryptid.TableMersenneTr', 'ZP.Cryptid.TableTwinTr', 'ZP.Cryptid.TableSingmasterTr', 'ZP.Cryptid.TableABCTr', 'ZP.Cryptid.TableCollatz']
WIDTH = 600

def path(m): return ROOT / (m.replace('.', '/') + '.lean')

def imports(m):
    return re.findall(r'^public import (\S+)$', path(m).read_text(), re.M)

def build(roots, ns='ZP'):
    order, seen = [], set()
    def visit(m):
        if m in seen: return
        seen.add(m)
        for i in imports(m): visit(i)
        order.append(m)
    for r in roots: visit(r)

    row = re.compile(r'^\s*\[?\(\d+, \d+\)(,|\])*$')

    def pack(lines):
        out, buf, i = [], None, 0
        for ln in lines:
            s = ln.strip()
            if row.match(ln):
                s = s.replace(' ', '')   # compact rows: the Challenge source is capped at 100 KiB
                if buf is None:
                    buf = '  ' + s if s.startswith('[') else '   ' + s
                elif len(buf) + len(s) > WIDTH:
                    out.append(buf); buf = '   ' + s
                else:
                    buf += s
                if s.endswith(']'):
                    if out and out[-1].endswith(':=') and out[-1].startswith('def '):
                        out[-1] += ' ' + buf.strip()
                    else:
                        out.append(buf)
                    buf = None
            else:
                if buf is not None: out.append(buf); buf = None
                out.append(ln.rstrip())
        return out

    body = []
    for m in order:
        t = path(m).read_text().split('\n')
        k = next(i for i, l in enumerate(t) if l.startswith('@[expose] public section'))
        assert all(l.startswith(('module', 'public import', '')) and not l.strip().startswith('import ') for l in t[:k])
        body.append('/- ## ' + m + ' -/')
        body += pack(t[k + 1:])
        body.append('')
    defs = '\n'.join(body)
    # module docs stay in the sources; the Challenge is capped at 100 KiB (definition docstrings are kept)
    defs = re.sub(r'/-!.*?-/\n?', '', defs, flags=re.S)
    defs = re.sub(r'\n{3,}', '\n\n', defs)
    # one namespace block (the sources only open and close `namespace ZP`) and no provenance headers: the Challenge is
    # capped at 1,000 lines and 100 KiB
    defs = re.sub(r'/- ## \S+ -/\n', '', defs)
    defs = re.sub(rf'end {ns}\n\s*namespace {ns}\n', '', defs)
    defs = re.sub(r'\n\n+', '\n', defs)
    defs = re.sub(r'(/- ## \S+ -/\n)\n', r'\1', defs)
    defs = re.sub(rf'(namespace {ns}\n)\n', r'\1', defs)
    defs = re.sub(r'(\]\n)\n(?=def \w+Rows\d+ )', r'\1', defs)
    return defs

TARGETS = [(ROOTS, 'ZP', 'challenge_statements.lean.in', 'Challenge.lean', 'ZP/AllDefs.lean'),
           (CROOTS, 'ZC', 'challenge_cryptids.lean.in', 'ChallengeCryptids.lean',
            'ZP/Cryptid/AllDefs.lean')]
stale = []
for roots, ns, stmf, chf, adf in TARGETS:
    defs = build(roots, ns)
    stm = (ROOT / stmf).read_text()
    out = ('module\n\n@[expose] public section\n\n' + defs.strip('\n') + '\n\n' + stm)
    alldefs = 'module\n\n@[expose] public section\n\n' + defs.strip('\n') + '\n'
    f, fa = ROOT / chf, ROOT / adf
    if '--check' in sys.argv:
        if not f.exists() or f.read_text() != out or fa.read_text() != alldefs:
            stale.append(f'{chf} / {adf}')
    else:
        f.write_text(out)
        fa.write_text(alldefs)
        print(chf, len(out.splitlines()), 'lines', len(out.encode()), 'bytes')
if stale:
    sys.exit(', '.join(stale) + ' out of date: run python3 gen_challenge.py')
if '--check' in sys.argv:
    print('Challenge files up to date')
