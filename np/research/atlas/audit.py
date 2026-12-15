"""Reproduce the atlas-only comparison index from the generated browser artifact."""

import base64
import csv
import gzip
from io import StringIO
import json
from pathlib import Path

from np.atlas.build import OUTPUT

DEST = Path(__file__).with_name('comparisons.csv')


def comparison_index(db):
    buf = StringIO()
    table = csv.writer(buf, lineterminator='\n')
    table.writerow(('source', 'target', 'class', 'atlas_id', 'steps', 'bound_lemma',
                    'examples', 'worked_input', 'source_count', 'target_count'))
    seen = set()
    for r in sorted(db['routes'], key=lambda x: (x['source'],x['target'])):
        if not r['terminal']:
            continue
        pair = r['source'], r['target']
        if (pair in seen or set(r['scope']) != set(r['compared'])
                or 'exact-route-portfolio' not in r['scope']
                or r['identity'] or r['counting'] != 'bijective'):
            raise ValueError(f'overlap or wrong contract at {pair}')
        seen.add(pair)
        theorem = db['proofs']['terminal'][r['terminal']]['link'][0]
        case = 'fixture' if 'fixture' in r['examples'] else 'compact'
        path = r['examples'][case]['path']
        a, b = [db['nodes'][i]['count'] for i in (path[0], path[-1])]
        table.writerow((*pair, r['terminal'], r['id'], ' '.join(r['steps']), theorem,
                        len(r['examples']), case, a, b))
    return buf.getvalue()


if __name__ == '__main__':
    payload = OUTPUT.read_text(encoding='utf-8').split('type="application/octet-stream">',1)[1]
    db = json.loads(gzip.decompress(base64.b64decode(payload.split('</script>',1)[0])))
    DEST.write_bytes(comparison_index(db).encode())
    print(db['terminal']['families'])
