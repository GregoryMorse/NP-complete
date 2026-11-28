"""Export complete half-adder catalogues and three-contract cover exclusions."""
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT.parent))
from np.optimality.memory import limit_memory
from np.optimality.spec import CNFSpec
from np.optimality.witness_cover import certify_exclusion, lean_trace
from catalogue_export import export_catalogue, module_text


def main():
    limit_memory(100)
    relation = tuple(((u&1)+((u>>1)&1)) == (((u>>2)&1)+2*((u>>3)&1)) for u in range(16))
    wanted = '(u.testBit 0).toNat+(u.testBit 1).toNat == (u.testBit 2).toNat+2*(u.testBit 3).toNat'
    generated = {}
    certificates = []
    catalogues = []
    for n,q in ((4,1),(5,2)):
        spec = CNFSpec(4,n-4,3,relation,'decision' if q == 1 else 'uniform',q)
        base = f'NPFormal.HalfAdder.Catalogue{n}'
        modules,stats = export_catalogue(spec,base,wanted)
        catalogues.append(dict(n=n,required=q,**stats))
        lines = []
        for tag,slots,room in (('m5',5,15),('l15',15,15)):
            cert = certify_exclusion(spec,slots,max_literals=room)
            path = ROOT/'results/optimality/circuits/half_adder'/f'{tag}-n{n}.json'
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(json.dumps(cert,separators=(',',':'))+'\n',encoding='utf-8')
            certificates.append(dict(path=path.relative_to(ROOT).as_posix(),
                sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
            lines += [f'noncomputable def {tag}Trace : WitnessCover.Trace := {lean_trace(cert["trace"])}',
                f'theorem {tag}Checked : WitnessCover.check {base}.holds {base}.weight {base}.worlds',
                f'    {base}.boundaries {base}.project {base}.wanted {q} none {slots} {room}',
                f'    {base}.positive (List.range {stats["pool"]}) {tag}Trace = true := by decide +kernel']
        modules[f'NPFormal.HalfAdder.Bounds{n}'] = module_text([base],
            f'NPFormal.HalfAdder.Bounds{n}',lines)
        for name,source in modules.items():
            path = HERE/(name.replace('.','/')+'.lean')
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(source,encoding='utf-8')
            generated[name] = dict(path=path.relative_to(HERE).as_posix(),
                sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    report = dict(schema_version=1,certificate_path_base='np',
        scope='Four retained half-adder ports, width at most three, minimum-variable decision/exact/strict template bounds; generated data requires kernel verification.',
        catalogues=catalogues,modules=list(generated),generated_modules={v['path']:v['sha256'] for v in generated.values()},certificates=certificates)
    (HERE/'half_adder_examples.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(modules=len(generated),certificates=len(certificates),catalogues=catalogues)))


if __name__ == '__main__':
    main()
