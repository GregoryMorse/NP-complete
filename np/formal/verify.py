"""Build with pinned Lean, audit axioms, compare emitted clauses to Python R02P."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent.parent))
from np.model import CNF
from np.reductions import cnf_to_3cnf
from np.optimality.memory import limit_memory,peak_memory


def main():
    start=time.perf_counter()
    memory=limit_memory(2000)
    pin=(ROOT/'lean-toolchain').read_text(encoding='utf-8').strip()
    installed=Path(os.environ.get('ELAN_HOME',Path.home()/'.elan'))/'toolchains'/pin.replace('/','--').replace(':','---')/'bin'
    binary='lake.exe' if os.name=='nt' else 'lake'
    launcher=shutil.which('lake')
    candidates=[installed/binary]
    if launcher:
        candidates.append(Path(launcher).parent.parent/'toolchains'/pin.replace('/','--').replace(':','---')/'bin'/binary)
    direct=next((p for p in candidates if p.is_file()),None)
    lake=str(direct) if direct is not None else launcher
    if lake is None:raise RuntimeError('Lake is not on PATH; use the pinned Lean 4.35.0 toolchain')
    env=dict(os.environ)
    env['PATH']=str(Path(lake).parent)+os.pathsep+env.get('PATH','')
    def run(*args, timeout=300):
        print('Lean check: '+' '.join(args),file=sys.stderr,flush=True)
        # Invoke Lean itself for checks. Killing a timed-out Lake launcher on
        # Windows can leave its Lean child holding the captured pipes open.
        if args[:2]==('env','lean'):
            command=[str(Path(lake).parent/('lean.exe' if os.name=='nt' else 'lean')),*args[2:]]
            check_env=dict(env,LEAN_PATH=str(ROOT/'.lake/build/lib/lean'))
        else:
            command=[lake,*args]
            check_env=env
        r=subprocess.run(command,cwd=ROOT,env=check_env,text=True,encoding='utf-8',capture_output=True,timeout=timeout)
        if r.returncode:raise RuntimeError(r.stdout+'\n'+r.stderr)
        return r.stdout+r.stderr
    version=run('env','lean','--version').strip()
    if not re.search(r'\bversion 4\.35\.0(?:,| )',version):raise AssertionError('Expected pinned Lean 4.35.0: '+version)
    files=sorted(ROOT.glob('*.lean'))+sorted((ROOT/'NPFormal').rglob('*.lean'))
    files+=sorted((ROOT/'vendor/palomar/Complexity').glob('*.lean'))
    for path in files:
        source=path.read_text(encoding='utf-8')
        if re.search(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\b|\bdecide\s+\+native',source,re.M):
            raise AssertionError('Unreviewed proof escape in '+str(path))
    # Dependencies are built serially so a clean checkout respects the job cap.
    modules={'.'.join(p.relative_to(ROOT).with_suffix('').parts):p for p in files if p.parent!=ROOT and 'vendor' not in p.parts}
    modules['NPFormal']=ROOT/'NPFormal.lean'
    modules['Complexity.SAT']=ROOT/'vendor/palomar/Complexity/SAT.lean'
    ordered=[];visited=set()
    def dependency(name):
        if name in visited:return
        visited.add(name)
        for child in re.findall(r'^import (\S+)',modules[name].read_text(encoding='utf-8'),re.M):
            if child in modules:dependency(child)
        ordered.append(name)
    dependency('NPFormal')
    dependency('NPFormal.Testing.GraphCases')
    dependency('NPFormal.Testing.TourCases')
    dependency('NPFormal.Testing.SubsetCases')
    dependency('NPFormal.Testing.ILPCases')
    dependency('NPFormal.Testing.PolarityCases')
    dependency('NPFormal.Testing.CheckedCases')
    dependency('NPFormal.Testing.WeightedRowCases')
    dependency('NPFormal.Testing.WitnessFixtures')
    dependency('NPFormal.Testing.BooleanWitnessFixtures')
    dependency('NPFormal.Testing.ZeroFixtureSupport')
    dependency('NPFormal.Testing.GraphRouteProbes')
    dependency('NPFormal.Testing.CSPRouteProbes')
    dependency('NPFormal.Testing.TableFixtureInput')
    dependency('NPFormal.Testing.GraphMapCNFProbe')
    dependency('NPFormal.Testing.SetPackingProbes')
    dependency('NPFormal.Testing.ExactCoverRouteProbes')
    build=''.join(run('build',name) for name in ordered)

    audit=run('env','lean','NPFormal/AxiomAudit.lean')
    axioms={}
    for item in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",audit):
        used=[x.strip() for x in (item.group(2) or '').split(',') if x.strip()]
        if not set(used)<={'propext','Classical.choice','Quot.sound'}:raise AssertionError(item.group(0))
        axioms[item.group(1)]=used
    expected=re.findall(r'^#print axioms (\S+)',(ROOT/'NPFormal/AxiomAudit.lean').read_text(encoding='utf-8'),re.M)
    if len(expected)!=len(set(expected)) or set(axioms)!=set(expected):
        raise AssertionError('Incomplete theorem axiom audit')
    from check_partition_payload import check as check_payload
    from check_sat_subset_sum import check as check_sat_sum
    payload_certificate=ROOT.parent/'research/partition_tags/payload_certificate.json'
    partition_payload=check_payload(run('env','lean','--run','PartitionPayloadFixtures.lean'),payload_certificate)
    sat_subset_sum=check_sat_sum(run('env','lean','--run','SatSubsetSumFixtures.lean'))
    from check_numeric_routes import check as check_routes, check_generation as check_generated_routes
    numeric_route_ids=check_generated_routes(ROOT, axioms)
    numeric_routes=check_routes(run('env','lean','--run','NumericRouteFixtures.lean'))
    from check_graph_routes import check as check_graph_routes, check_generation as check_generated_graph_routes
    graph_route_ids=check_generated_graph_routes(ROOT, axioms)
    graph_routes=check_graph_routes(run('env','lean','--run','GraphRouteFixtures.lean',timeout=900))
    from check_csp_routes import check as check_csp_routes, check_generation as check_generated_csp_routes
    from check_csp_tables import check_replays as check_csp_tables
    from generate_csp_routes import TABLE_STEPS
    csp_route_ids=check_generated_csp_routes(ROOT, axioms)
    csp_routes=check_csp_routes(run('env','lean','--run','CSPRouteFixtures.lean',timeout=300))
    csp_tables=check_csp_tables(run,ROOT)
    from check_subset_cardinality import (check as check_subset_cnf, check_routes as check_subset_routes,
                                          check_generation as check_generated_subset_routes,
                                          fixture_file as subset_fixture_file)
    from generate_subset_routes import SUBSET_STEPS
    subset_route_ids=check_generated_subset_routes(ROOT, axioms)
    subset_routes=check_subset_routes(run('env','lean','--run','SubsetRouteFixtures.lean',timeout=320))
    with TemporaryDirectory(prefix='subset-cnf-replay-', dir=ROOT.parent/'tmp') as scratch:
        subset_input=subset_fixture_file(Path(scratch)/'inputs.json')
        subset_cnf=check_subset_cnf(run('env','lean','--run','SubsetCNFFixtures.lean',str(subset_input),timeout=210))
    from check_subset_destinations import (check_bridges as check_packing, replay_routes as replay_destinations,
                                           check_generation as check_generated_destinations, fixture_file as packing_input)
    from generate_subset_destinations import INCOMING_STEPS
    from np.research.local_clause_graphs.verify_lean import replay as replay_sat_independent
    from np.research.local_clause_graphs.check_prefix_rows import cases as sat_independent_cases
    subset_destination_ids=check_generated_destinations(ROOT, axioms)
    with TemporaryDirectory(prefix='subset-destinations-replay-', dir=ROOT.parent/'tmp') as scratch:
        def lean_run(*args, timeout):
            return run('env','lean',*map(str,args),timeout=timeout)
        work=Path(scratch)
        sat_independent=replay_sat_independent(lean_run,work,ROOT/'LocalTupleGraphFixtures.lean')
        sat_independent['source_worlds']=sum(1 << s.nvars for s in sat_independent_cases())
        set_packing=check_packing(run('env','lean','--run','SetPackingBridgeFixtures.lean',
                                     str(packing_input(work/'packing.json')),timeout=260))
        subset_destinations=replay_destinations(lean_run,ROOT,work)
    from check_indexed_cover import check_fixtures as check_cover, write_fixtures as cover_input
    from check_exact_cover_cnf import replay as check_cover_cnf, write_fixtures as cover_cnf_input
    from check_compact_cover_ilp import replay as check_cover_ilp, write_fixtures as cover_ilp_input
    from check_onehot_product import replay as check_product, write_fixtures as product_input
    from check_sparse_cover import replay as check_sparse, write_fixtures as sparse_input
    from check_cover_routes import replay as check_cover_routes, check_generation as check_generated_cover_routes
    cover_route_ids=check_generated_cover_routes(ROOT, axioms)
    with TemporaryDirectory(prefix='indexed-cover-replay-', dir=ROOT.parent/'tmp') as scratch:
        work=Path(scratch)
        indexed_cover=check_cover(run('env','lean','-j','1','--run','ExactCoverFixtures.lean',
                                      str(cover_input(work/'inputs.json')),timeout=600))
        cover_checks=(('cnf','ExactCoverCNF',cover_cnf_input,check_cover_cnf),
                      ('compact_ilp','CompactCoverILP',cover_ilp_input,check_cover_ilp),
                      ('rectangular_column','OneHotProduct',product_input,check_product),
                      ('sparse','SparseCover',sparse_input,check_sparse))
        cover_frontends={key:check(run('env','lean','-j','1','--run',fixture+'Fixtures.lean',
                                       str(make_input(work/(key+'.json'))),timeout=600))
                         for key,fixture,make_input,check in cover_checks}
    cover_routes=check_cover_routes(run('env','lean','-j','1','--run','ExactCoverRouteFixtures.lean',timeout=900))
    from check_csp_graph_maps import replay_graph_maps
    graph_maps=replay_graph_maps(ROOT, run, axioms)
    graph_map_incoming=graph_maps['graph_map_incoming_cross_language']
    graph_map_ordered=graph_maps['graph_map_ordered_cross_language']
    graph_map_reverse=graph_maps['graph_map_reverse_cross_language']
    graph_map_routes=graph_maps['graph_map_routes_cross_language']
    from check_graph_map_cnf import REPLAYS as MAP_CNF_REPLAYS
    graph_map_cnf=[graph_maps[key] for _,key,_,_ in MAP_CNF_REPLAYS]
    from check_path_cycles import check as check_paths
    path_cycles,selected_paths=check_paths(run('env','lean','--run','PathCycleFixtures.lean'))
    from check_decision_prefix import check as check_decision
    decision_prefix=check_decision(run('env','lean','--run','DecisionPrefixFixtures.lean'))
    from check_partition_forward import check_promotion, check_fixtures as check_partition_forward
    numeric_promotion = check_promotion(ROOT, axioms)
    partition_forward = check_partition_forward(
        lean=str(Path(lake).parent/('lean.exe' if os.name=='nt' else 'lean')),
        env=dict(env,LEAN_PATH=str(ROOT/'.lake/build/lib/lean')),root=ROOT)
    from check_cell_widths import check_fixtures as check_cell_widths, sample_records as width_samples, check_examples as width_guards
    width_output = run('env','lean','--run','CellWidthFixtures.lean')
    cell_widths = check_cell_widths(width_output)
    width_examples = width_samples(width_output)
    if width_examples != json.loads((ROOT/'cell_width_examples.json').read_text(encoding='utf-8')):
        raise AssertionError('stale generated cell-width inverse/codec examples')
    rejected_widths = width_guards(width_examples)
    del width_output, width_examples
    from check_seeded_rows import check_fixtures as check_seeded_rows, sample_records as seed_samples, reject_corruptions as seed_guards
    seeded_output = run('env','lean','--run','SeededRowFixtures.lean',timeout=600)
    seeded_rows = check_seeded_rows(seeded_output)
    seeded_examples = seed_samples(seeded_output)
    if seeded_examples != json.loads((ROOT/'seeded_row_examples.json').read_text(encoding='utf-8')):
        raise AssertionError('stale seeded-row typed inverse examples')
    rejected_seeded_rows = seed_guards(seeded_examples)
    del seeded_output, seeded_examples
    from check_parity_slices import check_fixtures as check_parity_slices, sample_records as parity_samples, reject_corruptions as parity_guards
    parity_output = run('env','lean','--run','ParityFixtures.lean',timeout=600)
    parity_slices = check_parity_slices(parity_output)
    parity_examples = parity_samples(parity_output)
    if parity_examples != json.loads((ROOT/'parity_examples.json').read_text(encoding='utf-8')):
        raise AssertionError('stale parity-cell and restriction inverse examples')
    rejected_parity_slices = parity_guards(parity_examples)
    del parity_output, parity_examples
    from check_word_programs import check_fixtures as check_word_programs, sample_records as word_samples, reject_corruptions as word_guards
    word_output = run('env','lean','--run','WordProgramFixtures.lean',timeout=600)
    word_programs = check_word_programs(word_output)
    word_examples = word_samples(word_output)
    if word_examples != json.loads((ROOT/'word_program_examples.json').read_text(encoding='utf-8')):
        raise AssertionError('stale modular word/row inverse examples')
    rejected_word_programs = word_guards(word_examples)
    del word_output, word_examples
    from np.research.word_addition.verify import check_fixtures as check_word_minimum
    minimum_output = run('env','lean','--run','../research/word_addition/Fixtures.lean')
    two_bit_addition = check_word_minimum(minimum_output)
    if json.loads(minimum_output) != json.loads((ROOT.parent/'research/word_addition/examples.json').read_text(encoding='utf-8')):
        raise AssertionError('stale two-bit minimum native/inverse examples')
    del minimum_output
    from check_ilp_frontend import check_fixtures as check_ilp_frontend, reject_corruptions as ilp_frontend_guards
    ilp_output = run('env','lean','--run','ILPFrontendFixtures.lean',timeout=600)
    ilp_frontend = check_ilp_frontend(ilp_output)
    rejected_ilp_frontend = ilp_frontend_guards(ilp_output)
    del ilp_output
    from check_numeric_ilp import check_fixtures as check_numeric, sample_records as numeric_samples, reject_corruptions as numeric_guards
    numeric_output = run('env','lean','--run','NumericILPFixtures.lean',str(ROOT.parent/'fixtures/numeric/ilp_bridges.json'))
    numeric_ilp = check_numeric(numeric_output)
    numeric_examples = numeric_samples(numeric_output)
    if numeric_examples != json.loads((ROOT/'numeric_ilp_examples.json').read_text(encoding='utf-8')):
        raise AssertionError('stale numeric bridge typed inverse examples')
    rejected_numeric = numeric_guards(numeric_examples)
    del numeric_output,numeric_examples
    from check_projected_ilp import check_fixtures as check_projected, reject_corruptions as projected_guards
    projected_output = run('env','lean','--run','ProjectedILPFixtures.lean')
    projected_ilp = check_projected(projected_output)
    projected_examples = [json.loads(line) for line in projected_output.splitlines() if line.strip()]
    if projected_examples != json.loads((ROOT/'projected_ilp_examples.json').read_text(encoding='utf-8')):
        raise AssertionError('stale projected ILP typed inverse examples')
    rejected_projected = projected_guards(projected_examples)
    del projected_output,projected_examples
    from check_linear_equality import check_fixtures as check_unit, reject_corruptions as unit_guards
    unit_output = run('env','lean','--run','UnitRHSFixtures.lean',str(ROOT.parent/'fixtures/numeric/unit_rhs.json'))
    unit_rhs,unit_examples = check_unit(unit_output)
    if unit_examples != json.loads((ROOT/'unit_rhs_examples.json').read_text(encoding='utf-8')):
        raise AssertionError('stale signed equality typed inverse examples')
    rejected_unit_rhs = unit_guards(unit_examples)
    del unit_output,unit_examples
    from check_narrow_ilp import check_fixtures as check_narrow, reject_corruptions as narrow_guards
    narrow_output = run('env','lean','--run','NarrowILPFixtures.lean')
    narrow_ilp = check_narrow(narrow_output)
    narrow_examples = [json.loads(line) for line in narrow_output.splitlines() if line.strip()]
    if narrow_examples != json.loads((ROOT/'narrow_ilp_examples.json').read_text(encoding='utf-8')):
        raise AssertionError('stale one-bit RHS projected XOR typed inverse examples')
    rejected_narrow_ilp = narrow_guards(narrow_examples)
    from check_sum_normalization import check_fixtures as check_normalize, sample_records as normalize_samples, reject_corruptions as normalize_guards
    normalize_output = run('env','lean','--run','SumNormalizationFixtures.lean',str(ROOT.parent/'fixtures/numeric/sum_normalization.json'))
    sum_normalization = check_normalize(normalize_output)
    normalize_examples = normalize_samples(normalize_output)
    if normalize_examples != json.loads((ROOT/'sum_normalization_examples.json').read_text(encoding='utf-8')):
        raise AssertionError('stale Subset Sum normalization/partition typed inverse examples')
    rejected_normalize = normalize_guards(normalize_examples)
    del normalize_output, normalize_examples
    del narrow_output,narrow_examples
    # Run the wide circuit interpreter before retaining the other fixture data.
    from check_arithmetic_circuits import check_fixtures as check_circuits, reject_corruptions as circuit_guards
    circuit_output = run('env','lean','--run','CircuitFixtures.lean',timeout=600)
    arithmetic_circuits = check_circuits(circuit_output)
    rejected_circuits = circuit_guards(circuit_output)
    del circuit_output
    fixture_text=run('env','lean','--run','Main.lean')
    templates={w:cnf_to_3cnf(CNF(w,(tuple(range(1,w+1)),))) for w in range(9)}
    fibers=Counter();cases=0
    for line in fixture_text.splitlines():
        row=json.loads(line);w=row['width'];bits=tuple(row['input']);aux=tuple(row['aux']);r=templates[w]
        values=bits+aux
        actual=[[values[abs(x)-1]==(x>0) for x in c] for c in r.target.clauses]
        if actual!=row['clauses']:raise AssertionError(('emitter disagreement',row))
        satisfied=all(any(c) for c in actual)
        if satisfied:fibers[w,bits]+=1
        if r.source.accepts(bits) and r.encode(bits)!=bits+tuple(row['canonical']):raise AssertionError('encoder disagreement')
        if r.target.accepts(values)!=satisfied:raise AssertionError('relation disagreement')
        cases+=1
    # Every valuation of every fresh-variable vector was enumerated above.
    from itertools import product
    for w in range(9):
        for bits in product((False,True),repeat=w):
            if fibers[w,bits]!=int(any(bits)):raise AssertionError('nonunique extension')
    from np.families.boolean import TripleFormula
    from np.families.boolean_gadgets import exact_one_or,nae_or
    xor_path=ROOT.parent/'results/optimality/boolean/xor/nae/h3/anchored-exact.json'
    xor_rows=json.loads(xor_path.read_text(encoding='utf-8'))['certificate']['clauses']
    gates={
        'exact-one-or':TripleFormula(6,exact_one_or(1,2,3,4,5,6)),
        'exact-one-and':TripleFormula(6,exact_one_or(-1,-2,-3,4,5,6)),
        'exact-one-xor':TripleFormula(6,((1,4,5),(2,4,6),(-3,5,6))),
        'nae-or':TripleFormula(4,nae_or(1,2,3,4),'nae-3sat'),
        'nae-xor':TripleFormula(6,tuple(map(tuple,xor_rows)),'nae-3sat'),
    }
    def unary(n):return [True]*n+[False]
    def encoded_literal(lit):return [lit>0]+unary(abs(lit)-1)
    def encoded_clause(clause):return unary(len(clause))+sum((encoded_literal(lit) for lit in clause),[])
    def encoded_formula(clauses):return unary(len(clauses))+sum((encoded_clause(clause) for clause in clauses),[])
    contracts=run('env','lean','--run','ContractFixtures.lean')
    bridge_formulas=bridge_assignments=gate_assignments=0
    seen=set();gate_seen=Counter();gate_values={name:set() for name in gates}
    for line in contracts.splitlines():
        row=json.loads(line)
        if row['kind']=='sat':
            p=CNF(row['n'],tuple(map(tuple,row['clauses'])))
            key=(p.nvars,frozenset(p.clauses))
            if key in seen:raise AssertionError('duplicate bridge formula')
            seen.add(key)
            if row['encoded']!=encoded_formula(p.clauses):raise AssertionError('upstream codec disagreement')
            expected_bits=list(product((False,True),repeat=p.nvars))
            if [tuple(r['values']) for r in row['results']]!=expected_bits:raise AssertionError('missing finite assignment')
            for item in row['results']:
                if p.accepts(tuple(item['values']))!=item['accepted']:raise AssertionError('SAT bridge disagreement')
                bridge_assignments+=1
            bridge_formulas+=1
        elif row['kind']=='gate':
            name=row['name'];p=gates[name]
            values=tuple(row['values'])
            if values in gate_values[name]:raise AssertionError('duplicate gate valuation')
            gate_values[name].add(values)
            if p.accepts(tuple(row['values']))!=row['accepted']:raise AssertionError(('gadget disagreement',row))
            gate_seen[name]+=1;gate_assignments+=1
        else:raise AssertionError('unknown contract fixture kind')
    if (bridge_formulas,bridge_assignments,gate_assignments)!=(522,2066,272):
        raise AssertionError('incomplete contract fixture coverage')
    if gate_seen!={name:1<<p.nvars for name,p in gates.items()}:raise AssertionError('incomplete gate fixture coverage')
    if any(gate_values[name]!=set(product((False,True),repeat=p.nvars)) for name,p in gates.items()):
        raise AssertionError('missing gate valuation')
    expected_formulas=set()
    for n in range(3):
        library=[tuple((i+1)*sign for i,sign in enumerate(choice) if sign)
                 for choice in product((0,-1,1),repeat=n)]
        for mask in range(1<<len(library)):
            expected_formulas.add((n,frozenset(c for i,c in enumerate(library) if mask&(1<<i))))
    if seen!=expected_formulas:raise AssertionError('incomplete normalized CNF family')
    flat_text=run('env','lean','--run','FlatFixtures.lean')
    flat_formulas=flat_source_assignments=flat_target_assignments=0
    flat_keys=set()
    for line in flat_text.splitlines():
        row=json.loads(line)
        p=CNF(row['n'],tuple(map(tuple,row['source'])))
        key=(p.nvars,p.clauses)
        if key in flat_keys:raise AssertionError('duplicate flattened fixture')
        flat_keys.add(key)
        reduced=cnf_to_3cnf(p);target=reduced.target
        if (target.nvars,target.clauses)!=(row['target_n'],tuple(map(tuple,row['target']))):
            raise AssertionError('flattened fresh-ID compiler disagreement')
        if row['encoding']!=unary(p.nvars)+encoded_formula(p.clauses):raise AssertionError('declared input codec disagreement')
        if row['target_encoding']!=unary(target.nvars)+encoded_formula(target.clauses):raise AssertionError('declared output codec disagreement')
        extension=sum(max(len(c)-3,0) for c in p.clauses)
        if target.nvars!=p.nvars+extension or len(target.clauses)!=len(p.clauses)+3*extension:
            raise AssertionError('exact compiler parameter disagreement')
        if sum(map(len,target.clauses))!=sum(map(len,p.clauses))+6*extension:raise AssertionError('literal occurrence disagreement')
        if [tuple(r['values']) for r in row['input_results']]!=list(product((False,True),repeat=p.nvars)):
            raise AssertionError('missing flattened source valuation')
        if [tuple(r['values']) for r in row['output_results']]!=list(product((False,True),repeat=target.nvars)):
            raise AssertionError('missing flattened target valuation')
        counts=Counter()
        for item in row['output_results']:
            values=tuple(item['values']);accepted=target.accepts(values)
            if accepted!=item['accepted']:raise AssertionError('flattened target semantics disagreement')
            if accepted:
                counts[values[:p.nvars]]+=1
                if reduced.decode(values)!=values[:p.nvars]:raise AssertionError('flattened decoder disagreement')
            flat_target_assignments+=1
        for item in row['input_results']:
            values=tuple(item['values']);accepted=p.accepts(values)
            if accepted!=item['accepted'] or counts[values]!=int(accepted):raise AssertionError('flattened witness fiber disagreement')
            if accepted and list(reduced.encode(values))!=item['encoded_witness']:raise AssertionError('flattened encoder disagreement')
            flat_source_assignments+=1
        flat_formulas+=1
    if flat_formulas!=1373:raise AssertionError('missing flattened boundary formulas')
    representation_text=run('env','lean','--run','RepresentationFixtures.lean')
    representation_scenarios=code_valuations=catalogue_valuations=0
    code_seen=set();scenario_seen=set();catalogue_seen=set();profile_seen=set()
    representation=json.loads((ROOT/'representation_examples.json').read_text(encoding='utf-8'))
    catalogue_by_name={r['name']:r for r in representation['catalogues']}
    profile_by_name={r['name']:r for r in representation['examples']}
    from np.optimality.relations import load_spec
    from np.optimality.spec import assignments,decoded_boundary,semantic_catalog
    for line in representation_text.splitlines():
        row=json.loads(line)
        if row['kind']=='code':
            n=row['width'];u=row['value'];key=(n,u)
            if key in code_seen:raise AssertionError('duplicate code valuation')
            code_seen.add(key)
            bits=[bool(u&(1<<i)) for i in range(n)]
            if not 0<=u<1<<n or row['bits']!=bits or row['encoded']!=u:raise AssertionError('bit-code bijection disagreement')
            code_valuations+=1
        elif row['kind']=='representation':
            worlds=row['worlds'];pool=row['pool'];wanted=row['wanted'];required=row['required'];maximum=row['maximum']
            key=(tuple(worlds),tuple(pool),row['projection'],wanted,required,maximum)
            if key in scenario_seen:raise AssertionError('duplicate representation scenario')
            scenario_seen.add(key)
            representable=False
            for selected in product((False,True),repeat=len(pool)):
                chosen=[c for c,take in zip(pool,selected) if take]
                models=[u for u in worlds if all(c&(1<<u) for c in chosen)]
                counts=[sum((0 if row['projection']==0 else u)==x for u in models) for x in range(2)]
                good=all((required<=counts[x] and (maximum is None or counts[x]<=maximum)) if wanted&(1<<x) else not counts[x] for x in range(2))
                if good:representable=True;break
            if row['infeasible']!= (not representable):raise AssertionError(('representation checker disagrees with exhaustive formula subsets',row))
            representation_scenarios+=1
        elif row['kind']=='catalogue':
            name=row['name']
            if name in catalogue_seen:raise AssertionError('duplicate catalogue')
            catalogue_seen.add(name);c=catalogue_by_name[name]
            expected=[[not bool(mask&(1<<u)) for u in c['worlds']] for mask in c['masks']]
            if row['worlds']!=c['worlds'] or row['values']!=expected:raise AssertionError('catalogue evaluator disagreement')
            catalogue_valuations+=len(c['worlds'])*len(c['masks'])
        elif row['kind']=='profile':
            name=row['name']
            if name in profile_seen:raise AssertionError('duplicate profile')
            profile_seen.add(name);saved=profile_by_name[name];spec=load_spec(saved['specification']);c=catalogue_by_name[saved['catalogue']]
            worlds=list(assignments(spec));catalogue=semantic_catalog(spec)
            if row['worlds']!=worlds or row['project']!=[decoded_boundary(spec,u) for u in worlds]:raise AssertionError('profile decoder/domain disagreement')
            if row['wanted']!=list(spec.relation)+[False]*8:raise AssertionError('profile relation disagreement')
            if c['worlds']!=worlds or c['clauses']!=[list(r) for r,_ in catalogue] or c['masks']!=[m for _,m in catalogue]:raise AssertionError('catalogue/profile mismatch')
        else:raise AssertionError('unknown representation fixture kind')
    expected_codes={(n,u) for n in range(9) for u in range(1<<n)}
    expected_codes|={(n,u) for n in (16,64,128) for u in (0,1,(1<<n)-1,1<<(n-1),(1<<(n-1))-1)}
    if code_seen!=expected_codes or representation_scenarios!=2048 or catalogue_valuations!=6656:
        raise AssertionError('incomplete representation/code coverage')
    if catalogue_seen!=set(catalogue_by_name) or profile_seen!=set(profile_by_name):raise AssertionError('missing catalogue/profile binding')
    for path,digest in representation['generated_modules'].items():
        if hashlib.sha256((ROOT/path).read_bytes()).hexdigest()!=digest:raise AssertionError('stale generated representation proof')
    if hashlib.sha256((ROOT/'NPFormal/RepresentationExamples.lean').read_bytes()).hexdigest()!=representation['aggregate_sha256']:
        raise AssertionError('stale representation aggregation')
    from math import prod
    composition_text=run('env','lean','--run','CompositionFixtures.lean')
    mixed_seen=set();enumeration_seen=set();glue_seen=set();width_seen=set();or4_seen=set();pure_seen=set();route_cases=set();route_seen=set()
    enumeration_values=valid_glue_models=width_values=or4_values=0
    glue_counts=Counter()
    def rank_digits(values,factors):
        result=0;weight=1
        for v,q in zip(values,factors):
            if not 0<=v<q:raise AssertionError('invalid mixed-radix digit')
            result+=v*weight;weight*=q
        return result
    for line in composition_text.splitlines():
        row=json.loads(line);kind=row['kind']
        if kind=='mixed-code':
            qs=tuple(row['factors']);tag=row['tag'];key=(qs,tag)
            if key in mixed_seen:raise AssertionError('duplicate mixed-radix valuation')
            mixed_seen.add(key);remaining=tag;expected=[]
            for q in qs:expected.append(remaining%q);remaining//=q
            if remaining or row['values']!=expected or row['retag']!=tag:raise AssertionError('mixed-radix witness map disagreement')
        elif kind=='enumeration':
            qs=tuple(row['factors'])
            if qs in enumeration_seen:raise AssertionError('duplicate product-enumeration profile')
            enumeration_seen.add(qs);actual=[tuple(v) for v in row['values']]
            expected=set(product(*(range(q) for q in qs)))
            if set(actual)!=expected or len(actual)!=len(expected):raise AssertionError('incomplete/duplicate dependent product enumeration')
            enumeration_values+=len(actual)
        elif kind=='glue':
            qs=tuple(row['factors']);mode=row['mode'];x=row['boundary'];wires=tuple(row['wires']);tags=tuple(row['tags'])
            key=(qs,mode,x,wires,tags)
            if key in glue_seen:raise AssertionError('duplicate private-block target valuation')
            glue_seen.add(key)
            accepted=(mode==2 or mode==1 and x) and all(v==x for v in wires)
            if row['accepted']!=accepted:raise AssertionError('private-block relation disagreement')
            if accepted:
                tag=rank_digits(tags,qs)
                if row['tag']!=tag or row['decoded_boundary']!=x or row['decoded_wires']!=list(wires) or row['decoded_tags']!=list(tags):
                    raise AssertionError('private-block inverse disagreement')
                if row['phase_tags']!=[tag*2,tag*2+1]:raise AssertionError('shared reference factor must be charged once')
                glue_counts[qs,mode,x]+=1;valid_glue_models+=1
        elif kind=='width':
            rows=tuple(map(tuple,row['clauses']))
            if rows in width_seen:raise AssertionError('duplicate narrow formula')
            width_seen.add(rows)
            values=[all(any(bool(u&(1<<(abs(lit)-1)))==(lit>0) for lit in c) for c in rows) for u in range(8)]
            if row['models']!=values or values==[False]+[True]*7:raise AssertionError('narrow OR projection/semantics disagreement')
            width_values+=len(values)
        elif kind=='or4':
            u=row['boundary']
            if u in or4_seen:raise AssertionError('duplicate OR4 boundary')
            or4_seen.add(u)
            kernels={'exact':(((1,2,-5),(-1,5),(-2,5),(5,3,4)),1),
                     'strict':(((1,2,-5),(-1,5),(-2,5),(5,3,4)),2),
                     'decision':(((1,2,-5),(5,3,4)),1)}
            for name,(clauses,h) in kernels.items():
                expected=[all(any(bool((u|(y<<4))&(1<<(abs(lit)-1)))==(lit>0) for lit in c) for c in clauses) for y in range(1<<h)]
                if row[name]!=expected:raise AssertionError('OR4 named construction disagreement')
                or4_values+=len(expected)
            if sum(row['exact'])!=bool(u) or sum(row['strict'])!=2*bool(u):raise AssertionError('OR4 exact/division fiber disagreement')
            if bool(sum(row['decision']))!=bool(u):raise AssertionError('OR4 decision disagreement')
        elif kind=='pure-glue':
            n=row['blocks'];mode=row['mode'];x=row['source'];key=(n,mode,x)
            if key in pure_seen:raise AssertionError('duplicate pure gluing source')
            pure_seen.add(key)
            if not (mode==2 or mode==1 and x) or row['wires']!=[x]*n or row['tags']!=[0]*n or row['decoded']!=x:
                raise AssertionError('pure private-block witness map disagreement')
        elif kind=='route-case':
            n=row['source_instance']
            if n in route_cases:raise AssertionError('duplicate route instance')
            route_cases.add(n)
            if row['middle_instance']!=2*n or row['target_instance']!=2*n*(2*n+1) or row['factor']!=2*(2*n+1):
                raise AssertionError('route factor evaluated at wrong intermediate instance')
        elif kind=='route-witness':
            n=row['source_instance'];target=row['target'];key=(n,target)
            if key in route_seen:raise AssertionError('duplicate route witness')
            route_seen.add(key);factor=2*(2*n+1)
            if row['source']!=target//factor or row['tag']!=target%factor or row['back']!=target:
                raise AssertionError('uniform route inverse disagreement')
        else:raise AssertionError('unknown composition fixture kind')
    expected_mixed={(qs,t) for n in range(5) for qs in product(range(1,4),repeat=n) for t in range(prod(qs))}
    expected_enumerations={qs for n in range(4) for qs in product(range(4),repeat=n)}
    expected_glue={(qs,mode,x,wires,tags) for n in range(4) for qs in product(range(1,4),repeat=n)
        for mode in range(3) for x in (False,True) for wires in product((False,True),repeat=n)
        for tags in product(*(range(q) for q in qs))}
    literal_alphabet=(-1,1,-2,2,-3,3)
    clauses=[row for width in range(3) for row in product(literal_alphabet,repeat=width)]
    expected_width={rows for length in range(3) for rows in product(clauses,repeat=length)}
    expected_pure={(n,mode,x) for n in range(5) for mode in range(3) for x in (False,True) if mode==2 or mode==1 and x}
    expected_routes={(n,u) for n in range(5) for u in range(2*n*(2*n+1))}
    if mixed_seen!=expected_mixed or enumeration_seen!=expected_enumerations or glue_seen!=expected_glue or width_seen!=expected_width or pure_seen!=expected_pure or route_seen!=expected_routes or route_cases!=set(range(5)) or or4_seen!=set(range(16)):
        raise AssertionError('incomplete composition/width fixture coverage')
    for n in range(4):
        for qs in product(range(1,4),repeat=n):
            for mode in range(3):
                for x in (False,True):
                    expected=prod(qs) if mode==2 or mode==1 and x else 0
                    if glue_counts[qs,mode,x]!=expected:raise AssertionError('private fiber product disagreement')
    if (len(mixed_seen),enumeration_values,len(glue_seen),valid_glue_models,width_values,or4_values,len(pure_seen),len(route_seen))!=(1555,259,11310,777,15144,128,15,140):
        raise AssertionError('incorrect composition valuation totals')
    # Independently compare the actual finite vector codec and strict count tag.
    from np.research.or4_reencoding import SOURCE as or4_source, TARGET as or4_target, bits as or4_bits, encode as or4_encode, decode as or4_decode
    recoding_seen=set(); pair_seen=set()
    for line in run('env','lean','--run','RecodingFixtures.lean').splitlines():
        row=json.loads(line);kind=row['kind']
        if kind=='pair':
            key=(row['a'],row['b'],row['overlap'],row['compatible'])
            if key in pair_seen:raise AssertionError('duplicate pair signature')
            pair_seen.add(key)
            a,b,r,compatible=key;u=a+b-r
            expected=2**u-2**(u-a)-2**(u-b)+int(compatible)
            if row['count']!=expected or expected>0 and expected%15==0:
                raise AssertionError('incorrect pair arithmetic certificate')
            continue
        if kind not in ('source','target','strict'):raise AssertionError('unknown recoding fixture')
        key=(kind,row['code'],row.get('phase'))
        if key in recoding_seen:raise AssertionError('duplicate recoding valuation')
        recoding_seen.add(key)
        source_side=kind=='source'
        values=or4_bits(row['code'],4 if source_side else 5)
        expected=(or4_source if source_side else or4_target).accepts(values)
        if row['accepted']!=expected:raise AssertionError('recoding predicate disagreement')
        if expected:
            image=or4_encode(values) if source_side else or4_decode(values)
            code=sum(int(v)<<i for i,v in enumerate(image))
            if row['image']!=code or row['back']!=row['code']:
                raise AssertionError('recoding inverse disagreement')
            if kind=='strict' and (row['tag']!=int(row['phase']) or row['back_phase']!=row['phase']):
                raise AssertionError('incorrect strict count tag')
        elif any(key in row for key in ('image','back','tag')):
            raise AssertionError('invalid witness was encoded')
    expected_recoding={('source',i,None) for i in range(16)} | {('target',i,None) for i in range(32)} | {('strict',i,b) for i in range(32) for b in (False,True)}
    expected_pairs={(a,b,r,c) for a in range(4) for b in range(4) for r in range(min(a,b)+1) for c in (False,True) if r or c}
    if recoding_seen!=expected_recoding or pair_seen!=expected_pairs:
        raise AssertionError('incomplete recoding fixture coverage')
    from np.research import or5_reencoding
    from np.optimality.cnf_spectra import ThreeCubeProfile,profiles
    cube_seen=set();cube_counts=Counter();density_seen=set();or5_seen=set();signature_seen=set()
    for line in run('env','lean','--run','OptimalityFixtures.lean').splitlines():
        row=json.loads(line);kind=row['kind']
        if kind=='cube':
            n=row['n'];code=row['code'];values=tuple(row['input']);key=(n,code,values)
            if key in cube_seen:raise AssertionError('duplicate cube valuation')
            cube_seen.add(key)
            pins=tuple((code//3**i)%3 for i in range(n));free=pins.count(0)
            expected=all(pin==0 or value==(pin==2) for pin,value in zip(pins,values))
            if len(values)!=n or row['accepted']!=expected or row['free']!=free or row['models']!=2**free:
                raise AssertionError('partial-assignment count disagreement')
            if expected:cube_counts[n,code]+=1
        elif kind=='density':
            p=CNF(row['n'],tuple(map(tuple,row['clauses'])));key=(p.nvars,p.clauses)
            if key in density_seen:raise AssertionError('duplicate density formula')
            density_seen.add(key)
            count=sum(p.accepts(v) for v in product((False,True),repeat=p.nvars))
            if row['models']!=count or row['width']!=p.parameters['k']:
                raise AssertionError('CNF density count disagreement')
            if count!=2**p.nvars and count+2**max(0,p.nvars-row['width'])>2**p.nvars:
                raise AssertionError('CNF density gap failed')
        elif kind=='signature':
            profile=ThreeCubeProfile(*row['sizes'],*row['flags'])
            if profile in signature_seen:raise AssertionError('duplicate support signature')
            signature_seen.add(profile)
            if row['count']!=profile.count() or row['count']>0 and row['count']%31==0:
                raise AssertionError('Lean arithmetic spectrum disagreement')
        elif kind in ('source','target','strict'):
            key=(kind,row['code'],row.get('phase'))
            if key in or5_seen:raise AssertionError('duplicate OR5 valuation')
            or5_seen.add(key)
            source_side=kind=='source';width=5 if source_side else 6
            values=or4_bits(row['code'],width)
            valid=(or5_reencoding.SOURCE if source_side else or5_reencoding.TARGET).accepts(values)
            if row['accepted']!=valid:raise AssertionError('OR5 predicate disagreement')
            if valid:
                image=(or5_reencoding.encode if source_side else or5_reencoding.decode)(values)
                code=sum(int(v)<<i for i,v in enumerate(image))
                if row['image']!=code or row['back']!=row['code']:raise AssertionError('OR5 codec disagreement')
                if kind=='strict' and (row['tag']!=int(row['phase']) or row['back_phase']!=row['phase']):
                    raise AssertionError('OR5 strict tag disagreement')
            elif any(k in row for k in ('image','back','tag')):raise AssertionError('invalid OR5 model encoded')
        else:raise AssertionError('unknown optimality fixture kind')
    expected_cubes={(n,c,v) for n in range(5) for c in range(3**n) for v in product((False,True),repeat=n)}
    expected_or5={('source',u,None) for u in range(32)} | {('target',u,None) for u in range(64)} | {('strict',u,b) for u in range(64) for b in (False,True)}
    if cube_seen!=expected_cubes or or5_seen!=expected_or5 or signature_seen!=set(profiles()):
        raise AssertionError('incomplete optimality fixture coverage')
    for n in range(5):
        for code in range(3**n):
            if cube_counts[n,code]!=2**sum((code//3**i)%3==0 for i in range(n)):
                raise AssertionError('cube fibers incomplete')
    expected_density=set()
    for n in range(4):
        library=[tuple((i+1)*(1 if s==1 else -1) for i,s in enumerate(choice) if s)
                 for choice in product((0,1,2),repeat=n)]
        expected_density.add((n,()))
        expected_density.update((n,(c,)) for c in library)
        # Row order is not canonical across the two generators; compare multisets.
        from itertools import combinations_with_replacement
        expected_density.update((n,tuple(sorted(cs))) for cs in combinations_with_replacement(library,2))
    actual_density={(n,tuple(sorted(cs))) for n,cs in density_seen}
    if actual_density!=expected_density or len(density_seen)!=474:
        raise AssertionError('incomplete density formula coverage')
    from np.research.or_family import disjoint_or_codec,code as family_code
    or6=disjoint_or_codec(6,(3,2,2))
    support_seen=set()
    source_family=set();even_family=set();cost_family=set();or6_family=set();projection_profiles=set();projection_values=set()
    for line in run('env','lean','--run','ORFamilyFixtures.lean').splitlines():
        row=json.loads(line);kind=row['kind']
        if kind=='or-source':
            n,u=row['n'],row['code'];key=(n,u)
            if key in source_family:raise AssertionError('duplicate OR-family source')
            source_family.add(key)
            if row['accepted']!=(u!=0):raise AssertionError('general OR semantics mismatch')
            if u and (row['index']!=u-1 or row['back']!=u):raise AssertionError('general OR rank mismatch')
        elif kind=='support-split':
            n,mask,u=row['n'],row['mask'],row['code'];key=(n,mask,u)
            if key in support_seen:raise AssertionError('duplicate support split')
            support_seen.add(key)
            selected=[i for i in range(n) if mask>>i&1];free=[i for i in range(n) if not mask>>i&1]
            compress=lambda indices:sum(((u>>i)&1)<<j for j,i in enumerate(indices))
            if (row['used'],row['free'],row['used_code'],row['free_code'],row['back']) != (len(selected),len(free),compress(selected),compress(free),u):
                raise AssertionError('support partition/rank inverse mismatch')
        elif kind=='even-step':
            a,u=row['a'],row['code'];key=(a,u)
            if key in even_family:raise AssertionError('duplicate even step')
            even_family.add(key)
            if row['accepted']!=(u!=0):raise AssertionError('even-step source mismatch')
            if u:
                left,right=divmod(u-1,2**a+1)
                if row['left']!=left+1 or row['right']!=right or row['back']!=u:
                    raise AssertionError('even-factor mixed radix mismatch')
        elif kind=='doubling-cost':
            t=row['t']
            if t in cost_family:raise AssertionError('duplicate cost case')
            cost_family.add(t)
            recurrence=sum(2**j+1 for j in range(t))
            if row['arity']!=2**t or row['variables']!=recurrence or recurrence!=2**t+t-1:
                raise AssertionError('inductive variable recurrence mismatch')
        elif kind.startswith('or6-'):
            suffix=kind[4:];u=row['code'];key=(suffix,u,row.get('phase'))
            if key in or6_family:raise AssertionError('duplicate OR6 valuation')
            or6_family.add(key)
            source_side=suffix=='source';values=or4_bits(u,6 if source_side else 7)
            accepted=(or6.source if source_side else or6.target).accepts(values)
            if row['accepted']!=accepted:raise AssertionError('OR6 semantics mismatch')
            if accepted:
                image=(or6.encode if source_side else or6.decode)(values)
                if row['image']!=family_code(image,len(image)) or row['back']!=u:
                    raise AssertionError('OR6 rank mismatch')
                if suffix=='strict' and (row['tag']!=int(row['phase']) or row['back_phase']!=row['phase']):
                    raise AssertionError('OR6 phase mismatch')
        elif kind.startswith('projection-'):
            h,truth,mode=row['h'],row['truth'],row['mode'];key=(h,truth,mode)
            fibers={x:[y for y in range(h) if truth & (1<<(int(x)*h+y))] for x in (False,True)}
            keep=lambda x:mode==2 or mode==1 and x
            if kind=='projection-profile':
                if key in projection_profiles:raise AssertionError('duplicate projection profile')
                projection_profiles.add(key)
                expected=sum(len(fibers[x]) for x in fibers if keep(x))
                if row['weight_false']!=len(fibers[False]) or row['weight_true']!=len(fibers[True]) or any(row[k]!=expected for k in ('models','tag_count','weight_sum')):
                    raise AssertionError('weighted projection count mismatch')
            else:
                x,y=row['public'],row['private'];key=key+(x,y)
                if key in projection_values:raise AssertionError('duplicate projection point')
                projection_values.add(key)
                accepted=bool(keep(x) and y in fibers[x])
                if row['accepted']!=accepted:raise AssertionError('projection predicate mismatch')
                if accepted and (row['image']!=x or row['tag']!=fibers[x].index(y) or row['back_public']!=x or row['back_private']!=y):
                    raise AssertionError('dependent projection inverse mismatch')
        else:raise AssertionError('unknown OR family fixture')
    expected_sources={(n,u) for n in range(9) for u in range(2**n)} | {(n,u) for n in (16,64,128) for u in (0,1,2**(n-1),2**n-1)}
    expected_even={(a,u) for a in range(5) for u in range(2**(2*a))}
    expected_or6={('source',u,None) for u in range(64)} | {('target',u,None) for u in range(128)} | {('strict',u,p) for u in range(128) for p in (False,True)}
    expected_profiles={(h,truth,mode) for h in range(5) for truth in range(2**(2*h)) for mode in range(3)}
    expected_projection={(h,truth,mode,x,y) for h,truth,mode in expected_profiles for x in (False,True) for y in range(h)}
    if (source_family!=expected_sources or even_family!=expected_even or cost_family!=set(range(11)) or
        or6_family!=expected_or6 or projection_profiles!=expected_profiles or projection_values!=expected_projection):
        raise AssertionError('incomplete general-family/projection coverage')
    if support_seen!={(n,mask,u) for n in range(6) for mask in range(2**n) for u in range(2**n)}:
        raise AssertionError('incomplete support partition coverage')
    recurrence_costs=set();successor_profiles=set();successor_values=set();successor_cnf=set()
    from np.research.or_family import binary_recurrence_parameters,successor_codec,prefix_codec,disjoint_or_codec
    for line in run('env','lean','--run','RecurrenceFixtures.lean').splitlines():
        row=json.loads(line);kind=row['kind']
        if kind=='cost':
            depth,low=row['depth'],row['low'];key=(depth,low);k=2**depth+low
            if key in recurrence_costs:raise AssertionError('duplicate recurrence cost')
            recurrence_costs.add(key);p=binary_recurrence_parameters(k)
            if row['arity']!=k or any(row[f]!=p[f] for f in ('n','m','pins')):
                raise AssertionError('all-arity size recurrence mismatch')
        elif kind in ('profile','valuation'):
            h,truth,mask,corner=row['h'],row['truth'],row['mask'],row['corner'];profile=(h,truth,mask,corner)
            if not (truth&mask)==1<<corner:raise AssertionError('invalid isolated corner')
            if kind=='profile':
                if profile in successor_profiles:raise AssertionError('duplicate successor profile')
                successor_profiles.add(profile)
                if row['models']!=2*truth.bit_count()+1:raise AssertionError('successor count mismatch')
            else:
                a,b,c=row['a'],row['free'],row['selector'];key=profile+(a,b,c)
                if key in successor_values:raise AssertionError('duplicate successor valuation')
                successor_values.add(key)
                accepted=bool(truth>>a&1 and (not c or (mask>>a&1 and not b)))
                if row['accepted']!=accepted:raise AssertionError('successor relation mismatch')
                if accepted and (row['branch'],row['image_a'],row['image_free'],row['back_a'],row['back_free'],row['back_selector']) != ('singleton' if c else 'pair',corner if c else a,False if c else b,a,b,c):
                    raise AssertionError('successor witness inverse mismatch')
        elif kind=='cnf':
            n,u=row['n'],row['code'];key=(n,u)
            if key in successor_cnf:raise AssertionError('duplicate emitted successor CNF')
            successor_cnf.add(key)
            codec=successor_codec(prefix_codec(n) if n else disjoint_or_codec(1,()))
            if tuple(map(tuple,row['rows']))!=codec.target.clauses or row['accepted']!=codec.target.accepts(or4_bits(u,n+2)):
                raise AssertionError('emitted successor row/semantics mismatch')
        else:raise AssertionError('unknown recurrence fixture')
    expected_profiles={(h,t,p,c) for h in range(5) for t in range(2**h) for p in range(2**h) for c in range(h) if t&p==1<<c}
    if (recurrence_costs!={(d,u) for d in range(9) for u in range(2**d)} or successor_profiles!=expected_profiles or
        successor_values!={profile+(a,b,c) for profile in expected_profiles for a in range(profile[0]) for b in (False,True) for c in (False,True)} or
        successor_cnf!={(n,u) for n in range(4) for u in range(2**(n+2))}):
        raise AssertionError('incomplete recurrence/successor coverage')
    from check_cnf_cubes import check_fixtures
    cnf_cubes = check_fixtures(run('env','lean','--run','CNFCubeFixtures.lean'))
    from check_signatures import check_fixtures as check_signatures
    signatures = check_signatures(run('env','lean','--run','SignatureFixtures.lean'))
    from check_components import check_fixtures as check_components
    components = check_components(run('env','lean','--run','ComponentFixtures.lean'))
    from check_cores import check_fixtures as check_cores
    cores = check_cores(run('env','lean','--run','CoreFixtures.lean'))
    from check_occurrences import check_fixtures as check_occurrences
    occurrences = check_occurrences(run('env','lean','--run','OccurrenceFixtures.lean'))
    from check_layouts import check_fixtures as check_layouts, check_guard_rejections
    layout_output = run('env','lean','--run','LayoutFixtures.lean')
    layouts = check_layouts(layout_output)
    layout_guards = check_guard_rejections(layout_output)
    from check_hamiltonian import check_fixtures as check_hamiltonian, check_guard_rejections as hamiltonian_guards
    hamiltonian_output = run('env','lean','--run','HamiltonianFixtures.lean')
    hamiltonian = check_hamiltonian(hamiltonian_output)
    rejected_hamiltonian = hamiltonian_guards(hamiltonian_output)
    from check_symmetry import check_fixtures as check_symmetry, check_guard_rejections as symmetry_guards
    symmetry_output = run('env','lean','--run','SymmetryFixtures.lean')
    symmetry = check_symmetry(symmetry_output)
    rejected_symmetry = symmetry_guards(symmetry_output)
    from check_hamiltonian_variants import (check_fixtures as check_variants,
                                           check_guard_rejections as variant_guards,
                                           replay_fixtures as replay_variants)
    variant_output = replay_variants(run)
    variants = check_variants(variant_output)
    rejected_variants = variant_guards(variant_output)
    from check_split import check_fixtures as check_split, check_guard_rejections as split_guards
    split_output = run('env','lean','--run','SplitFixtures.lean')
    split = check_split(split_output)
    rejected_split = split_guards(split_output)
    from check_template_edges import check_fixtures as check_template_edges, check_guard_rejections as template_edge_guards
    template_edge_output = run('env','lean','--run','TemplateEdgeFixtures.lean')
    template_edges = check_template_edges(template_edge_output)
    rejected_template_edges = template_edge_guards(template_edge_output)
    from check_tsp_costs import check_fixtures as check_tsp_costs, check_guard_rejections as tsp_cost_guards
    tsp_cost_output = run('env','lean','--run','TSPFixtures.lean')
    tsp_costs = check_tsp_costs(tsp_cost_output)
    rejected_tsp_costs = tsp_cost_guards(tsp_cost_output)
    from check_subsets import check_fixtures as check_subsets, check_guard_rejections as subset_guards
    subset_output = run('env','lean','--run','SubsetFixtures.lean')
    subsets = check_subsets(subset_output)
    rejected_subsets = subset_guards(subset_output)
    from check_subset_ilp import check_fixtures as check_subset_ilp, check_guard_rejections as subset_ilp_guards
    subset_ilp_output = run('env','lean','--run','ILPFixtures.lean')
    subset_ilp = check_subset_ilp(subset_ilp_output)
    rejected_subset_ilp = subset_ilp_guards(subset_ilp_output)
    from check_polarity import check_fixtures as check_polarity, check_guard_rejections as polarity_guards
    polarity_output = run('env','lean','--run','PolarityFixtures.lean',timeout=600)
    polarities = check_polarity(polarity_output)
    rejected_polarities = polarity_guards(polarity_output)
    from check_checked import check_fixtures as check_checked, check_guard_rejections as checked_guards
    checked_output = run('env','lean','--run','CheckedFixtures.lean')
    checked_masks = check_checked(checked_output)
    rejected_checked = checked_guards(checked_output)
    from check_weighted_rows import check_fixtures as check_weighted_rows, reject_corruptions as weighted_guards
    weighted_output = run('env','lean','--run','WeightedRowFixtures.lean')
    weighted_rows = check_weighted_rows(weighted_output)
    rejected_weighted = weighted_guards(weighted_output)
    from check_adders import check_fixtures as check_adders, reject_corruptions as adder_guards
    adder_output = run('env','lean','--run','AdderFixtures.lean')
    adders = check_adders(adder_output)
    rejected_adders = adder_guards(adder_output)
    from check_blocks import check_fixtures as check_blocks, reject_corruptions as block_guards
    block_output = run('env','lean','--run','BlockFixtures.lean')
    blocks = check_blocks(block_output)
    rejected_blocks = block_guards(block_output)
    adder_manifest=json.loads((ROOT/'full_adder_examples.json').read_text(encoding='utf-8'))
    for path,digest in adder_manifest['generated_modules'].items():
        if hashlib.sha256((ROOT/path).read_bytes()).hexdigest()!=digest:
            raise AssertionError('stale generated full-adder theorem: '+path)
    from np.optimality.exact import verify_certificate
    for record in adder_manifest['certificates']:
        certificate_path=ROOT.parent/record['path']
        if hashlib.sha256(certificate_path.read_bytes()).hexdigest()!=record['sha256']:
            raise AssertionError('stale full-adder certificate: '+record['path'])
        verify_certificate(json.loads(certificate_path.read_text(encoding='utf-8')))
    half_manifest=json.loads((ROOT/'half_adder_examples.json').read_text(encoding='utf-8'))
    for path,digest in half_manifest['generated_modules'].items():
        if hashlib.sha256((ROOT/path).read_bytes()).hexdigest()!=digest:
            raise AssertionError('stale generated half-adder theorem: '+path)
    for record in half_manifest['certificates']:
        certificate_path=ROOT.parent/record['path']
        if hashlib.sha256(certificate_path.read_bytes()).hexdigest()!=record['sha256']:
            raise AssertionError('stale half-adder certificate: '+record['path'])
        verify_certificate(json.loads(certificate_path.read_text(encoding='utf-8')))
    cover=json.loads((ROOT/'cover_examples.json').read_text(encoding='utf-8'))
    for path,digest in cover['generated_modules'].items():
        if hashlib.sha256((ROOT/path).read_bytes()).hexdigest()!=digest:raise AssertionError('stale generated cover theorem')
    if hashlib.sha256((ROOT/'NPFormal/CoverExamples.lean').read_bytes()).hexdigest()!=cover['generated_sha256']:
        raise AssertionError('stale cover aggregation')
    inputs=files+[ROOT/'lakefile.toml',ROOT/'lean-toolchain',ROOT/'verify.py',ROOT/'licenses/Apache-2.0.txt',
                  ROOT/'licenses/NPCompleteness-Lean4-Apache-2.0.txt',ROOT/'NOTICE',ROOT/'README.md',
                  ROOT/'UPSTREAM_REVIEW.json',ROOT/'references/PalomarNPCompleteness.json',
                  ROOT/'references/PalomarSATBounds.lean',ROOT/'export_cover_examples.py',
                  ROOT/'export_global_examples.py',ROOT/'cover_examples.json',ROOT/'OBLIGATIONS.md',
                  ROOT/'export_representation_examples.py',ROOT/'representation_examples.json',ROOT/'check_cnf_cubes.py',ROOT/'check_signatures.py',ROOT/'check_components.py',ROOT/'check_cores.py',ROOT/'check_occurrences.py',ROOT/'check_layouts.py',ROOT/'check_hamiltonian.py',ROOT/'check_symmetry.py',ROOT/'check_hamiltonian_variants.py',ROOT/'fixture_guards.py']
    inputs += [ROOT.parent/'graphs.py',ROOT.parent/'hamiltonian.py',ROOT.parent/'solvers.py',ROOT.parent/'research/or_family.py',ROOT.parent/'research/isolation.py',ROOT.parent/'testing/forest_cnf.py',ROOT.parent/'preprocessing/or_unfold.py',ROOT.parent/'research/or5_reencoding.py',ROOT.parent/'optimality/cnf_spectra.py',ROOT.parent/'research/or4_reencoding.py',ROOT.parent/'reductions.py',ROOT.parent/'model.py',ROOT.parent/'families/boolean.py',
               ROOT.parent/'families/boolean_gadgets.py',xor_path,
               *[ROOT.parent/'optimality'/name for name in ['columns.py','relations.py','spec.py','memory.py','representation.py']]]
    inputs += [ROOT.parent/'counting_contracts.py',ROOT.parent/'registry.py',ROOT.parent/'reductions.json']
    inputs += [ROOT/'check_split.py',ROOT/'check_template_edges.py',ROOT/'check_tsp_costs.py',
               ROOT.parent/'tsp.py',ROOT.parent/'formulas.py',ROOT/'check_subsets.py',
               ROOT.parent/'classic.py',ROOT.parent/'classic_sizes.py',ROOT.parent/'families/independent_sets.py',
               ROOT/'check_subset_ilp.py',ROOT.parent/'encodings/subset_policy.py',ROOT.parent/'transforms/subset_ilp.py',
               ROOT/'check_polarity.py',ROOT.parent/'encodings/ilp_polarity.py',
               ROOT.parent/'SUBSET_ILP.md',ROOT.parent/'SUBSET_POLARITY.md',ROOT/'check_checked.py',
               ROOT.parent/'encodings/subset_masks.py',ROOT.parent/'graph_certificates.py',
               ROOT.parent/'CHECKED_MASKS.md',ROOT.parent/'ILP_COUNT_BOUNDS.md',
               ROOT.parent/'research/polarity_followup/positive_greedy_counterexample.json']
    inputs += [ROOT/'check_weighted_rows.py',ROOT.parent/'encodings/weighted_rows.py',
               ROOT.parent/'transforms/ilp_cnf.py',ROOT.parent/'circuits.py',ROOT.parent/'ILP_CNF.md',
               ROOT.parent/'fixtures/weighted_rows.json',ROOT.parent/'tools/add_weighted_row_fixtures.py']
    inputs += [ROOT/'check_adders.py',ROOT/'export_full_adder.py',ROOT/'full_adder_examples.json',
               ROOT.parent/'encodings/full_adder.py',ROOT.parent/'optimality/witness_cover.py',
               ROOT.parent/'optimality/exact.py',ROOT.parent/'tests/test_witness_cover.py',
               ROOT.parent/'ARITHMETIC_CIRCUITS.md']
    inputs += [ROOT.parent/r['path'] for r in adder_manifest['certificates']]
    inputs += [ROOT/'check_blocks.py',ROOT/'check_catalogues.py',ROOT/'catalogue_export.py',
               ROOT/'export_half_adder.py',ROOT/'half_adder_examples.json',
               ROOT.parent/'encodings/cell_inputs.py',ROOT.parent/'encodings/half_adder.py',
               ROOT.parent/'testing/functional_blocks.py',ROOT.parent/'tests/test_functional_blocks.py']
    inputs += [ROOT/'check_arithmetic_circuits.py',ROOT.parent/'testing/arithmetic_circuits.py',
               ROOT.parent/'fixtures/circuits/arithmetic_circuits.json',ROOT.parent/'tools/build_arithmetic_fixtures.py',
               ROOT.parent/'tests/test_arithmetic_circuits.py']
    inputs += [ROOT/'check_ilp_frontend.py',ROOT.parent/'testing/ilp_frontend.py',
               ROOT.parent/'fixtures/circuits/ilp_frontend.json',ROOT.parent/'tools/build_ilp_frontend_fixtures.py',
               ROOT.parent/'tests/test_ilp_frontend.py']
    inputs += [ROOT.parent/'PROJECTED_WIDTH.md']
    inputs += [ROOT.parent/'SEEDED_ARITHMETIC.md',ROOT/'check_seeded_rows.py',ROOT/'seeded_row_examples.json',
               ROOT.parent/'encodings/weighted_words.py',ROOT.parent/'testing/seeded_rows.py',
               ROOT.parent/'tests/test_seeded_rows.py',ROOT.parent/'tools/build_seeded_fixtures.py',
               ROOT.parent/'fixtures/circuits/seeded_rows.json']
    inputs += [ROOT/'check_cell_widths.py',ROOT/'cell_width_examples.json',
               ROOT.parent/'testing/cell_widths.py',ROOT.parent/'tests/test_cell_widths.py',
               ROOT.parent/'tools/build_cell_width_examples.py',
               ROOT.parent/'research/majority_closure/verify.py',
               ROOT.parent/'research/majority_closure/MajorityClosure.lean',
               ROOT.parent/'research/majority_closure/README.md']
    inputs += [ROOT.parent/r['path'] for r in half_manifest['certificates']]
    inputs += [ROOT.parent/'PARITY_SUM.md',ROOT/'check_parity_slices.py',ROOT/'parity_examples.json',
               ROOT.parent/'encodings/sum_bit.py',ROOT.parent/'encodings/cnf_slices.py',
               ROOT.parent/'testing/parity_slices.py',ROOT.parent/'tests/test_parity_slices.py',
               ROOT.parent/'tools/build_parity_fixtures.py',ROOT.parent/'fixtures/circuits/parity_slices.json',
               ROOT.parent/'research/arithmetic_frontend/ParitySliceCapacity.lean']
    inputs += [ROOT.parent/'WORD_ARITHMETIC.md',ROOT/'check_word_programs.py',ROOT/'word_program_examples.json',
               ROOT.parent/'encodings/modular_words.py',ROOT.parent/'testing/word_programs.py',
               ROOT.parent/'tests/test_word_programs.py',ROOT.parent/'tools/build_word_program_fixtures.py',
               ROOT.parent/'fixtures/circuits/word_programs.json']
    inputs += [ROOT.parent/'research/word_addition'/name for name in
               ('Fixtures.lean','build_certificate.py','certificate.json','examples.json','verify.py','README.md')]
    inputs += [ROOT.parent/'MODULAR_ILP.md',ROOT.parent/'tests/test_word_addition.py']
    inputs += [ROOT.parent/'NUMERIC_ILP.md',ROOT/'check_numeric_ilp.py',ROOT/'check_projected_ilp.py',
               ROOT/'numeric_ilp_examples.json',ROOT/'projected_ilp_examples.json',
               ROOT.parent/'testing/numeric_ilp.py',ROOT.parent/'tests/test_numeric_ilp.py',
               ROOT.parent/'fixtures/numeric/ilp_bridges.json',ROOT.parent/'tools/build_numeric_ilp_fixtures.py',
               ROOT.parent/'transforms/numeric.py',ROOT.parent/'families/numeric.py']
    inputs += [ROOT.parent/'PROJECTED_ILP.md',ROOT.parent/'UNIT_RHS.md',ROOT/'check_linear_equality.py',
               ROOT/'check_narrow_ilp.py',ROOT/'unit_rhs_examples.json',ROOT/'narrow_ilp_examples.json',
               ROOT.parent/'encodings/linear_equality.py',ROOT.parent/'testing/linear_equality.py',
               ROOT.parent/'fixtures/numeric/unit_rhs.json',ROOT.parent/'tests/test_linear_equality.py',
               ROOT.parent/'tools/build_unit_rhs_fixtures.py']
    inputs += [ROOT.parent/'SUM_NORMALIZATION.md',ROOT/'check_sum_normalization.py',
               ROOT/'sum_normalization_examples.json',ROOT.parent/'encodings/subset_sum.py',
               ROOT.parent/'testing/sum_normalization.py',ROOT.parent/'tests/test_sum_normalization.py',
               ROOT.parent/'fixtures/numeric/sum_normalization.json',ROOT.parent/'tools/build_sum_normalization_fixtures.py']
    inputs += [ROOT/'numeric_promotion.json',ROOT/'check_partition_forward.py',
               ROOT/'partition_fixture_check.py',ROOT/'fixture_stream.py',
               ROOT.parent/'testing/partition_forward.py',ROOT.parent/'testing/zero_blocks.py',
               ROOT.parent/'fixtures/numeric/partition_forward.json',ROOT.parent/'PARTITION_FORWARD.md',
               ROOT.parent/'encodings/partition_forward.py',ROOT.parent/'tests/test_partition_forward.py']
    inputs += [ROOT.parent/row['source'] for row in
               json.loads((ROOT/'numeric_promotion.json').read_text(encoding='utf-8'))['modules']]
    inputs += [ROOT/'check_partition_payload.py',ROOT/'check_sat_subset_sum.py',
               ROOT.parent/'research/partition_tags/payload_certificate.py',payload_certificate,
               ROOT.parent/'research/partition_tags/PAYLOAD_PROOF.md',ROOT.parent/'SAT_SUBSET_SUM.md']
    inputs += [ROOT/'check_numeric_routes.py',ROOT/'generate_numeric_routes.py',
               ROOT.parent/'routes.json',ROOT.parent/'routing.py',
               ROOT.parent/'reduction_formulas.json',ROOT.parent/'NUMERIC_ROUTES.md']
    inputs += [ROOT/'check_graph_routes.py',ROOT/'generate_graph_routes.py']
    inputs += [ROOT/'check_csp_routes.py',ROOT/'generate_csp_routes.py',ROOT/'check_csp_tables.py',
               ROOT/'generate_typed_routes.py',ROOT/'generate_subset_routes.py',ROOT/'check_subset_cardinality.py',
               ROOT.parent/'families/csp.py',ROOT.parent/'transforms/constraints.py',
               ROOT.parent/'research/boolean_tables/verify.py',
               ROOT.parent/'research/finite_tables/check_csp_prefix.py',
               ROOT.parent/'research/finite_tables/check_csp_cnf.py',
               ROOT.parent/'research/finite_tables/check_hidden_tables.py',
               ROOT.parent/'research/finite_tables/star_tables.py']
    inputs += [ROOT/'check_path_cycles.py',ROOT/'check_decision_prefix.py',
               ROOT.parent/'rubin.py',ROOT.parent/'research/hamiltonian_path_attachment.md',
               ROOT.parent/'research/path_masks.py']
    inputs += [ROOT/'check_csp_graph_maps.py',ROOT/'check_ordered_graph_maps.py',ROOT/'generate_graph_map_routes.py',
               ROOT/'check_compact_graph_edges.py',ROOT/'check_graph_map_cnf.py',
               ROOT.parent/'transforms/graph_maps.py',ROOT.parent/'families/graph_maps.py',
               ROOT.parent/'encodings/graph_map_sizes.py',ROOT.parent/'encodings/graph_anchors.py',
               ROOT.parent/'encodings/graph_map_cnf.py',ROOT.parent/'encodings/exact_one.py',
               ROOT.parent/'encodings/binary_domains.py',
               ROOT.parent/'research/graph_mapping_attachments.py',ROOT.parent/'GRAPH_MAPS.md',
               ROOT.parent/'counting_contracts.py']
    inputs += [ROOT/'check_subset_destinations.py',ROOT/'generate_subset_destinations.py',
               ROOT.parent/'encodings/local_tuples.py',ROOT.parent/'families/set_matching.py',
               ROOT.parent/'transforms/set_matching.py',ROOT.parent/'encodings/set_matching_sizes.py',
               ROOT.parent/'research/local_clause_graphs/verify_lean.py',
               ROOT.parent/'research/local_clause_graphs/check_prefix_rows.py']
    inputs += [ROOT/name for name in ('check_indexed_cover.py','check_exact_cover_cnf.py','check_compact_cover_ilp.py',
                                     'check_onehot_product.py','check_sparse_cover.py','check_cover_routes.py',
                                     'generate_cover_routes.py')]
    inputs += [ROOT.parent/'research/exact_cover_columns'/name for name in ('check.py','onehot_product.py')]
    inputs += [ROOT.parent/'encodings'/name for name in ('cover_incidence.py','cover_ilp.py','set_cnf.py')]
    report=dict(successful=True,lean=run('env','lean','--version').strip(),
                numeric_promotion=numeric_promotion,partition_forward_cross_language=partition_forward,
                partition_payload_cross_language=partition_payload,sat_subset_sum_cross_language=sat_subset_sum,
                numeric_routes_proved=numeric_route_ids,numeric_routes_cross_language=numeric_routes,
                graph_routes_proved=graph_route_ids,graph_routes_cross_language=graph_routes,
                csp_routes_proved=csp_route_ids,csp_routes_cross_language=csp_routes,
                csp_typed_primitives=list(TABLE_STEPS),csp_table_cross_language=csp_tables,
                subset_routes_proved=subset_route_ids,subset_routes_cross_language=subset_routes,
                subset_cnf_typed_primitives=list(SUBSET_STEPS),subset_cnf_cross_language=subset_cnf,
                subset_destination_routes_proved=subset_destination_ids,
                subset_destination_typed_primitives=list(INCOMING_STEPS),
                subset_destination_routes_cross_language=subset_destinations,
                sat_independent_cross_language=sat_independent,set_packing_cross_language=set_packing,
                indexed_cover_cross_language=indexed_cover,
                exact_cover_frontend_cross_language=cover_frontends,
                exact_cover_routes_proved=cover_route_ids,exact_cover_routes_cross_language=cover_routes,
                **graph_maps,
                path_cycle_cross_language=path_cycles,decision_prefix_cross_language=decision_prefix,
                selected_path_cycle_cross_language=selected_paths,
                elapsed_seconds=time.perf_counter()-start,build_log=build,axiom_log=audit,
                audited_declarations=axioms,cross_language_valuations=cases,source_valuations=sum(1<<w for w in range(9)),
                memory=memory,peak_job_commit_bytes=peak_memory(),
                contract_cross_language=dict(bridge_formulas=bridge_formulas,bridge_assignments=bridge_assignments,
                                             gate_assignments=gate_assignments,gate_coverage=gate_seen),
                flat_cross_language=dict(formulas=flat_formulas,source_assignments=flat_source_assignments,target_assignments=flat_target_assignments),
                cover_certificates=dict(examples=4,signed_triples_per_example=4096,global_helper_bounds=4),
                representation_cross_language=dict(scenarios=representation_scenarios,code_valuations=code_valuations,catalogue_valuations=catalogue_valuations,
                    exclusions=len(representation['examples']),shared_catalogues=len(representation['catalogues'])),
                composition_cross_language=dict(mixed_radix_valuations=len(mixed_seen),enumeration_profiles=len(enumeration_seen),enumeration_valuations=enumeration_values,
                    glued_valuations=len(glue_seen),valid_glued_models=valid_glue_models,shared_phase_tags=2*valid_glue_models,
                    width_formulas=len(width_seen),width_valuations=width_values,or4_valuations=or4_values,pure_valuations=len(pure_seen),
                    route_instances=len(route_cases),route_valuations=len(route_seen)),
                recoding_cross_language=dict(valuations=len(recoding_seen),pair_signatures=len(pair_seen)),
                optimality_cross_language=dict(cube_profiles=121,cube_valuations=len(cube_seen),or5_valuations=len(or5_seen),density_formulas=len(density_seen),three_clause_signatures=len(signature_seen)),
                or_family_cross_language=dict(source_valuations=len(source_family),even_valuations=len(even_family),cost_cases=len(cost_family),or6_valuations=len(or6_family),projection_profiles=len(projection_profiles),projection_valuations=len(projection_values),support_valuations=len(support_seen)),
                recurrence_cross_language=dict(cost_cases=len(recurrence_costs),successor_profiles=len(successor_profiles),successor_valuations=len(successor_values),emitted_cnf_valuations=len(successor_cnf)),
                cnf_cube_cross_language=cnf_cubes,
                signature_cross_language=signatures,
                component_cross_language=components,
                core_cross_language=cores,
                occurrence_cross_language=occurrences,
                layout_cross_language=layouts,
                layout_rejected_corruptions=layout_guards,
                hamiltonian_cross_language=hamiltonian,
                hamiltonian_rejected_corruptions=rejected_hamiltonian,
                symmetry_cross_language=symmetry,
                symmetry_rejected_corruptions=rejected_symmetry,
                hamiltonian_variants_cross_language=variants,
                hamiltonian_variants_rejected_corruptions=rejected_variants,
                runtime_hamiltonian_registry_admitted=True,
                hamiltonian_split_cross_language=split,
                hamiltonian_split_rejected_corruptions=rejected_split,
                template_edge_cross_language=template_edges,
                template_edge_rejected_corruptions=rejected_template_edges,
                tsp_cost_cross_language=tsp_costs,
                tsp_cost_rejected_corruptions=rejected_tsp_costs,
                subset_cross_language=subsets,
                subset_rejected_corruptions=rejected_subsets,
                subset_ilp_cross_language=subset_ilp,
                subset_ilp_rejected_corruptions=rejected_subset_ilp,
                polarity_cross_language=polarities,
                polarity_rejected_corruptions=rejected_polarities,
                weighted_rows_cross_language=weighted_rows,
                weighted_rows_rejected_corruptions=rejected_weighted,
                full_adder_cross_language=adders,
                full_adder_rejected_corruptions=rejected_adders,
                functional_blocks_cross_language=blocks,
                functional_blocks_rejected_corruptions=rejected_blocks,
                arithmetic_circuits_cross_language=arithmetic_circuits,
                arithmetic_circuits_rejected_corruptions=rejected_circuits,
                two_bit_addition=two_bit_addition,
                numeric_ilp_cross_language=numeric_ilp,numeric_ilp_rejected_corruptions=rejected_numeric,
                projected_ilp_cross_language=projected_ilp,projected_ilp_rejected_corruptions=rejected_projected,
                unit_rhs_cross_language=unit_rhs,unit_rhs_rejected_corruptions=rejected_unit_rhs,
                narrow_ilp_cross_language=narrow_ilp,narrow_ilp_rejected_corruptions=rejected_narrow_ilp,
                sum_normalization_cross_language=sum_normalization,sum_normalization_rejected_corruptions=rejected_normalize,
                sum_normalization_scope='Declared positive first-false partition to indexed subset sum, reference and packed constructors, ordinary inverses and exact counts; raw orientations have factor one when empty and two otherwise. Generic Subset Sum packing preserves free zero-weight choices and resolves target greater than total to minimum-field zero-item false. Actual output fields are minimal for emitted values, with coordinatewise reference dominance and polynomial payload bounds. No unrestricted reduction, remaining partition direction or k=50 optimum follows.',
                projected_ilp_frontier_scope='Complete six-coordinate Pareto frontiers for the retained two-port XOR signed-ILP projection class, arbitrary helper/row counts and declared signed fields. Decision/exact and selectable strict positive-uniform division have two incomparable attained points each; this does not classify separately prescribed q>2 or unrestricted reductions.',
                numeric_ilp_scope="Actual indexed subset sum and knapsack to signed Boolean ILP, and subset sum to knapsack: ordinary witness bijections, exact model counts, complete fields/nonzeros/dense payload and polynomial bit bounds. Retained two-port XOR needs two rows for every private dimension, with positive-uniform inheritance and one helper minimum for strict division. Exact and tagged ordinary models are separately checked. No unrestricted encoding or general numeric row optimum follows.",
                ilp_frontend_cross_language=ilp_frontend,
                ilp_frontend_rejected_corruptions=rejected_ilp_frontend,
                cell_width_cross_language=cell_widths,
                seeded_rows_cross_language=seeded_rows,
                seeded_rows_rejected_corruptions=rejected_seeded_rows,
                parity_slices_cross_language=parity_slices,
                parity_slices_rejected_corruptions=rejected_parity_slices,
                word_programs_cross_language=word_programs,
                word_programs_rejected_corruptions=rejected_word_programs,
                cell_width_rejected_corruptions=rejected_widths,
                cell_width_scope='Every coordinate-projected representation of the retained half/full-adder and AND/OR/XOR relations requires maximum clause width at least three, with arbitrary target coordinate type and no helper-count cap. Exact positive fibers and every positive uniform count imply the decision contract. Actual exact/factor-two native and catalogue constructions attain width three. Complete-world catalogue prefix and wanted codecs connect the existing adder contracts for all helper counts and positive requirements. Ordinary fiber enumeration, permutation and padding witness maps are universal; finite fixtures execute both inverse maps on complete small worlds and distinguish wide-codec samples. Nonlocal codecs, contextual aliases/constants, larger-helper M/L optima and whole-primitive/route optimality remain separate.',
                ilp_frontend_scope='Universal parameterized mixed signed-ILP constructor, modular seeded default and retained unseeded arithmetic reference and raw/prefix width modes, ordinary exact and one global factor-two witness inverses/counts, complete closed N/M/L/raw-width parameters. Default N/M/L and ID width do not exceed the arithmetic reference; raw long-clause width is a separate tradeoff. Complete tiny target truth tables and complete native target model sets at larger sizes are distinguished from sampled invalid target worlds and cost-only large-ID headers. No unrestricted optimum or Python-interpreter proof follows.',
                arithmetic_circuits_scope='Universal signed/aliased preexisting-input word addition, comparator and modular sum/comparison semantics; ordinary exact/strict witness maps and N/M/L/width formulas. 7,020 complete small-world profiles, 280 explicitly sampled large-width profiles and 12 cost-only wide-ID profiles. Integer sum comparison requires the proved no-overflow premise. Complete mixed-ILP refinement is recorded in ilp_frontend_scope; word/comparator optimality remains open.',
                half_adder_certificates=dict(replayed=len(half_manifest['certificates']),
                    complete_catalogues=2,maximum_width=3,strict_division_reference_dominated=True,
                    scope='Four retained half-adder ports; width-three minimum-variable Pareto points (4,6,16) exact/decision and (5,6,16) strict. General signed/aliased block correctness, framing, concatenation, assertions and ordinary witness/count/size maps are proved; Complete mixed-row refinement is recorded separately; larger-helper frontiers remain open.'),
                full_adder_certificates=dict(replayed=len(adder_manifest['certificates']),
                    complete_catalogues=3,maximum_width=3,strict_division_reference_dominated=True,
                    scope='Retained five-port width-three templates; minimum helper count and matching M/L minima at that count. Joint cell is the shared arithmetic default; Complete mixed-row refinement is recorded separately.'),
                checked_masks_cross_language=checked_masks,
                checked_masks_rejected_corruptions=rejected_checked,
                cross_language_total_valuations=(
                    partition_payload['source_witness_tags']+partition_payload['target_worlds']
                    +sat_subset_sum['source_worlds']+sat_subset_sum['target_worlds']
                    +numeric_routes['source_worlds']+numeric_routes['target_worlds']
                    +graph_routes['source_worlds']+graph_routes['target_worlds']
                    +csp_routes['source_worlds']+csp_routes['target_worlds']
                    +sum(csp_tables[key]['source_worlds']+csp_tables[key]['target_worlds']
                         for key in ('prefix','hidden','one_hidden_or'))
                    +csp_tables['reverse']['source_worlds']+csp_tables['reverse']['cross_language_target_worlds']
                    +subset_routes['source_worlds']+subset_routes['target_worlds']
                    +subset_cnf['source_worlds']+subset_cnf['target_worlds']
                    +sum(group['source_worlds']+group['target_worlds']
                         for group in (sat_independent,set_packing,subset_destinations))
                    +sum(group['source_worlds']+group['target_worlds'] for group in indexed_cover.values())
                    +sum(group['source_worlds']+group['target_worlds']
                         for group in (cover_frontends['cnf'],cover_frontends['compact_ilp'],cover_routes))
                    +sum(cover_frontends['rectangular_column'][key] for key in ('source_units','target_worlds'))
                    +graph_map_incoming['source_worlds']+graph_map_incoming['compact_checked_tags']
                    +graph_map_ordered['source_worlds']+graph_map_ordered['small_lean_worlds']
                    +sum(replay['source_worlds']+replay['target_worlds']
                         for replay in (graph_map_reverse,graph_map_routes,*graph_map_cnf))
                    +path_cycles['source_worlds']+path_cycles['target_worlds']
                    +selected_paths['source_worlds']+selected_paths['target_worlds']
                    +decision_prefix['source_worlds']+2*decision_prefix['target_worlds_each_variant']
                    +partition_forward['source_worlds'])+partition_forward['target_worlds']+sum(sum_normalization[k] for k in ('source_worlds','target_worlds'))+sum(unit_rhs[k] for k in ('source_valuations','target_valuations'))+narrow_ilp['boundary_worlds']+narrow_ilp['target_valuations']+sum(numeric_ilp[k] for k in ('source_valuations','target_valuations'))+projected_ilp['boundary_worlds']+projected_ilp['target_valuations']+two_bit_addition['native']['exact_target_worlds']+two_bit_addition['native']['strict_target_worlds']+two_bit_addition['native']['boundary_fibers']+sum(word_programs[kind][key] for kind in ('word','row') for key in ('source_valuations','target_valuations'))+parity_slices['census']['profiles']+sum(parity_slices['canonical'][k] for k in ('source_valuations','target_valuations'))+sum(parity_slices['sum'][k] for k in ('source_valuations','target_valuations'))+sum(parity_slices['slice'][k] for k in ('target_valuations','restriction_worlds','boundary_fibers'))+sum(seeded_rows[k] for k in ('source_valuations','target_valuations'))+sum(cell_widths['obstruction'][k] for k in ('boundary_worlds','row_triples','relation_triples'))+sum(cell_widths['cells'][k] for k in ('source_valuations','target_valuations'))+sum(cell_widths['transport'][k] for k in ('source_valuations','target_valuations'))+cell_widths['codecs']['profiles']+sum(ilp_frontend[k] for k in ('source_valuations','target_valuations'))+sum(arithmetic_circuits[k] for k in ('source_worlds','target_valuations'))+sum(blocks[k] for k in ('catalogue_valuations','raw_clause_valuations','source_tag_valuations','target_valuations'))+sum(adders[k] for k in ('catalogue_valuations','raw_clause_valuations','source_tag_valuations','target_valuations'))+sum(weighted_rows[k] for k in ('row_valuations','normalization_values','cost_coordinate_checks','source_valuations','raw_target_valuations','bounded_target_valuations'))+sum(checked_masks[k] for k in ('certified_target_valuations','or_source_valuations','or_exact_valuations','or_strict_valuations'))+sum(polarities[k] for k in ('source_valuations','target_valuations','generic_source_valuations','generic_target_valuations','frontier_source_valuations','frontier_target_valuations'))+sum(subset_ilp[k] for k in ('source_valuations','target_valuations','linear_valuations'))+subsets['source_valuations']+subsets['target_valuations']+subsets['signature_valuations']+sum(tsp_costs[k] for k in ('source_valuations','target_valuations','cost_budget_valuations','tight_source_valuations','tight_support_valuations'))+template_edges['pair_valuations']+template_edges['diagonal_valuations']+split['source_valuations']+split['target_valuations']+variants['source_valuations']+variants['target_valuations']+sum(symmetry[k] for k in ('involution_worlds','rotation_valuations','bidirected_source_valuations','bidirected_target_valuations','guard_valuations'))+sum(hamiltonian[k] for k in ('matrix_valuations','source_valuations','target_valuations'))+layouts['layout_valuations']+layouts['compiler_valuations']+sum(occurrences[k] for k in ('unit_valuations','witness_valuations','guard_valuations'))+cores['generic_valuations']+cores['cnf_valuations']+cores['nested_valuations']+components['split_valuations']+signatures['free_bit_valuations']+signatures['actual_or5_valuations']+sum(cnf_cubes[k] for k in ('clause_valuations','unit_valuations','optimum_valuations'))+len(successor_values)+len(successor_cnf)+len(support_seen)+len(source_family)+len(even_family)+len(or6_family)+len(projection_values)+len(cube_seen)+len(or5_seen)+len(recoding_seen)+cases+bridge_assignments+gate_assignments+flat_source_assignments+flat_target_assignments+code_valuations+catalogue_valuations+len(mixed_seen)+enumeration_values+len(glue_seen)+width_values+or4_values+len(pure_seen)+len(route_seen),
                cross_language_scope='Functional-block fixtures exhaust 65 heterogeneous programs, 2,424 constrained or finally asserted exact/strict profiles, all source/tag and target assignments, both ordinary inverse maps, concatenation, zero dimensions/blocks and signed aliases. Two complete half-adder catalogues include every raw width-three row. Full-adder fixtures exhaust all raw width-three clause codes on five through seven coordinates and 576 signed/aliased exact/strict cell profiles, all source/tag and target worlds and both inverse maps. All prefix valuations through width eight; all normalized CNFs with at most two variables; gate valuations; every signed/repeated two-variable single clause through width five and named flattened boundary formulas; generic complete-world core profiles, all tiny normalized CNFs, raw four-port clauses and the explicitly enumerated small helper-core placements; private-unit boundary fibers, both retained exact/strict witness maps and explicit guard counterexamples; complete small heterogeneous private layouts, three-contract OR4 block families and concrete forward-ID compilers with one global division bit; every directed/undirected graph through three vertices, all full SAT target assignments there, and six four-vertex graph profiles with complete source functions, sampled assignments and independently complete target-model enumeration; complete small involution tables, all cyclic permutations through six vertices, all undirected bidirection profiles through four vertices, and 176 optional matrix variants with full per-source tag/model reconstruction; 73 direct split profiles with complete source functions, full target functions through source order two and structured target samples at larger orders. The two-port obstruction counts are recorded separately from pointwise valuations. Generic edge accounting exhausts 74 simple template tables on two through four vertices against every source digraph through order three: 5,180 profiles, all unordered candidate pairs, all diagonal values and every internal/external edge-code product. TSP fixtures add all undirected graphs through order four and three order-five cases in both cost alphabets, complete raw source/target functions, 618 unsigned widths through 129 bits, 4,686 weighted-list profiles and 1,024 triangle/budget profiles, including the tight-support witness maps and failed-premise counterexamples. Subset fixtures exhaust all six dualities on every graph through order four and six larger profiles, small and 128-bit signed thresholds, both ordinary witness inverses, positive/negative cases and all raw Boolean subsets. Signed widths, common fields and subtraction limits are independently checked. Complete small graph-signature pairs retain equal-count/different-witness and restrictive-threshold controls. Polarity fixtures add both registered compact encodings, full ordinary source/target inverse maps, all masks of generic signed ILPs, and every mask on all small graph profiles with complete target truth tables, exact counts, bit widths and field frontiers. Positive failed-prefix controls and a larger failed-greedy fixture prevent a universal heuristic-optimality claim. Polarity fixtures compare both deterministic hint orders and every small proposed-mask acceptance/fallback. CheckedFixtures additionally exhaust matching graph-certificate decisions, all thresholds of accepted certificates and ordinary exact/strict OR matrices and both typed witness inverses. Weighted-row fixtures exhaust coefficients -3..3 through four variables and all thresholds spanning their truth changes, both integer normalizations, classifications and recognized-row costs. Complete clausal conjunctions compare ordinary raw and prefix-3-CNF clauses, all source/target worlds, both typed inverses, false compaction, free coordinates and explicit unsupported controls for the older restricted frontend. The full mixed-ILP fixtures separately cover both policies, raw/prefix outputs, one global tag and every target model, with sampled large invalid worlds and cost-only headers explicitly marked. ILP fixtures add complete ordinary subset/ILP assignments for all six compact/reference forms, signed thresholds, matrix coefficients/RHS/widths, both inverses, all small signed single rows, zero/repeated/contradictory rows, wide coefficients and sparse-row precondition guards.',
                limitation='The Python interpreter and whole transformation grid are not formally verified. The concrete compiler has polynomial serialized size; a Turing-machine running-time adapter and upstream NP-completeness transport remain open. Four all-helper constraint lower bounds apply to the named signed-triple templates, not unrestricted NP reductions. Eight signed-triple fixed-slot exclusions and three helper lower bounds are proved; OR4 helper-coordinate bounds and matching exact/strict constructions, uniform route composition, private-block witness/count gluing and additive layout lower bounds are proved. An isolated OR4 nonprojective vector codec, both ordinary typed exact/strict target witness equivalences and complete simultaneous size minima are proved, using an actual clause-to-cube semantic bridge and generic unit-elimination count/tag reconstruction. Its decision-only empty target is separately proved correct. An arbitrary-width CNF density gap, unrestricted exact/strict OR4 and OR5 variable minima with matching OR5 constructions, the OR5 witness bijection and the complete three-clause arithmetic exclusion including unused-bit lifting are proved. General OR-k exact/strict variable lower bounds, OR model ranking, the even-arity mixed-radix step, a doubling cost recurrence weighted counted-projection reconstruction, unused-variable count factorization, general occurrence/clause lower bounds and complete OR6 exact/strict size minima are proved. All-arity recurrence costs, binary depth bounds, a generic 2m+1 witness/count step and its actual selector CNF semantics/width/parameters are proved. Full recursive CNF refinement, the Python isolation checker and semantic-recognizer variable/row frontends remain open. The actual-CNF OR5 signature bridge, unrestricted four-clause minimum, eight-occurrence bound (nine with a unit), both ordinary typed witness maps and generic free-bit/unit-elimination contracts are proved. The symbolic prime-divisor component obstruction, full four-binary exclusion and complete isolated OR5 exact/strict size minima are proved. Generic minimal-core extraction, autarky exclusion, a verified finite deletion minimizer, the retained-port signed-slot budget and complete retained OR4 decision size minima are proved. Every at-most-three-clause minimal OR4 zero-core uses at most two active helpers; its concrete finite minimizer is connected to that theorem. Monotone equal-cardinality fibers imply a shared helper witness; this excludes uniform encodings with only nonnegative boundary ports. A two-core single-zero-port full-capacity theorem closes the full retained OR4 four-clause minimum for every positive uniform factor and every helper count. Generic variable-domain unit elimination and forced-coordinate reconstruction are proved. Private-unit fiber bijections and factor-two counts, two-world minimal-core capacity and weighted sublist slack close the ten-occurrence bound. Complete retained-port OR4 decision, exact and strict-division simultaneous minima and both actual exact/strict witness maps are proved. Structural private-coordinate allocation, signed wiring, emitted CNF semantics, both model inverse laws and exact additive parameters are proved. OR4Compiler proves concrete exact and globally tagged strict compiler optimality in the independent raw four-port template class, with decision bounds/attainment/semantics and a shared-tag lower bound. Rooted/canonical Hamiltonian position-matrix SAT and 3-CNF witness bijections, ordinary-target count laws, exact large/small parameters, pair/nonarc counts and prefix-helper costs are proved. Generic free-involution normalization, structural cyclic coordinates and full rotation/reversal/dihedral witness tags are proved. Bidirection has an exact factor-two contract, doubled edge counts, small-graph handling and a vertex-coordinate lower bound under injective source-vertex retention. Optional noncanonical matrix SAT/3-CNF variants now have positive n/2/2n factors, both source/tag inverse maps, exact sizes and division recovery. Their Python registry source-factor programs and runtime source/tag maps are now cross-checked against the typed adapters. Direct cycle splitting now has both arbitrary-size ordinary witness inverses, exact counts, small-graph handling and its vertex parameter. A uniform simple two-port template class has a proved three-vertex minimum, matching the exact splitter; both possible two-vertex templates fail even decision equivalence, excluding pure and positive uniform counting too. A generic internal-edge/source-arc bijection proves n*e_template+m edge accounting, including empty domains and opposite source arcs. Every correct template in that class has at least two internal edges, proving the matching simultaneous (3n,2n+m) size minimum and the complete H02 destination vector. Generic unsigned binary-width minimality, weighted-cost shift/normalization and tight-budget support equivalence are proved. H05 and H05Z have actual ordinary-tour witness bijections, exact counts and full destination parameters; positive 1/2 costs satisfy metricity, while zero/one costs have a positive nonmetric counterexample. The zero/one encoding attains the minimum payload in the complete unsigned format under injective source-vertex retention. The positive two-cost format has a separate minimum assuming nominal bad-cost capacity at least two and budget at least target order. These are scoped format bounds, not unrestricted TSP encoding optima. Minimal positive signed widths, common signed fields and one-bit subtraction growth are proved. All six clique/independent-set/vertex-cover ordinary witness bijections, counts and full destination vectors are proved for arbitrary signed thresholds. Graph complement counts and retained-vertex/same-integer format minima are proved. Under a threshold-independent fixed-label graph map, fixed Boolean converter and prescribed bound map, pair probes force the entire offdiagonal graph and its edge count; both candidate witness inverses and exclusion of a strict uniform factor on positive instances are proved. This class does not cover arbitrary decision-only maps, threshold-dependent graph changes, extra vertices or alternate witness encodings. Generic integer dot products, point/pair supports, signed-field folds and unordered constraints are proved. Ordinary binary ILP instances have actual integer-sum semantics, minimum declared fields and constant true/false format minima. All three subset-to-ILP maps, both the compact implementation and unregistered row reference, have actual ordinary witness inverses, exact counts and complete closed destination vectors. Vacuous-cardinality removal and resolved empty/unique branches are proved; the compact form is coordinatewise no larger than its reference in N/M/NNZ/field widths/payload. Boolean variable complementation now has ordinary witness inverses and dimension/nonzero preservation. General switched graph-row fields have closed formulas using selected cardinality and conflict-shape statistics. The one-bit RHS criterion is equivalent to an exact-size independent-set/cover witness; coefficient width is forced to two with a retained cardinal row and any conflict. A balanced prefix attains the matching two-bit minimum when no one-bit mask exists, and any one-bit mask is optimal in that class. Cardinality-only fields have a complete two-candidate Pareto frontier, minimality, collapse at one-unit gap and an all-negative dense-payload minimum. The actual registered payload and unit-RHS selectors have ordinary witness/count proofs, full destination vectors, a proved payload bound against the old reference, and a universal two-bit coefficient/RHS capacity for the unit mode. These are fixed-row variable-complement class results, not general row count, rank/alternate-codec or sparse-format optima. The actual checked greedy policy has universal ordinary witness/count/vector and prefix-dominance proofs. A matching graph certificate has a Boolean checker equivalence, exact independent/cover spectra and constructive fixed-row mask optima, without a certificate-existence promise. Isolated OR dense signed-ILP formats have unrestricted-matrix N/M/field/payload minima with exact/strict ordinary witness codecs; decision elimination is separate. The actual edgeless-independent-set frontend has an all-n count bridge and n>=2 attained dense-format coordinates. General NNZ and other formats remain open. The checked greedy selector is not a general optimal-mask algorithm. Signed-row normalization, complete single-clause recognition, occurrence minima against arbitrary signed/repeated ordinary clauses, exact raw/prefix witness counts and parameters for all-clausal or individually impossible ILPs, and an abstract additive row-cost comparison are proved. The Python implementation is cross-checked; The full mixed arithmetic frontend now has universal typed witnesses, count and exact size proofs, checked against the actual Python implementation on the separately recorded ILP fixtures. Actual signed-word wiring, the constant comparator, modular sum/comparison, ordinary witness/count/size maps and cached-vector evaluation are proved for arbitrary dimensions; integer sum/comparison requires no overflow. The joint ten-clause full-adder has ordinary exact/strict witness bijections, counts and parameters for arbitrary signed/aliased inputs. Complete weighted catalogue exclusions prove retained five-port width-three minimum-variable Pareto points for decision/exact and strict division; M/L minima apply at those minimum variable counts. The shared Python default uses the joint cell. Larger-helper, width-four, alternate-codec, constant/alias-context and whole-word optima remain open. The registered Subset Sum-to-positive-Partition policy has arbitrary-size ordinary witness/count proofs, raw orientation division recovery, complete source-coordinate destination vectors and a polynomial payload bound. Its fused free-three-input branch has an explicit seven-item/two-bit bijection and fourteen-bit payload, strictly improving the twenty-one-bit composed reference; the general selector is no worse than the proved binary-pair portfolio. The isolated three-free-bit source has minimum dense payloads for decision, normalized and raw exact counting, and both strict division conventions. The registered branch attains the normalized positive-uniform minimum. The SAT/3SAT positional Subset Sum compiler has ordinary witness bijections, exact finite counts, closed field and ordering formulas, and a polynomial payload bound. The slack bit lower bound covers the full uniform deficit interval. Whole-instance isolated/recursive compiler refinement, remaining family adapters, Pareto and machine-runtime obligations remain open.',
                sha256={str(p.relative_to(ROOT.parent)).replace('\\','/'):hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs})
    (ROOT/'verification.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:report[k] for k in ('successful','lean','cross_language_total_valuations',
        'contract_cross_language','peak_job_commit_bytes','elapsed_seconds')},indent=2))


if __name__=='__main__':main()
