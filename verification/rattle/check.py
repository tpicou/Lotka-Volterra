"""Check the public records. No compiler, network access or kernel executions."""
from pathlib import Path
import csv
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# Directory, named roots, project modules, changed entries, named and full counts.
GROUPS = {
    'paper1': ('paper-1/main', 40, 22, 35, (39270, 48370), (39304, 48404)),
    'graph': ('paper-1/graph', 4, 2, 2, (1795, 6385), (1795, 6385)),
    'paper3': ('paper-3/main', 34, 63, 35, (40584, 49765), (40621, 49802)),
    'outgoing': ('paper-3/outgoing', 1, 26, 35, (38650, 47555), (38684, 47589)),
}
SINGLE = 'Maths.Counterexample.negative_diagonal'
PORT = 'Maths.LotkaVolterraObstructions.FamilyFlow'


def require(test, msg):
    if not test:
        raise ValueError(msg)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def text(p):
    return p.read_bytes().decode('utf-8')


def sources(base):
    rows = json.loads(text(base / 'modules.json'))
    for name, row in rows.items():
        require(re.fullmatch(r'Maths(?:\.[A-Za-z0-9_]+)+', name), name)
        raw = ROOT.joinpath(*name.split('.')).with_suffix('.lean').read_bytes()
        require(digest(raw) == row['source'], name)
        if name == PORT:
            old = 'contDiff_apply ℝ ℝ '.encode()
            require(raw.count(old) == 1, name)
            raw = raw.replace(old, 'contDiff_apply ℝ (fun _ => ℝ) '.encode())
        require(digest(raw) == row['compatibility_source'], name)
        require(set(row['dependencies']) <= rows.keys(), name)
        yield name, raw


def verdict(log, axioms, epsilon, claims, counts):
    n, items = counts
    for content in (log, axioms, epsilon):
        require(not re.search(r'PANIC|error:|warning:|uncaught exception|sorry|native_decide|ofReduceBool|FAILED:', content, re.I), 'diagnostic')
    require(log.count('PASSED:') == 1 and
            f'PASSED: {n} of {n} declarations; each kernel checked {items} items.' in log, 'counts')
    require(log.count('antt-core, the check with no elaborator, ended with exit status 0') == 1
            and log.count("over this run's cache: exit status 0") == 1, 'both kernels')
    require(set(re.findall(r': (\d+) refused', log)) == {'0'} and
            f"{n} of {n} declarations are kept; 0 weren't translated or were refused, and 0 more use those" in log, 'coverage')
    require(axioms.splitlines()[0:5:2] == ['kernel: new', 'kernel: proved', f'checked: {items} items']
            and axioms.count('not checked: 0 files with statements alone, 0 second files with the same items') == 2, 'caches')
    require(re.findall(r'^axiom "([^"]+)"', axioms, re.M) ==
            ['Prim.Axiom.ac', 'Prim.Axiom.lem', 'ml.Base.Choice.eps'], 'axioms')
    require(re.fullmatch(r'native extensions enabled: nat; items that took an answer from native code: \d+',
                         axioms.splitlines()[-1]), 'native computation')
    eps, deps = epsilon.splitlines()[-2:]
    require(eps.startswith('"ml.Base.Choice.eps_exists" ') and deps ==
            '-- it rests on 256 other items; items that took an answer from native code: 0; axioms: "Prim.Axiom.lem", "Prim.Axiom.ac"', 'epsilon')
    wanted = {'eps_exists': (eps, deps)}
    wanted.update({name: (v['statement'], v['dependencies']) for name, v in claims.items()})
    require(sorted(re.findall(r'^-- (?!it rests on )(.+)$', log, re.M)) == sorted(wanted), 'root set')
    for name, (statement, tail) in wanted.items():
        require(log.count('\n-- ' + name + '\n' + statement + '\n' + tail + '\n') == 1, name)


def check(group, rows):
    folder, n, modules, changes, named, full = GROUPS[group]
    p = HERE / folder
    v = json.loads(text(p / 'results.json'))
    require(len(dict(sources(p))) == modules, folder)
    roots = text(p / 'roots.txt').splitlines()
    selected = [r for r in rows if r['group'] == group]
    require(len(roots) == n == len(set(roots)) and roots == [r['root'] for r in selected]
            and set(roots) == set(v['roots']), group)
    require(digest((p / 'changed.tsv').read_bytes()) == v['changed'] and
            len(text(p / 'changed.tsv').splitlines()) == changes, 'changed bodies')
    query = text(p / 'Audit.lean.txt')
    require(digest(query.encode()) == v['query'] and
            re.findall(r'^#check @(.+)$', query, re.M) == roots and
            re.findall(r'^#print axioms (.+)$', query, re.M) == roots, 'queries')
    lean = text(p / 'lean-4.34.1.txt')
    require(lean == text(p / 'lean-4.35.0.txt') and digest(lean.encode()) == v['lean'], 'Lean outputs')
    require(re.findall(r"^'(.+)' depends on axioms:", lean, re.M) == roots, 'Lean reports')
    for r in selected:
        name = r['root']
        claim = v['roots'][name]
        signature = claim['statement'] + '\n'
        require(digest(signature.encode()) == r['core signature line SHA256'], name)
        require(r['draft type'] == r['displayed type draft records'], name)
        allowed = ['propext'] if name == SINGLE else ['Classical.choice', 'Quot.sound', 'propext']
        line = re.findall("^'" + re.escape(name) + r"' depends on axioms: \[([^\]]+)\]", lean, re.M)
        suffix = '.{u_1}' if name in {
            'RelayChain.Family.exactly_one_negative_on_cycle',
            'RelayChain.BrokenOrder.saturated_attraction_of_missing',
            'RelayChain.BrokenOrder.small_subgraph_permanence',
            'RelayChain.Positive.global_attraction',
            'RelayChain.Positive.positive_equilibrium_permanence',
        } else ''
        require(len(line) == 1 and len(re.findall('^@?' + re.escape(name + suffix) + ' : ', lean, re.M)) == 1, name)
        actual = [x.strip().removesuffix('.{u}') for x in line[0].split(',')]
        require(sorted(actual) == allowed == r['Lean axioms'].split(','), name)
        trust = ['Prim.Axiom.lem'] + ([] if name == SINGLE else ['ml.Base.Choice.eps'])
        require(trust == r['AnTT axioms'].split(','), name)
        expected = ('-- it rests on ' + r['kernel other items'] +
                    ' other items; items that took an answer from native code: ' +
                    r['native answers (items)'] + '; axioms: ' + ', '.join(map(json.dumps, trust)))
        require(claim['dependencies'] == expected, name)
    for key, counts in [('named', named), ('all', full)]:
        summary = v['counts'][key]
        require((summary['declarations'], summary['items']) == counts, key)
        files = [text(p / f'{key}-{s}.txt') for s in ('verdict', 'axioms', 'epsilon')]
        verdict(*files, v['roots'] if key == 'named' else {}, counts)
    print(f'{group}  {n} statements, {modules} project modules, both records consistent')


def main():
    manifest = {}
    for line in text(HERE / 'SHA256SUMS').splitlines():
        h, file = line.split('  ')
        p = ROOT / file
        require(p.resolve().is_relative_to(ROOT) and p not in manifest and digest(p.read_bytes()) == h, file)
        manifest[p] = h
    for p in HERE.rglob('*'):
        if p.is_file() and p.name != 'SHA256SUMS' and '__pycache__' not in p.parts:
            require(p in manifest, 'unlisted file ' + p.name)
    rows = list(csv.DictReader(text(HERE / 'shared/named.tsv').splitlines(), delimiter='\t'))
    require(len(rows) == len({r['root'] for r in rows}) == 79, 'coverage')
    for group in GROUPS:
        check(group, rows)
    print('Verified saved records and digests. Fresh kernel replay is a separate step.')


if __name__ == '__main__':
    main()
