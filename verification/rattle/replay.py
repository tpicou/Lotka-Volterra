"""Linux replay using pinned checkouts and a new, user-specified output directory."""
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys

import check

RATTLE = '3237c1496bb7566637d2bacf51c67d8c984d4e56'
MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'


def run(cwd, cmd, log):
    print('+', *cmd, flush=True)
    with log.open('xb') as stream:
        subprocess.run(cmd, cwd=cwd, check=True, stdout=stream, stderr=subprocess.STDOUT)
    s = check.text(log)
    check.require(not re.search('PANIC|error:|warning:|uncaught exception|sorry|native_decide|ofReduceBool', s, re.I), log)
    return s


def inspect(group, named, full):
    """Apply the public checks to a pair of fresh kernel runs."""
    folder, _, _, _, first, second = check.GROUPS[group]
    packet = check.HERE / folder
    result = json.loads(check.text(packet / 'results.json'))
    check.require((named / 'audit.log').read_bytes() == (packet / 'lean-4.34.1.txt').read_bytes(), 'types or axioms')
    for d, claims, counts in [(named, result['roots'], first), (full, {}, second)]:
        for f in ('left-out.tsv', 'out/fail.tsv'):
            check.require((d / f).read_bytes() == b'', f)
        for f in ('out/changed.tsv', 'roots.txt'):
            check.require((d / f).read_bytes() == (packet / Path(f).name).read_bytes(), f)
        for key, sub in [('drafts', 'out/draft'), ('base', 'base')]:
            pins = {p.relative_to(d).as_posix(): check.digest(p.read_bytes())
                    for p in (d / sub).rglob('*') if p.is_file()}
            check.require(pins == result[key], 'changed ' + key)
        statements = d / 'statements'
        log = check.text(d / 'verdict.log')
        check.verdict(log, check.text(statements / 'axioms.txt'),
                      check.text(statements / 'eps_exists.txt'), claims, counts)
        for name, claim in claims.items():
            f = statements / (name + '.txt')
            with f.open('rb') as stream:
                stream.seek(max(0, f.stat().st_size - 131072))
                pair = stream.read().splitlines()[-2:]
            check.require(pair == [claim['statement'].encode(), claim['dependencies'].encode()], name)
    print('Both named and all-draft outputs match the reviewed records for', group)


def output(cwd, *cmd):
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()


def replay(group, out, rattle, mathlib):
    for checkout, commit in [(rattle, RATTLE), (mathlib, MATHLIB)]:
        check.require(output(checkout, 'git', 'rev-parse', 'HEAD') == commit, checkout)
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checkout, check=True)
    packet = check.HERE / check.GROUPS[group][0]
    antt = rattle / 'antt'
    tr = antt / 'mathlib/tools/translate'
    prefix = Path(output(mathlib, 'lean', '--print-prefix'))
    lib = out / 'lib'
    src = out / 'src'
    check.require('version 4.35.0,' in output(mathlib, 'lean', '--version'), prefix)
    paths = output(mathlib, 'lake', 'env', 'printenv', 'LEAN_PATH').split(':')
    os.environ.update(LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS='1', TR_THREADS='1',
                      JOBS='1', BATCH_MB='70', TASK_MEMORY='6GiB', STEPS='500000000',
                      LEAN_STACK_SIZE_KB='2000000', TR_OV=str(out / 'overrides.dump'),
                      LEAN_PATH=':'.join([str(lib), *(str((mathlib / s).resolve()) for s in paths if s)]),
                      PATH=f"{prefix}/bin:{antt}/target/release:" + os.environ['PATH'])
    out.mkdir(exist_ok=False)
    lib.mkdir()
    src.mkdir()
    named, full = out / 'named', out / 'all'
    named.mkdir()
    shutil.copytree(tr / 'base', named / 'base')
    shutil.copyfile(packet / 'roots.txt', named / 'roots.txt')
    shutil.copyfile(packet / 'Audit.lean.txt', named / 'Audit.lean')
    run(tr / 'lean', ['lean', '-c', out / 'Dump.c', 'Dump.lean'], out / 'compile.log')
    run(tr / 'lean', ['leanc', '-O2', '-o', out / 'dump', out / 'Dump.c', 'dump.c'], out / 'link.log')
    run(named / 'base', ['lean', '-o', lib / 'TrOv.olean', 'TrOv.lean'], out / 'base.log')
    run(out, [out / 'dump', out / 'overrides.dump', '-a', 'TrOv'], out / 'overrides.log')
    rows = json.loads(check.text(packet / 'modules.json'))
    seen = set()
    flags = ['lean', '-DautoImplicit=false', '-DwarningAsError=true', '-E', 'hasSorry']
    for n, data in check.sources(packet):
        f = src.joinpath(*n.split('.')).with_suffix('.lean')
        f.parent.mkdir(exist_ok=True, parents=True)
        f.write_bytes(data)

    def compile_module(n):
        if n in seen:
            return
        for dep in rows[n]['dependencies']:
            compile_module(dep)
        rel = Path(*n.split('.'))
        dest = (lib / rel).with_suffix('.olean')
        dest.parent.mkdir(exist_ok=True, parents=True)
        run(src, [*flags, '-o', dest, rel.with_suffix('.lean')], out / (n + '.build'))
        lines = run(lib, ['leanchecker', '-v', n], out / (n + '.kernel')).splitlines()
        seen.add(n)
        expected = ['replaying ' + k for k in seen if k == n or k.startswith(n + '.')]
        check.require(sorted(lines) == sorted(expected), n)

    for n in rows:
        compile_module(n)
    audit = run(named, [*flags, 'Audit.lean'], named / 'audit.log')
    check.require(audit == check.text(packet / 'lean-4.34.1.txt'), 'Lean correspondence')
    imports = re.findall(r'^import (.+)$', check.text(named / 'Audit.lean'), re.M)
    args = [part for n in imports for part in ('-i', n)]
    names = check.text(packet / 'roots.txt').splitlines()
    dump = run(named, [out / 'dump', named / 'lean.dump', *args, '-f', named / 'roots.txt'], named / 'dump.log')
    check.require(', 0 uses of a constant from a later module' in dump, 'dump')
    (named / 'out').mkdir()
    log = run(named, [tr / 'target/release/tr', 'run', named / 'lean.dump', named / 'out',
                      named / 'base', *names], named / 'translate.log')
    check.require('failures by kind {}' in log and (named / 'out/fail.tsv').read_bytes() == b'', 'translation')
    full.mkdir()
    for name in ['out', 'base']:
        shutil.copytree(named / name, full / name)
    shutil.copyfile(named / 'roots.txt', full / 'roots.txt')
    for d, args in [(named, names), (full, ['--all'])]:
        check.require(not (d / 'cache').exists(), 'preloaded cache')
        os.environ.update(TMPDIR=str(d), ANTT_CACHE_DIR=str(d / 'cache'))
        run(d, [sys.executable, '-B', antt / 'mathlib/tools/check.py', d, antt, *args], d / 'verdict.log')
    inspect(group, named, full)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('group', choices=check.GROUPS)
    for arg in ['output', 'rattle', 'mathlib']:
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    check.main()
    replay(args.group, args.output.resolve(), args.rattle.resolve(), args.mathlib.resolve())
