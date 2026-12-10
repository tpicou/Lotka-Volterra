"""Prove the audit rejects unused admissions and axioms outside Maths namespaces.

Deliberately invalid modules live in a separate temporary directory. They
are never written into the project's source or build trees.
"""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

audit = Path('Maths/Audit.lean').read_text(encoding='utf-8')
# Exercise the exact audit command in a minimal imported environment. The
# successful full-project audit already runs immediately before this script.
prefix = 'import Maths\n'
if not audit.startswith(prefix):
    raise SystemExit('Unexpected audit import header; review the negative-control driver')
audit = audit[len(prefix):]
cases = [
    ('unused admitted definition in root namespace',
     'def root_unused_admission : False := by sorry\n', 'sorryAx'),
    ('unused custom axiom in root namespace',
     'axiom root_unrelated_assumption : False\n', 'root_unrelated_assumption'),
]
config = json.loads(subprocess.check_output(
    ['lake', 'env', sys.executable, '-c',
     'import json,os,shutil; print(json.dumps({"lean":shutil.which("lean"),'
     '"path":os.environ.get("LEAN_PATH","")}))'], text=True))
if not config['lean']:
    raise SystemExit('Lean executable not found in the Lake environment')
with tempfile.TemporaryDirectory(prefix='maths-negative-audit-') as directory:
    root = Path(directory)
    (root/'Maths').mkdir()
    source = root/'Maths/GuardNegative.lean'
    compiled = root/'Maths/GuardNegative.olean'
    driver = root/'Check.lean'
    driver.write_text('import Lean\nimport Maths.GuardNegative\n'+audit, encoding='utf-8')
    env = os.environ.copy()
    env['LEAN_PATH'] = str(root)+os.pathsep+config['path']
    for label, bad_source, expected in cases:
        source.write_text('import Init\n'+bad_source, encoding='utf-8')
        build = subprocess.run([config['lean'], '-R', directory, '-o', str(compiled), str(source)],
                               encoding='utf-8', capture_output=True, env=env)
        if build.returncode:
            raise RuntimeError('Negative control failed to compile its probe:\n'+build.stdout+build.stderr)
        checked = subprocess.run([config['lean'], '-R', directory, str(driver)],
                                 encoding='utf-8', capture_output=True, env=env)
        output = checked.stdout+checked.stderr
        if checked.returncode == 0 or 'Unexpected axiom' not in output or expected not in output:
            raise RuntimeError(f'Audit did not reject {label}:\n{output}')
        print(f'NEGATIVE CONTROL PASSED: rejected {label}', flush=True)
