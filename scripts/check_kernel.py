"""Replay each project module through Lean's kernel, one module at a time.

Imported mathlib is trusted as the pinned dependency. This is Lean's own
kernel replay tool, not an independent theorem prover.
"""
import json
import subprocess
import time
from pathlib import Path

modules = [p.with_suffix('').as_posix().replace('/', '.') for p in sorted(Path('Maths').rglob('*.lean'))
           if p != Path('Maths/Audit.lean')]
modules += [p.relative_to('vendor').with_suffix('').as_posix().replace('/', '.')
            for p in sorted(Path('vendor').rglob('*.lean'))]
results = []
for module in modules:
    started = time.monotonic()
    print(f'KERNEL REPLAY {module}', flush=True)
    subprocess.run(['lake', 'env', 'leanchecker', module], check=True)
    results.append({'module': module, 'kernel_replay': 'passed',
                    'seconds': round(time.monotonic()-started, 2)})
Path('verification').mkdir(exist_ok=True)
Path('verification/kernel-replay.json').write_text(json.dumps(results, indent=2)+'\n')
print(f'KERNEL REPLAY PASSED: {len(results)} modules', flush=True)
