"""Replay the default build with Lean's kernel and check the exact module set.

Imported mathlib is trusted as the pinned dependency. This is Lean's own
kernel replay tool, not an independent theorem prover.
"""
import json
import os
import subprocess
from pathlib import Path

from check_sources import load_sources, reachable_sources

def checked_modules(expected, output):
    actual = [s.removeprefix('replaying ') for s in output.splitlines() if s.startswith('replaying ')]
    if sorted(actual) != sorted(expected):
        raise ValueError(f'Unexpected kernel coverage: {len(actual)} reports, '
                         f'missing {set(expected)-set(actual)}, extra {set(actual)-set(expected)}')
    return sorted(actual)


def main():
    modules = reachable_sources(load_sources())
    if len(modules) != 756 or 'Maths' not in modules:
        raise SystemExit('Unexpected default closure, review the module list')
    # Lean 4.34.1 selects module prefixes. Requesting Maths already selects
    # every descendant. Require an exact list even after a successful exit.
    result = subprocess.run(['lake', 'env', 'leanchecker', '-v', 'Maths'],
                            env=dict(os.environ, LEAN_NUM_THREADS='1'),
                            stdout=subprocess.PIPE, encoding='utf8')
    print(result.stdout, end='', flush=True)
    result.check_returncode()
    checked = checked_modules(modules, result.stdout)
    results = [{'module': name, 'kernel_replay': 'passed'} for name in checked]
    Path('verification').mkdir(exist_ok=True)
    Path('verification/kernel-replay.json').write_text(json.dumps(results, indent=2)+'\n')
    print(f'KERNEL REPLAY PASSED: {len(results)} modules', flush=True)


if __name__ == '__main__':
    main()
