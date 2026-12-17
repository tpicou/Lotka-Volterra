"""Reject proof escapes and proof files omitted from the audited import closure.

The transitive Lean axiom audit is decisive. This lexical scan is a second
line of defence; it understands strings and nested Lean block comments.
"""
from pathlib import Path
import re
import sys

FORBIDDEN = re.compile(r'\b(sorry|admit|axiom|native_decide|implemented_by)\b')


def scrub(text):
    out = []
    i = 0
    depth = 0
    in_string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                out.extend('  ')
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                out.extend('  ')
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif in_string:
            if text[i] == '\\':
                out.extend('  ')
                i += 2
            else:
                if text[i] == '"':
                    in_string = False
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('/-', i):
            depth = 1
            out.extend('  ')
            i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0:
                j = len(text)
            out.extend(' ' * (j-i))
            i = j
        elif text[i] == '"':
            in_string = True
            out.append(' ')
            i += 1
        else:
            out.append(text[i])
            i += 1
    if depth or in_string:
        raise ValueError('Unterminated block comment or string')
    return ''.join(out)


CLASSIFICATION = 'Maths.SixSpeciesClassification.Hybrid.FinalAssembly'


def reachable_sources(sources, roots=('Maths',)):
    seen = set()
    pending = list(roots)
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        for line in sources[module].splitlines():
            match = re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$', line)
            if match:
                for dep in match[1].split():
                    if dep.startswith('Maths.') and dep not in sources:
                        raise ValueError(f'Missing import {dep} in {module}')
                    if dep in sources and dep not in seen:
                        pending.append(dep)
    return seen


def self_test():
    safe = [
        '/- outer /- sorry -/ admit -/ theorem ok : True := by trivial',
        'def message := "sorry -- /- admit -/"',
        'def message := "quoted \\"sorry\\""',
        '-- axiom fake : False\ntheorem ok : True := by trivial',
    ]
    bad = [
        'theorem bad : False := by sorry',
        '/- outer /- nested -/ -/ def unused : False := by admit',
        'axiom hidden : False',
        'example : True := by native_decide',
        '@[implemented_by alternate] def f := 0',
        'def message := "--"\ndef unused : False := by sorry',
    ]
    for source in safe:
        assert not FORBIDDEN.search(scrub(source)), source
    for source in bad:
        assert FORBIDDEN.search(scrub(source)), source
    for source in ['/- unclosed', '"unclosed']:
        try:
            scrub(source)
        except ValueError:
            pass
        else:
            raise AssertionError('Malformed lexical input was accepted')
    sources = {'Maths': 'import Maths.A', 'Maths.A': 'import Maths.B',
               'Maths.B': '', 'Maths.Forgotten': ''}
    assert reachable_sources(sources) == {'Maths', 'Maths.A', 'Maths.B'}
    sources[CLASSIFICATION] = 'public import Maths.B'
    assert reachable_sources(sources, ('Maths', CLASSIFICATION)) == set(sources) - {'Maths.Forgotten'}
    print('SOURCE GUARD SELF-TEST PASSED: placeholders, nested comments, strings, import closure')


def load_sources():
    files = [Path('Maths.lean'), *sorted(Path('Maths').rglob('*.lean')),
             *sorted(Path('vendor').rglob('*.lean'))]
    sources = {}
    for path in files:
        stripped = scrub(path.read_text(encoding='utf-8'))
        match = FORBIDDEN.search(stripped)
        if match:
            raise SystemExit(f'Forbidden proof escape {match.group()} in {path}')
        module_path = path.relative_to('vendor') if path.parts[0] == 'vendor' else path
        sources['.'.join(module_path.with_suffix('').parts)] = stripped
    return sources


def main():
    sources = load_sources()
    default = reachable_sources(sources)
    proof = reachable_sources(sources, (CLASSIFICATION,))
    missing = set(sources) - default - proof - {'Maths.Audit'}
    if missing:
        raise SystemExit('Unaudited Lean sources are outside both roots: ' + ', '.join(sorted(missing)))
    print(f'SOURCE SCAN PASSED: {len(sources)} files, {len(default)} default, {len(proof)} classification')


if __name__ == '__main__':
    if '--self-test' in sys.argv:
        self_test()
    else:
        main()
