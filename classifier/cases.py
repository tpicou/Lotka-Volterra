"""Deterministic regression inputs for the Lean CLI and the published reference."""
import csv
from itertools import permutations
import sys


def extend(s):
    rows = s.split('/')
    return s if len(rows) == 6 else '/'.join([r + '0' for r in rows] + ['00000-'])


def permute(s, p):
    rows = s.split('/')
    return '/'.join(''.join(rows[i][j] for j in p) for i in p)


def cycle(n, negatives):
    rows = [['-' if i == j else '0' for j in range(6)] for i in range(6)]
    for j in range(n):
        rows[(j + 1) % n][j] = '-' if j < negatives else '+'
    return '/'.join(map(''.join, rows))


def inputs(catalogue, exhaustive):
    empty = cycle(0, 0)
    yield empty
    for n in range(2, 7):
        for negatives in (0, 1, 2):
            yield cycle(n, negatives)
    yield ''
    yield empty[:-1]
    yield empty + '0'
    yield empty + ' '
    yield ' ' + empty
    yield empty.replace('/', '0', 1)
    yield empty.replace('/', '//', 1)
    yield empty.replace('0/', '/0', 1)
    yield empty.replace('0', '/', 1)
    yield empty.replace('0', 'x', 1)
    yield empty.replace('0', '０', 1)
    yield empty.replace('-', '−', 1)
    for i in range(6):
        for c in '0+':
            yield empty[:8*i] + c + empty[8*i+1:]
    for s in catalogue:
        yield s
        yield permute(s, (5, 3, 0, 4, 2, 1))
        if exhaustive:
            for p in permutations(range(6)):
                yield permute(s, p)
            positions = [k for k, c in enumerate(s) if k % 8 and c in '+-']
            for mask in range((1 << len(positions)) - 1):
                chars = list(s)
                for bit, k in enumerate(positions):
                    if not mask & (1 << bit):
                        chars[k] = '0'
                yield ''.join(chars)
    # W6 with an additional edge that preserves the cycle condition.
    yield '-++0+0/--0+00/-0-000/000--0/0000-+/0+000-'
    # Transposition changes this verdict. Simultaneous permutations preserve it.
    yield '-000-0/0-000-/00-00+/000--0/000+-+/++-00-'
    yield '-0000+/0-000+/00-00-/000-+0/-00--0/0-+0+-'


def fixtures(project, exhaustive=False):
    ref = project / 'research/six-species-classification'
    sys.path.insert(0, str(ref))
    import classify
    with (ref / 'minimal-obstructions.tsv').open(encoding='utf8') as f:
        catalogue = [extend(row['recipient_rows']) for row in csv.DictReader(f, delimiter='\t')]
    if len(catalogue) != 49 or len(set(catalogue)) != 49 or classify.SIX not in catalogue:
        raise ValueError('Unexpected catalogue or missing W6')
    cases = list(dict.fromkeys(inputs(catalogue, exhaustive)))
    expected = []
    for pattern in cases:
        try:
            classify.parse(pattern)
        except ValueError:
            expected.append('invalid input')
            continue
        verdict = classify.classify(pattern, minimal_rule=True)['verdict']
        if verdict not in {'qualitatively permanent', 'not qualitatively permanent'}:
            raise ValueError('Reference did not resolve ' + pattern)
        expected.append(verdict)
    answers = dict(zip(cases, expected, strict=True))
    if any(answers[s] != 'not qualitatively permanent' for s in catalogue):
        raise ValueError('Reference accepted an obstruction')
    if answers['-0000+/0-000+/00-00-/000-+0/-00--0/0-+0+-'] != 'qualitatively permanent':
        raise ValueError('Unexpected transpose verdict')
    return cases, expected


def compare(cases, expected, text):
    actual = text.splitlines()
    if actual != expected:
        if len(actual) != len(expected):
            raise ValueError(f'Got {len(actual)} results for {len(expected)} inputs')
        for s, a, b in zip(cases, expected, actual, strict=True):
            if a != b:
                raise ValueError(f'{s!r}: reference {a!r}, Lean {b!r}')
    print(f'Matched {len(cases)} inputs against classify.py --minimal-rule')
    for item in ('invalid input', 'qualitatively permanent', 'not qualitatively permanent'):
        print(item, actual.count(item))
