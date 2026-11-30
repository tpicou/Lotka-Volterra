"""Generate and refute the optional Profile A sign constraints with CaDiCaL.

Usage: python check_localization.py --solver /path/to/cadical --output /tmp/certs
The output directory is optional. When supplied, it receives dependency-trimmed
DIMACS inputs, their clause-rule witnesses, and LRAT proofs for independent replay.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import permutations
from pathlib import Path
import re
import subprocess
import tempfile


N = 6
SPECIES = range(N)
FACES = range(64)
BOUNDARY = range(63)
PATTERNS = ("uw", "vw", "uvw", "w", "u", "v", "uv")
COMPARISONS = ((1, 3, 5), (1, 7, 5), (5, 7, 5), (33, 35, 2), (33, 43, 2), (41, 43, 2))
ATLAS = Path(__file__).resolve().parents[4] / "Maths/SixSpeciesClassification/ProfileAUVWAtlas.lean"
PERMUTATIONS = [
    (p, (-1) ** sum(p[i] > p[j] for i in SPECIES for j in range(i + 1, N)))
    for p in permutations(SPECIES)
]


def contains(mask, species):
    return bool(mask & (1 << species))


def columns(mask):
    return tuple(i + N * contains(mask, i) for i in SPECIES)


def atom(mask, i, sign):
    return 1 + N * (mask & ~(1 << i)) + i + (384 if sign < 0 else 0)


def physical(s):
    return 769 + s


def active(s):
    return 833 + s


def chosen(s):
    return 897 + s


def edge(s, t):
    return 961 + 64 * s + t


class Formula(set):
    def __init__(self, base=()):
        super().__init__(base)
        self.origins = dict(getattr(base, "origins", {}))

    def add_clause(self, rule, *literals):
        clause = set(literals)
        if all(-lit not in clause for lit in clause):
            key = tuple(sorted(clause))
            self.add(key)
            self.origins.setdefault(key, rule)


def polynomial_sign(poly):
    signs = {(v > 0) - (v < 0) for v in poly.values() if v}
    if len(signs) > 1:
        return None
    return next(iter(signs), 0)


def sign_equation(clauses, row, terms):
    """In a zero sum any strict sign must be compensated by its opposite.

    Each term is (coefficient sign, positive-atom, negative-atom). An
    indeterminate coefficient contributes a possible sign if the input is
    nonzero, and never forces one.
    """
    for direction in (1, -1):
        possible, opposite = [], []
        for sign, pos, neg in terms:
            if sign is None:
                possible.extend((pos, neg))
            elif sign:
                favorable, unfavorable = (pos, neg) if sign == direction else (neg, pos)
                possible.append(favorable)
                opposite.append(unfavorable)
        for lit in opposite:
            clauses.add_clause(("equation", *row, direction == 1, lit), -lit, *possible)


def displayed_matrix(pattern):
    return [
        [-1, 1, int("u" in pattern), 0, -1, 1],
        [-1, -1, 1, 0, 0, int("v" in pattern)],
        [0, 0, -1, -1, 0, 1], [0, 0, 1, -1, 1, 0],
        [1, 0, 0, 0, -1, 0], [-1, 0, 0, -1, -int("w" in pattern), -1],
    ]


def coefficient_function(pattern):
    return matrix_coefficients(displayed_matrix(pattern))


def matrix_coefficients(matrix):
    # Column labels 0..5 are the identity, labels 6..11 are minus A.

    @cache
    def determinant(cols):
        poly = Counter()
        if len(set(cols)) != N:
            return poly
        for perm, parity in PERMUTATIONS:
            sign, monomial = parity, 0
            for i, col in zip(perm, cols):
                if col < N:
                    if i != col:
                        break
                else:
                    j = col - N
                    if not matrix[i][j]:
                        break
                    sign *= -matrix[i][j]
                    if i != j:
                        monomial |= 1 << (N * i + j)
            else:
                poly[monomial] += sign
        return poly

    def coefficient(target, i, col):
        cols = list(columns(target))
        cols[i] = col
        return determinant(tuple(cols))

    return coefficient


def basis_constraints(pattern):
    return matrix_constraints(displayed_matrix(pattern), COMPARISONS, face13=True)


def common_constraints():
    clauses = Formula()
    for s in FACES:
        residents = [atom(s, i, 1) for i in SPECIES if contains(s, i)]
        for i in SPECIES:
            if contains(s, i):
                clauses.add_clause(("physicalPos", s, i), -physical(s), atom(s, i, 1))
        clauses.add_clause(("physicalIff", s), physical(s), *(-lit for lit in residents))
        for i in SPECIES:
            clauses.add_clause(("sign", s, i), -atom(s, i, 1), -atom(s, i, -1))
        for t in FACES:
            if s != t and s & ~t == 0:
                clauses.add_clause(("invader", s, t), -physical(s), -physical(t),
                                   *(atom(s, i, 1) for i in SPECIES if contains(t & ~s, i)))
    clauses.add_clause(("full",), physical(63))
    return clauses


def matrix_constraints(matrix, comparisons=(), *, face13=False):
    coefficient = matrix_coefficients(matrix)

    def term(mask, i, sign):
        return sign, atom(mask, i, 1), atom(mask, i, -1)

    clauses = common_constraints()
    if face13:
        clauses.add_clause(("face13",), -physical(13), atom(13, 4, 1), atom(13, 5, 1))
    for t in BOUNDARY:
        for i in SPECIES:
            if contains(t, i):
                continue
            for s in FACES:
                if s != t:
                    sign_equation(clauses, (s, ("single", t, i)), [term(t, i, -1)] + [
                        term(s, j, polynomial_sign(coefficient(t, i, c)))
                        for j, c in enumerate(columns(s))
                    ])

    # Difference of two Cramer numerators of the same species. Each
    # coefficient is subtracted as an integer polynomial before taking its sign.
    for s in (49, 53, 57):
        for index, (a, b, i) in enumerate(comparisons):
            terms = [term(a, i, -1), term(b, i, 1)]
            for j, c in enumerate(columns(s)):
                difference = coefficient(a, i, c).copy()
                difference.subtract(coefficient(b, i, c))
                terms.append(term(s, j, polynomial_sign(difference)))
            sign_equation(clauses, (s, ("diff", index)), terms)
    return clauses


def weak_graph(clauses, two_sided):
    clauses.add_clause(("activeNonempty",), *(active(s) for s in BOUNDARY))
    for s in BOUNDARY:
        clauses.add_clause(("activePhysical", s), -active(s), physical(s))
        clauses.add_clause(("next", s, True), -active(s), *(edge(s, t) for t in BOUNDARY if s != t))
        if two_sided:
            clauses.add_clause(("next", s, False), -active(s), *(edge(t, s) for t in BOUNDARY if s != t))
        for t in BOUNDARY:
            if s == t:
                continue
            e = edge(s, t)
            clauses.add_clause(("endpoint", s, t, True), -e, active(s))
            clauses.add_clause(("endpoint", s, t, False), -e, active(t))
            for i in SPECIES:
                if contains(t & ~s, i):
                    clauses.add_clause(("edgeSign", s, t, i, True), -e, -atom(s, i, -1))
                if contains(s & ~t, i):
                    clauses.add_clause(("edgeSign", s, t, i, False), -e, -atom(t, i, 1))


def compensated(clauses, guard):
    clauses.add_clause(("choose",), *(chosen(s) for s in BOUNDARY))
    for i in SPECIES:
        absent = [s for s in BOUNDARY if not contains(s, i)]
        losses = []
        for s in absent:
            witness = 6001 + N * s + i
            clauses.add_clause(("lossWitness", s, i, True), -witness, chosen(s))
            clauses.add_clause(("lossWitness", s, i, False), -witness, atom(s, i, -1))
            losses.append(witness)
        for s in absent:
            clauses.add_clause(("compensation", s, i), *guard(i), -chosen(s), -atom(s, i, 1), *losses)


def atlas_rows(pattern):
    source = ATLAS.read_text(encoding="utf-8").split(
        f"def {pattern} : List Root := [\n", 1)[1]
    source = source.split("]\n", 1)[0] + "]"
    for line in source.splitlines():
        if not line.strip():
            continue
        row = re.fullmatch(r"\s*⟨\{([\d,]+)\}, !\[(.*)\], (true|false)⟩(?:,|\])?", line)
        if row is None:
            raise ValueError(f"Unrecognized atlas row: {line}")
        faces, gains, flag = row.groups()
        groups = re.findall(r"\{[\d,]+\}|∅", gains)
        if len(groups) != N or ", ".join(groups) != gains:
            raise ValueError(f"Unrecognized atlas gains: {gains}")
        yield set(map(int, faces.split(","))), [
            list(map(int, re.findall(r"\d+", group))) for group in groups], flag == "true"


def query(pattern, kind, base):
    clauses = Formula(base)
    if kind == "facet":
        weak_graph(clauses, False)
        clauses.add_clause(("omit",), *(8001 + i for i in SPECIES))
        for i in SPECIES:
            for s in BOUNDARY:
                if contains(s, i):
                    clauses.add_clause(("facet", i, s), -(8001 + i), -active(s))
    elif kind == "subfaces":
        compensated(clauses, lambda i: [-(8001 + i)])
        clauses.add_clause(("outerChoice",), *(8101 + t for t in range(1, 63)))
        for s in BOUNDARY:
            clauses.add_clause(("chosenValid", s), -chosen(s), physical(s))
        for t in range(1, 63):
            outer = 8101 + t
            clauses.add_clause(("outerPhysical", t), -outer, physical(t))
            for i in SPECIES:
                if contains(t, i):
                    clauses.add_clause(("outerRow", t, i), -outer, 8001 + i)
            for s in BOUNDARY:
                if s == t or s & ~t:
                    clauses.add_clause(("outside", t, s), -outer, -chosen(s))
    elif kind == "root":
        weak_graph(clauses, True)
        compensated(clauses, lambda i: [])
        for s in BOUNDARY:
            clauses.add_clause(("chosenValid", s), -chosen(s), active(s))
        rows = list(atlas_rows(pattern))
        if len(rows) != dict(uw=8, vw=14, uvw=15, w=8, u=4, v=4, uv=4)[pattern]:
            raise ValueError("Incomplete atlas")
        for index, (faces, gains, weak) in enumerate(rows):
            outside = [chosen(s) for s in BOUNDARY if s not in faces]
            for i, masks in enumerate(gains):
                for s in masks:
                    bad = 7001 + N * s + i
                    clauses.add_clause(("badGain", s, i, True), -bad, chosen(s))
                    clauses.add_clause(("badGain", s, i, False), -bad, -atom(s, i, 1))
                    outside.append(bad)
            if weak:
                clauses.add_clause(("badWeak", True), -7999, chosen(35))
                clauses.add_clause(("badWeak", False), -7999, atom(35, 2, 1))
                outside.append(7999)
            clauses.add_clause(("outsideRoot", index), *outside)
    else:
        raise ValueError(kind)
    return clauses


def dimacs(clauses):
    rows = [" ".join(map(str, clause)) + " 0" for clause in clauses]
    return f"p cnf 8192 {len(rows)}\n" + "\n".join(rows) + "\n"

RULE_NAMES = ("sign physicalPos physicalIff full face13 invader equation activeNonempty "
              "activePhysical next endpoint edgeSign choose chosenValid lossWitness compensation "
              "omit facet outerChoice outerPhysical outerRow outside badGain badWeak outsideRoot").split()


def encode_rule(rule):
    name, *args = rule
    if name == "equation":
        s, row, forward, trigger = args
        code = 384 + row[1] if row[0] == "diff" else 6 * row[1] + row[2]
        args = [s, code, forward, trigger]
    return RULE_NAMES.index(name) + 32 * sum(int(a) * 8192**i for i, a in enumerate(args))


def trim(clauses, origins, trace, dest, *, encode=encode_rule, serialize=dimacs):
    used = {}
    last = None
    for line in trace.read_text().splitlines():
        fields = line.split()
        if fields[1] == "d":
            continue
        step, *data = map(int, fields)
        end = data.index(0)
        used[step] = data[:end], data[end+1:-1]
        if end == 0:
            last = step
    if last is None:
        raise ValueError("Missing empty clause")
    todo, needed = [last], set()
    while todo:
        step = todo.pop()
        if step in needed:
            continue
        needed.add(step)
        if step > len(clauses):
            hints = used[step][1]
            if any(h <= 0 for h in hints):
                raise ValueError("Expected RUP hints")
            todo.extend(hints)
    inputs = sorted(i for i in needed if i <= len(clauses))
    steps = sorted(needed.difference(inputs))
    indices = {old: new for new, old in enumerate(inputs + steps, start=1)}
    dest.with_suffix(".cnf").write_text(serialize([clauses[i-1] for i in inputs]), encoding="ascii")
    dest.with_suffix(".rules").write_text(
        "\n".join(str(encode(origins[clauses[i-1]])) for i in inputs) + "\n", encoding="ascii")
    with dest.with_suffix(".lrat").open("w", encoding="ascii") as proof:
        for i in steps:
            clause, hints = used[i]
            print(indices[i], *clause, 0, *(indices[h] for h in hints), 0, file=proof)
    return len(inputs), len(steps)


def replay_lean(lean, dest):
    # fromLRATAux assembles a Lean proof. addDecl type-checks its proof term.
    # Each input goes in its own Lean process to release large proof trees.
    source = dest.with_suffix(".lean")
    source.write_text(
        'import Mathlib.Tactic.Sat.FromLRAT\n'
        'open Lean Elab Command in\n'
        'elab "replay" cnf:term:max trace:term:max : command => do\n'
        '  liftTermElabM do\n'
        '    let input ← unsafe Term.evalTerm String (mkConst ``String) cnf\n'
        '    let hints ← unsafe Term.evalTerm String (mkConst ``String) trace\n'
        '    let (_, ctx, _, proof) ← Mathlib.Tactic.Sat.fromLRATAux input hints `certificate\n'
        '    addDecl <| Declaration.thmDecl {\n'
        '      name := `refutation, levelParams := [],\n'
        '      type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx (mkConst ``Sat.Clause.nil),\n'
        '      value := proof }\n'
        'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
        f'replay (include_str "{dest.name}.cnf") (include_str "{dest.name}.lrat")\n'
        '#print axioms refutation\n', encoding="utf-8")
    subprocess.run([lean, str(source)], check=True)


def check_query(name, formula, solver, output, lean):
    clauses = sorted(formula)
    with tempfile.TemporaryDirectory() as folder:
        cnf, trace = (Path(folder) / filename for filename in ("input.cnf", "trace.lrat"))
        cnf.write_text(dimacs(clauses), encoding="ascii")
        command = [solver, "--quiet", str(cnf)]
        if output:
            command = [solver, "--quiet", "--lrat", "--no-binary", str(cnf), str(trace)]
        result = subprocess.run(command, capture_output=True, text=True)
        if result.returncode != 20:
            raise RuntimeError(f"{name}: expected UNSAT (exit 20), got exit "
                               f"{result.returncode}. {result.stdout[:800]} {result.stderr}")
        counts = trim(clauses, formula.origins, trace, output / name) if output else None
        print(f"{name} UNSAT, {len(clauses)} clauses" +
              (f", retained {counts[0]} inputs and {counts[1]} proof steps" if counts else ""), flush=True)
        if lean:
            replay_lean(lean, output / name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--lean", help="Also replay each refutation with this Lean binary (requires --output)")
    parser.add_argument("--pattern", choices=PATTERNS, action="append")
    args = parser.parse_args()
    if args.lean and not args.output:
        parser.error("--lean requires --output")
    if args.output:
        args.output.mkdir(exist_ok=True, parents=True)
    for pattern in args.pattern or PATTERNS:
        base = basis_constraints(pattern)
        for kind in ("facet", "subfaces", "root"):
            formula = query(pattern, kind, base)
            check_query(f"{pattern}-{kind}", formula, args.solver, args.output, args.lean)


if __name__ == "__main__":
    main()
