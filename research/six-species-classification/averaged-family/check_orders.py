"""Generate family-wide LRAT certificates from pairwise comparisons of formal faces."""
import argparse
from itertools import combinations, permutations
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "averaged-base"))
import check_coverage as base

cnf = base.cnf
ZERO = 64
FALSE = 8193
LAST = 10001 + 12 * 64 * 64 - 1
OPTIONAL = {(0, 4), (1, 2), (5, 2)}


def bigger(rate, i, s, t):
    """DIMACS atom for a strict increase from t to s in growth or population."""
    def available(mask):
        return mask != ZERO and bool(mask & (1 << i)) != rate

    if s == t or not (available(s) or available(t)):
        return FALSE
    if not available(s):
        return cnf.atom(t, i, -1)
    if not available(t):
        return cnf.atom(s, i, 1)
    return 10001 + ((6 * rate + i) * 64 + s) * 64 + t


def witness(tag, *args):
    """The low five bits identify the rule, followed by seven-bit arguments."""
    return tag + 32 * sum(arg * 128**k for k, arg in enumerate(args))


def insert(formula, rule, *lits):
    if -FALSE not in lits:
        formula.add_clause(rule, *(lit for lit in lits if lit != FALSE))


def comparison_orders():
    f = cnf.Formula()
    for rate in (False, True):
        for i in cnf.SPECIES:
            nodes = [s for s in cnf.FACES if bool(s & (1 << i)) != rate] + [ZERO]
            for s, t in combinations(nodes, 2):
                insert(f, witness(25, rate, i, s, t),
                       -bigger(rate, i, s, t), -bigger(rate, i, t, s))
            for s, t, u in permutations(nodes, 3):
                st, su, ut = (bigger(rate, i, x, y) for x, y in ((s, t), (s, u), (u, t)))
                insert(f, witness(26, rate, i, s, t, u), -st, su, ut)
                insert(f, witness(27, rate, i, s, t, u), -st, -bigger(rate, i, t, u), su)

    return f


def orders():
    f = comparison_orders()
    matrix = base.matrix()
    for s, t in combinations(cnf.FACES, 2):
        for i in cnf.SPECIES:
            for enabled in (False, True):
                # Compare identical rows at two faces. The intrinsic term cancels.
                terms = [(bigger(True, i, t, s), bigger(True, i, s, t))]
                for j in cnf.SPECIES:
                    sign = int(enabled) if (i, j) in OPTIONAL else matrix[i][j]
                    ups, downs = bigger(False, j, s, t), bigger(False, j, t, s)
                    if sign > 0:
                        terms.append((ups, downs))
                    elif sign < 0:
                        terms.append((downs, ups))
                    else:
                        terms.append((FALSE, FALSE))
                guard = (-1 if enabled else 1) * (9001 + i)
                for reverse in (False, True):
                    for trigger, term in enumerate(terms):
                        insert(f, witness(28, i, s, t, enabled, reverse, trigger), guard, -term[reverse],
                               *(other[not reverse] for other in terms))
    return f


def dimacs(clauses):
    body = "".join(" ".join(map(str, clause)) + " 0\n" for clause in clauses)
    return f"p cnf {LAST} {len(clauses)}\n" + body


def generate(kind, f, common, solver, dest):
    if kind == "placement":
        schema = base.placement(common, ordinary_only=True)
    else:
        schema = cnf.query(None, kind, common)
    replay(kind, f, schema, solver, dest)


def replay(kind, f, schema, solver, dest):
    origins = dict(f.origins)
    for clause, rule in schema.origins.items():
        origins[clause] = rule if isinstance(rule, int) else cnf.encode_rule(rule)
    clauses = sorted(origins)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        inp, trace = tmp / "input.cnf", tmp / "proof.lrat"
        inp.write_text(dimacs(clauses), encoding="ascii")
        # Refuting successively smaller cores reduces the kernel's proof terms.
        modes = [[], [], [], [], ["--unsat" if kind == "placement" else "--plain"]]
        for index, mode in enumerate(modes):
            command = [solver, *mode, "--quiet", "--lrat", "--no-binary", str(inp), str(trace)]
            result = subprocess.run(command, stdout=subprocess.DEVNULL)
            if result.returncode != 20:
                raise RuntimeError(f"{kind} expected UNSAT, got {result.returncode}")
            final = index + 1 == len(modes)
            stem = dest / kind if final else tmp / f"core-{index}"
            counts = cnf.trim(clauses, origins, trace, stem, encode=lambda n: n, serialize=dimacs)
            if not final:
                inp = stem.with_suffix(".cnf")
                clauses = [tuple(map(int, line.split()[:-1])) for line in
                           inp.read_text(encoding="ascii").splitlines()[1:]]
    print(f"{kind}: {counts[0]} input clauses, {counts[1]} LRAT steps", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    comparisons = orders()
    common = cnf.common_constraints()
    for kind in ("facet", "subfaces", "placement"):
        generate(kind, comparisons, common, args.solver, args.output)


if __name__ == "__main__":
    main()

