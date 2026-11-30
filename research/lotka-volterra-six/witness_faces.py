"""Exact face and internal-stability tests for candidate LV boundary cycles.

check_faces accepts a rational matrix, growth vector and cyclic sequence of
supports. An integer is a bit mask, a string lists one-based species digits
and a collection lists zero-based indices. Optional Lyapunov weights are keyed by support masks in
increasing species order. No numerical eigenvalue calculation is used.
"""
import argparse
import json
from fractions import Fraction
from graphlib import CycleError, TopologicalSorter
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path


_old = run_path(str(Path(__file__).resolve().parents[1] / "lotka-volterra" / "verify.py"))
block = _old["block"]
determinant = _old["determinant"]
equilibrium = _old["equilibrium"]
subsets = _old["subsets"]
label = _old["label"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hurwitz_minors(matrix):
    """Leading Hurwitz determinants of det(sI-M), including all dimensions."""
    n = len(matrix)
    coefficients = [1] + [
        (-1)**k * sum(determinant(block(matrix, selected))
                      for selected in combinations(range(n), k))
        for k in range(1, n + 1)
    ]
    h = [[coefficients[2*j-i+1] if 0 <= 2*j-i+1 <= n else 0
          for j in range(n)] for i in range(n)]
    return [determinant(block(h, range(k))) for k in range(1, n+1)]


def vl_minors(matrix, weights):
    require(len(weights) == len(matrix) and all(d > 0 for d in weights), "VL weights")
    sym = [[-weights[i]*a - weights[j]*matrix[j][i] for j, a in enumerate(row)]
           for i, row in enumerate(matrix)]
    return [determinant(block(sym, range(k))) for k in range(1, len(matrix)+1)]


def qualitative_vl(matrix):
    """HKS (2008), (1.2) with strict negative diagonal."""
    n = len(matrix)
    if any(matrix[i][i] >= 0 for i in range(n)):
        return False
    if any(matrix[i][j]*matrix[j][i] > 0 for i, j in combinations(range(n), 2)):
        return False
    for k in range(3, n+1):
        for path in permutations(range(n), k):
            if path[0] == min(path) and all(matrix[j][i] for i, j in zip(path, path[1:]+path[:1])):
                return False
    return True


def vl_certificate(matrix, support, supplied):
    restricted = block(matrix, support)
    mask = sum(1 << i for i in support)
    if mask in supplied:
        weights = list(map(Fraction, supplied[mask]))
        minors = vl_minors(restricted, weights)
        require(all(d > 0 for d in minors), f"Invalid supplied VL on {label(support)}")
        return {"test": "weighted Sylvester minors", "weights": list(map(str, weights)),
                "minors": list(map(str, minors))}
    if qualitative_vl(restricted):
        return {"test": "qualitative diagonal Lyapunov stability"}
    minors = vl_minors(restricted, [1]*len(restricted))
    if all(d > 0 for d in minors):
        return {"test": "identity weights", "minors": list(map(str, minors))}
    return None


def check_faces(matrix, growth, cycle, weights=None, *, reduced=False):
    """Return exact face certificates, or raise ValueError on an unresolved step."""
    n = len(matrix)
    species = frozenset(range(n))
    require(n > 0 and len(growth) == n and all(len(row) == n for row in matrix), "Shape")
    require(all(not isinstance(v, float) for v in (*growth, *(a for row in matrix for a in row))),
            "Supply exact coefficients")
    matrix = [list(map(Fraction, row)) for row in matrix]
    growth = list(map(Fraction, growth))
    require(all(matrix[i][i] < 0 for i in species), "Negative diagonal required")
    if reduced:
        # A P-matrix is a B-matrix in the Lotka–Volterra dissipativity
        # criterion, so every principal subsystem has a compact absorber
        # (Garay–Hofbauer, SIAM J. Math. Anal. 34 (2003), proof of Thm. 11.6).
        negative = [[-a for a in row] for row in matrix]
        require(all(determinant(block(negative, s)) > 0 for s in subsets(species)),
                "The reduced system needs a P-matrix")
    else:
        _old["cycles"](matrix)
    supplied = weights or {}
    def support(value):
        if isinstance(value, int):
            require(0 <= value < (1 << n), "Invalid species mask")
            return frozenset(i for i in species if value & (1 << i))
        if isinstance(value, str):
            return _old["support"](value)
        return frozenset(value)

    cycle = [support(value) for value in cycle]
    require(len(cycle) >= 2 and len(set(cycle)) == len(cycle), "Repeated or missing node")
    require(all(s < species for s in cycle), "Every node needs a proper support")
    points = {}
    rates = {}
    for s in subsets(species):
        x, g = equilibrium(matrix, growth, s)
        if all(x[i] > 0 for i in s):
            points[s], rates[s] = x, g
    require(species in points, "No compatible positive equilibrium")
    require(all(s in points for s in cycle), "Infeasible cycle node")
    minors = {}
    for source in cycle:
        resident = sorted(source)
        jacobian = [[points[source][i]*matrix[i][j] for j in resident] for i in resident]
        minors[source] = hurwitz_minors(jacobian)
        require(all(h > 0 for h in minors[source]), f"Resident block is not Hurwitz at {label(source)}")
    reports = []
    invaders = []
    for source, target in zip(cycle, cycle[1:] + cycle[:1]):
        face = source | target
        step = f"{label(source)} -> {label(target)}"
        entering = target - source
        require(face < species and len(entering) == 1, f"Face or gain at {step}")
        invader = next(iter(entering))
        invaders.append(invader)
        require(rates[source][invader] > 0 and all(rates[source][i] < 0
                for i in species - source - entering), f"Source external eigenvalues at {step}")
        require(all(rates[target][i] < 0 for i in face-target), f"Target saturation at {step}")
        report = {"source": label(source), "target": label(target), "invader": invader+1,
                  "hurwitz_minors": list(map(str, minors[source]))}
        full_vl = vl_certificate(matrix, face, supplied)
        if full_vl is not None:
            report.update(method="full-face Lyapunov function", vl=full_vl)
        else:
            target_vl = vl_certificate(matrix, target, supplied)
            require(target_vl is not None, f"Needs VL weights for target {label(target)} at {step}")
            require(target < face and face not in points, f"Needs full-face convergence at {step}")
            vertices = [s for s in rates if s < face]
            for s in vertices:
                require(all(rates[s][i] != 0 for i in face-s),
                        f"Zero transverse invasion on {label(s)} in {label(face)}")
            parents = {t: [s for s in vertices if s != t
                           and all(rates[s][i] > 0 for i in t-s)
                           and all(rates[t][i] < 0 for i in s-t)] for t in vertices}
            try:
                order = list(TopologicalSorter(parents).static_order())
            except CycleError as error:
                raise ValueError(f"Cyclic union-face invasion graph at {step}") from error
            report.update(method="acyclic union face and target Lyapunov function", vl=target_vl,
                          graph_vertices=len(order), graph_edges=sum(map(len, parents.values())),
                          topological_order=list(map(label, order)))
        reports.append(report)
    changing = set.union(set(), *(species - s for s in cycle))
    require(len(set(invaders)) == len(invaders) and set(invaders) == changing,
            "The characteristic matrix is not simple after deleting resident columns")
    return reports


def check_witness(record, check_avoidance=True):
    """Check a complete counterexample, including its attraction certificate."""
    matrix = record["A"]
    growth = record["r"]
    interior = record["z"]
    n = len(matrix)
    require(n == 6 and len(interior) == n and len(growth) == n, "Expected six species")
    require(all(isinstance(v, (str, int, Fraction)) for v in (*interior, *record["q"])),
            "Supply rational equilibrium and characteristic weights")
    z = list(map(Fraction, interior))
    require(min(z) > 0, "Interior equilibrium is not positive")
    require(all(Fraction(r) + sum(Fraction(a)*x for a, x in zip(row, z)) == 0
                for row, r in zip(matrix, growth)), "Listed equilibrium does not solve r+Az=0")
    weights = {int(s): v for s, v in record.get("weights", {}).items()}
    faces = check_faces(matrix, growth, record["cycle"], weights)
    invaders = [step["invader"]-1 for step in faces]
    q = list(map(Fraction, record["q"]))
    require(len(q) == len(invaders) and min(q) > 0, "Invalid characteristic weights")
    margins = []
    characteristic = []
    exact_matrix = [list(map(Fraction, row)) for row in matrix]
    exact_growth = list(map(Fraction, growth))
    for face in faces:
        s = _old["support"](face["source"])
        _, rates = equilibrium(exact_matrix, exact_growth, s)
        row = [rates[i] for i in invaders]
        margin = -sum(a*b for a, b in zip(row, q))
        require(margin > 0, f"Characteristic inequality fails at {face['source']}")
        characteristic.append(list(map(str, row)))
        margins.append(str(margin))
    pattern = "/".join("".join("+" if a > 0 else "-" if a < 0 else "0" for a in row)
                       for row in exact_matrix)
    if check_avoidance:
        # Section 6 motifs have five labels; the seed and fast relays have six.
        # Their zero entries permit extra interactions in the host.
        def prior_embedding(source):
            rows = source.split("/")
            edges = [(i, j, mark) for i, row in enumerate(rows)
                     for j, mark in enumerate(row) if i != j and mark != "0"]
            host = pattern.split("/")
            return any(all(host[p[i]][p[j]] == mark for i, j, mark in edges)
                       for p in permutations(range(n), len(rows)))

        seed = "/".join("".join("+" if a > 0 else "-" if a < 0 else "0" for a in row)
                        for row in _old["A"])
        relays = json.loads(Path(__file__).with_name("relay-patterns.json").read_text("utf-8"))
        require(all(not prior_embedding(source) for source in [*_old["MOTIFS"], seed, *relays.values()]),
                "A previously listed motif embeds")
    return {"sample": str(record.get("sample", "unnamed")), "pattern": pattern,
            "off_diagonal_edges": sum(bool(a) for i, row in enumerate(exact_matrix)
                                      for j, a in enumerate(row) if i != j),
            "faces": faces, "characteristic": characteristic, "negative_Cq_margins": margins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", nargs="*", type=Path,
                        help="JSON arrays of exact witnesses. Defaults to the bundled records.")
    parser.add_argument("--details", action="store_true", help="Print exact face and attraction data.")
    args = parser.parse_args()
    manifests = args.manifest or sorted(Path(__file__).parent.glob("witnesses-*.json"))
    require(manifests, "No witness manifests found")
    for manifest in manifests:
        records = json.loads(manifest.read_text(encoding="utf-8"))
        require(isinstance(records, list) and records, "Empty witness manifest")
        for row in records:
            report = check_witness(row)
            if args.details:
                print(json.dumps(report, indent=2))
            else:
                print(f"{manifest.name} {report['sample']}: {report['off_diagonal_edges']} arcs, "
                      f"{len(report['faces'])} certified connections, all attraction margins positive.")
