"""Verify terminal boundary components and negative mean growth with exact arithmetic."""
import csv
import json
from fractions import Fraction
from pathlib import Path

from witness_faces import block, determinant, equilibrium, hurwitz_minors

HERE = Path(__file__).resolve().parent


def vertices(s, n):
    return [i for i in range(n) if s >> i & 1]


def reachability(edges, allowed):
    paths = {s: {s} | (edges[s] & allowed) for s in allowed}
    for k in sorted(allowed):
        for s in allowed:
            if k in paths[s]:
                paths[s].update(paths[k])
    return paths


def verify(record, pattern):
    a = [list(map(Fraction, row)) for row in record["A"]]
    r, z, p = (list(map(Fraction, record[k])) for k in ("r", "z", "q"))
    n = len(a)
    full = (1 << n) - 1
    if n != 6 or any(len(row) != n for row in a) or any(len(v) != n for v in (r,z,p)):
        raise ValueError("Expected six species")
    signs = "/".join("".join("+" if t > 0 else "-" if t < 0 else "0" for t in row) for row in a)
    if signs != pattern or any(a[i][i] >= 0 for i in range(n)):
        raise ValueError("Incorrect signed pattern")
    if min(z) <= 0 or min(p) <= 0 or any(r[i]+sum(b*c for b,c in zip(row,z)) for i,row in enumerate(a)):
        raise ValueError("Invalid interior equilibrium or weights")
    minus = [[-x for x in row] for row in a]
    rates = {}
    for s in range(full+1):
        resident = vertices(s, n)
        if determinant(block(minus,resident)) <= 0:
            raise ValueError(("nonpositive principal minor", s))
        x, g = equilibrium(a, r, resident)
        formal = [x[i] if s >> i & 1 else g[i] for i in range(n)]
        if any(v == 0 for v in formal):
            raise ValueError(("degenerate formal face or invasion rate", s))
        if s < full and all(x[i] > 0 for i in resident):
            rates[s] = g
    edges = {
        s: {t for t, h in rates.items()
            if t & ~s and (t | s) != full
            and all(g[i] > 0 for i in vertices(t & ~s,n))
            and all(h[i] < 0 for i in vertices(s & ~t,n))}
        for s,g in rates.items()
    }
    for i in range(n):
        paths = reachability(edges, {s for s in rates if not s >> i & 1})
        if any(s != t and s in paths[t] for s in paths for t in paths[s]):
            raise ValueError(("cycle inside proper facet", i))
    terminal = set(record["terminal"])
    if len(terminal) < 2 or not terminal <= rates.keys():
        raise ValueError("Invalid proposed terminal component")
    paths = reachability(edges,terminal)
    if any(paths[s] != terminal or not edges[s] <= terminal for s in terminal):
        raise ValueError("Component is disconnected or has a possible boundary exit")
    margins = {s: -sum(b*c for b,c in zip(p,rates[s])) for s in sorted(terminal)}
    if min(margins.values()) <= 0:
        raise ValueError("Weighted mean growth is not strictly negative")
    if record["name"] == "B1":
        resident = vertices(58, n)
        point, _ = equilibrium(a, r, resident)
        jacobian = [[2168 * point[i] * a[i][j] for j in resident] for i in resident]
        if hurwitz_minors(jacobian)[1] != -24167331584379:
            raise ValueError("Incorrect second Hurwitz determinant on resident support 2456")
    return {"feasible": sorted(rates), "terminal": sorted(terminal),
            "margins": {s:str(v) for s,v in margins.items()}}


def main():
    with (HERE/"terminal-obstructions.tsv").open() as f:
        seeds = {row["name"]: row["pattern"] for row in csv.DictReader(f,delimiter="\t")}
    records = json.loads((HERE/"terminal-witnesses.json").read_text())
    if len(records) != len(seeds) or {r["name"] for r in records} != seeds.keys():
        raise ValueError("Witnesses and obstruction table disagree")
    for r in records:
        report = verify(r,seeds[r["name"]])
        print(f'{r["name"]}: {len(report["feasible"])} feasible boundary supports, '
              f'{len(report["terminal"])} terminal supports, strict margins {report["margins"]}')


if __name__ == "__main__":
    main()
