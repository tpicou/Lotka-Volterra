"""One exact realization of the two-loop test case (standard-library Python).

Establishes the hypotheses of the acyclic invasion-graph permanence criterion
for this realization and checks the obstruction to a universal first invader.
"""
from graphlib import TopologicalSorter
from pathlib import Path
import runpy


def check():
    prior = runpy.run_path(str(Path(__file__).resolve().parents[1] / "lotka-volterra" / "verify.py"))
    matrix = [[-1, 0, 0, 0, 0, 5], [0, -1, 0, 0, 0, 4], [0, 0, -1, 0, 2, 0],
              [0, -3, 0, -1, 0, 0], [-5, 0, 0, 0, -1, 0], [0, 0, 3, 5, 0, -1]]
    growth = [-sum(row) for row in matrix]  # positive equilibrium (1,...,1)
    prior["cycles"](matrix)
    vertices = range(6)
    rates = {}
    for support in prior["subsets"](vertices):
        if len(support) == 6:
            continue
        point, rate = prior["equilibrium"](matrix, growth, support)
        if all(point[j] > 0 for j in support):
            missing = set(vertices) - support
            assert all(rate[j] != 0 for j in missing)
            assert any(rate[j] > 0 for j in missing)
            rates[support] = rate
    # The equilibrium graph is an overgraph, since a support carrying an
    # ergodic measure has this same mean equilibrium and these same rates.
    predecessors = {t: [s for s in rates if s != t
                         and all(rates[s][j] > 0 for j in t - s)
                         and all(rates[t][j] < 0 for j in s - t)] for t in rates}
    order = list(TopologicalSorter(predecessors).static_order())
    assert len(order) == 18 and sum(map(len, predecessors.values())) == 44
    assert all(any(j not in s and rate[j] < 0 for s, rate in rates.items()) for j in vertices)
    assert rates[prior["support"]("2356")][3] == rates[prior["support"]("146")][4] == -299
    # A nonnegative linear combination of three growth vectors rules out a
    # single positive weight vector having positive dot product at every face.
    dual = [299 * rates[frozenset()][j] + 4 * rates[prior["support"]("2356")][j]
            + 6 * rates[prior["support"]("146")][j] for j in vertices]
    assert dual == [-692, -603, -305, 0, 0, -2093]
    print("18 feasible boundary equilibria, 44 invasion edges, no zero rates.")
    print("Topological ordering:", ", ".join(prior["label"](s) for s in order))
    print("Every boundary equilibrium is invadable; each species fails to invade somewhere.")
    print("No common positive average-Lyapunov weight vector exists:", dual)


if __name__ == "__main__":
    check()
