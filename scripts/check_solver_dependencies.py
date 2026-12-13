"""Exercise the native solver bindings without changing research inputs."""
import importlib.metadata

import cvc5
import sympy
import z3


def main():
    solver = cvc5.Solver()
    solver.setLogic("QF_LIA")
    integer = solver.getIntegerSort()
    x = solver.mkConst(integer, "dependency_smoke_x")
    solver.assertFormula(solver.mkTerm(cvc5.Kind.GT, x, solver.mkInteger(0)))
    solver.assertFormula(solver.mkTerm(cvc5.Kind.LT, x, solver.mkInteger(0)))
    if not solver.checkSat().isUnsat():
        raise RuntimeError("cvc5 native arithmetic smoke failed")

    value = z3.Int("dependency_smoke_x")
    z3_solver = z3.Solver()
    z3_solver.add(value > 0, value < 0)
    if z3_solver.check() != z3.unsat:
        raise RuntimeError("Z3 native arithmetic smoke failed")

    symbol = sympy.Symbol("dependency_smoke_x")
    if sympy.expand((symbol + 1) ** 2) != symbol ** 2 + 2 * symbol + 1:
        raise RuntimeError("SymPy exact polynomial smoke failed")

    for package in ("cvc5", "z3-solver", "sympy"):
        print(f"{package} {importlib.metadata.version(package)}: import and smoke passed")


if __name__ == "__main__":
    main()
