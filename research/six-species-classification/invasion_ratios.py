"""Exclude a residual invasion cycle using lower bounds on abundance ratios."""
import base64
import hashlib
import zlib
from itertools import combinations

from invasion_hybrid import hybrid_query


def restrict_assertions(query, certificate):
    """Replay an untrusted subset of the original conjuncts. A subset can only weaken the query."""
    digest, encoded = certificate.split(".", 1)
    bitmap = zlib.decompress(base64.b64decode(encoded, validate=True))
    original = query.splitlines()
    assertions = [line for line in original if line.startswith("(assert ")]
    serialized = "\n".join(assertions).encode()
    if hashlib.sha256(serialized).hexdigest() != digest or len(bitmap) != (len(assertions)+7)//8:
        raise ValueError("The saved core does not match the generated assertion list.")
    index = 0
    preamble = []
    kept = []
    for line in original:
        if line.startswith("(assert "):
            include = bitmap[index//8] & (1 << (index % 8))
            index += 1
            if include:
                kept.append(line)
        elif line == "(check-sat)" or not line:
            continue
        elif line.startswith(("(set-logic ", "(declare-const ", "(define-fun ", ";")):
            preamble.append(line)
        else:
            raise ValueError("Unexpected incremental command in a proof-core query")
    # Match the independently checked core: all declarations precede its
    # retained assertions. These generated queries have no push/pop scopes.
    return "\n".join([*preamble, *kept, "(check-sat)", ""])


def saturated_intervals(n):
    """Every principal P-matrix problem has exactly one saturated feasible support."""
    full = (1 << n) - 1
    clauses = [f"(assert (> a{full ^ (1 << i)}_{i} 0))" for i in range(n)]
    for face in range(1, full + 1):
        sinks = []
        support = face
        while True:
            terms = [f"(> a{support ^ (1 << i)}_{i} 0)" for i in range(n) if support >> i & 1]
            terms.extend(f"(<= a{support}_{i} 0)" for i in range(n)
                         if (face ^ support) >> i & 1)
            sink = f"sink{face}_{support}"
            clauses.append(f"(define-fun {sink} () Bool (and {' '.join(terms)}))")
            sinks.append(sink)
            if not support:
                break
            support = (support - 1) & face
        # Keep the cardinality test in Boolean logic. The running disjunction
        # avoids quadratic pairs and lets the solver propagate competing sinks.
        seen = sinks[0]
        for k, sink in enumerate(sinks[1:], 1):
            combined = f"seen{face}_{k}"
            clauses.extend((f"(assert (not (and {seen} {sink})))",
                            f"(declare-const {combined} Bool)",
                            f"(assert (= {combined} (or {seen} {sink})))"))
            seen = combined
        clauses.append(f"(assert {seen})")
    return clauses


def ratio_query(pattern, optional=False, methods="q", pairs=False):
    """Look for feasible surviving supports closed under the tested comparisons."""
    n = len(pattern.split("/"))
    full = (1 << n) - 1
    query = hybrid_query(pattern, optional, level=int("v" in methods), methods=methods)
    clauses = saturated_intervals(n)
    for s in range(full):
        clauses.append(f"(declare-const keep{s} Bool)")
        feasible = [f"(> a{s ^ (1 << i)}_{i} 0)" for i in range(n) if s >> i & 1]
        if feasible:
            clauses.append(f"(assert (=> keep{s} (and {' '.join(feasible)})))")
            clauses.append(f"(assert (=> m{s} keep{s}))")

    def disjunction(terms):
        return "(or " + " ".join(terms) + ")"

    for i in range(n):
        missing = [s for s in range(full) if not s >> i & 1]
        others = [j for j in range(n) if j != i]
        # Dependencies of size zero give ordinary successive persistence.
        choices = [()] + [(j,) for j in others]
        if pairs:
            choices.extend(combinations(others, 2))
        for dependencies in choices:
            mask = sum(1 << j for j in dependencies)
            violates = disjunction(f"keep{s}" for s in missing if s & mask == mask)
            weights = ((1, 1),) if len(dependencies) != 1 else ((1, 4), (1, 1), (4, 1))
            for p, q in weights:
                blockers = []
                for s in missing:
                    rates = [f"a{s}_{j}" for j in dependencies if not s >> j & 1]
                    right = "0"
                    if len(rates) == 1:
                        right = rates[0]
                    elif rates:
                        right = "(+ " + " ".join(rates) + ")"
                    blockers.append(f"(and keep{s} (<= (* {q} a{s}_{i}) (* {p} {right})))")
                clauses.append(f"(assert (=> {violates} {disjunction(blockers)}))")
    return query.replace("(check-sat)", "\n".join([*clauses, "(check-sat)"]))
