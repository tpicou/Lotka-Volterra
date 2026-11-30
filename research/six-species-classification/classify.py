"""Classify a six-species sign matrix wherever the companion note proves a verdict.

Usage: python classify.py -- '-+0000/0-0000/00-000/000-00/0000-0/00000-'
Rows are targets; columns are sources. All species labels in the JSON are one-based.
"""
import argparse
import csv
import gzip
import json
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
from runpy import run_path
from reciprocal_rule import reciprocal_features, support_mask
from invasion_signs import listed_patterns
from clone_quotient import clone_obstruction
from anchored_graph import canonical_masks, certifies_masks


# Reuse the exact published motif encodings and six-species witness from the first paper.
_prior = run_path(str(Path(__file__).resolve().parents[1] / "counterexample" / "verify.py"))
MOTIFS = tuple(_prior["MOTIFS"])
SIX = "/".join("".join("+" if v > 0 else "-" if v < 0 else "0" for v in row)
               for row in _prior["A"])
RELAYS = json.loads(Path(__file__).with_name("relay-patterns.json").read_text(encoding="utf-8"))
with Path(__file__).with_name("new-obstructions.tsv").open() as _stream:
    NEW_OBSTRUCTIONS = {r["name"]: r["pattern"] for r in csv.DictReader(_stream, delimiter="\t")}
with Path(__file__).with_name("new-obstructions-fast.tsv").open() as _stream:
    FAST_OBSTRUCTIONS = {r["name"]: r["pattern"] for r in csv.DictReader(_stream, delimiter="\t")}
with Path(__file__).with_name("terminal-obstructions.tsv").open() as _stream:
    TERMINAL_OBSTRUCTIONS = {r["name"]: r["pattern"] for r in csv.DictReader(_stream, delimiter="\t")}
CERTIFICATE_TABLES = tuple(Path(__file__).with_name("certificate-tables.txt").read_text().splitlines())


@lru_cache(maxsize=1)
def certified_mask_tables():
    here = Path(__file__).resolve().parent
    tables = (here / "canonical-tables.txt").read_text().splitlines()
    if not tables or tables[0] != "table":
        raise ValueError("Invalid canonical table inventory.")
    cases = {}
    for name in tables[1:]:
        opener = gzip.open if name.endswith(".gz") else open
        with opener(here / name, "rt", encoding="ascii") as stream:
            reader = csv.DictReader(stream, delimiter="\t")
            if reader.fieldnames != ["support_hex", "negative_hex"]:
                raise ValueError("Invalid canonical mask table: " + name)
            for row in reader:
                key = (int(row["support_hex"],16), int(row["negative_hex"],16))
                cases[key] = name
    return cases


@lru_cache(maxsize=1)
def positive_catalogues():
    exact = {p: "acyclic invasion graph from support signs" for p in listed_patterns()}
    templates = {}
    for name in CERTIFICATE_TABLES:
        with Path(__file__).with_name(name).open() as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                if row["mode"] == "exact":
                    if row["encoding"].startswith(("ratio", "unitratio", "wedgeratio", "shared_", "sharedall_",
                                                   "dominance")):
                        reason = "growth-rate comparison and acyclicity on the surviving supports"
                    else:
                        reason = "acyclic invasion graph from real arithmetic"
                    exact[row["pattern"]] = reason
                elif row["mode"] == "subpatterns":
                    pattern = row["pattern"]
                    size = pattern.count("/") + 1
                    reason = ("resident-prefix permanence on all signed subpatterns"
                              if row["encoding"].startswith(("hybrid","schur")) else
                              "support-ratio permanence on all signed subpatterns"
                              if row["encoding"].startswith(("ratio", "wedgeratio")) else
                              "acyclic invasion graph on all signed subpatterns")
                    digits = [pattern[k] for k in prefix_positions(size)]
                    for prefix in product(*(c if c == "0" else "0" + c for c in digits)):
                        templates.setdefault((size,prefix),[]).append((pattern,reason))
                else:
                    raise ValueError("Unknown coefficient mode in " + name)
    return exact, templates


@lru_cache(maxsize=None)
def prefix_positions(size):
    return tuple(i*(size+1)+j for i in range(2) for j in range(size) if i!=j)


def catalogued_positive(rows, block):
    exact, templates = positive_catalogues()
    size = len(block)
    for order in permutations(block):
        code = "/".join("".join(rows[i][j] for j in order) for i in order)
        if code in exact:
            return {"species": labels(block), "criterion": exact[code], "template": code}
        prefix = tuple(code[k] for k in prefix_positions(size))
        for template,reason in templates.get((size,prefix),()):
            if all(a == "0" or a == b for a, b in zip(code, template)):
                return {"species": labels(block), "criterion": reason,
                        "template": template}
    return None


def parse(pattern):
    rows = pattern.split("/")
    if len(rows) != 6 or any(len(row) != 6 for row in rows):
        raise ValueError("Provide six rows of six signs separated by slashes.")
    if any(s not in "-+0" for row in rows for s in row):
        raise ValueError("The only valid signs are -, +, and 0.")
    if any(row[i] != "-" for i, row in enumerate(rows)):
        raise ValueError("The six-species theorem requires a strictly negative diagonal.")
    return rows


def cycles(rows, vertices):
    """List simple cycles once, starting at their smallest label."""
    for length in range(2, len(vertices) + 1):
        for path in permutations(vertices, length):
            if path[0] != min(path):
                continue
            signs = [rows[j][i] for i, j in zip(path, path[1:] + path[:1])]
            if "0" not in signs:
                yield path, signs


def embedding(pattern, rows):
    required = [(i, j, sign) for i, row in enumerate(pattern.split("/"))
                for j, sign in enumerate(row) if i != j and sign != "0"]
    for order in permutations(range(len(rows)), len(pattern.split("/"))):
        if all(rows[order[i]][order[j]] == sign for i, j, sign in required):
            return order
    return None


def components(rows):
    """Strong components in topological order from autonomous sources to sinks."""
    vertices = range(len(rows))
    reach = [{j for j in vertices if i == j or rows[j][i] != "0"} for i in vertices]
    for k in vertices:
        for i in vertices:
            if k in reach[i]:
                reach[i].update(reach[k])
    pending = set(vertices)
    while pending:
        # A source has no strict predecessor among the remaining components.
        i = next(v for v in sorted(pending)
                 if all(v not in reach[u] or u in reach[v] for u in pending))
        block = sorted(j for j in pending if j in reach[i] and i in reach[j])
        yield block
        pending.difference_update(block)


def food_chain(rows, block):
    """HKS (2008), pattern (2.2): zero below the first subdiagonal, >=0 on it."""
    for order in permutations(block):
        if all(rows[order[i]][order[j]] == "0" for i in range(2, len(order))
               for j in range(i - 1)):
            if all(rows[order[i]][order[i - 1]] != "-" for i in range(1, len(order))):
                return order
    return None


def positive_path_predecessors(rows, block):
    """All distinct sources of positive simple paths to each target in the block."""
    positive = {i: set() for i in block}
    for source in block:
        def visit(i, sign, seen):
            for j in block:
                edge = rows[j][i]
                if edge == "0" or j in seen:
                    continue
                next_sign = sign if edge == "+" else -sign
                if next_sign > 0:
                    positive[j].add(source)
                visit(j, next_sign, seen | {j})
        visit(source, 1, {source})
    return positive


def labels(vertices):
    return [i + 1 for i in vertices]


def reduced_terminal(rows, remaining, prefix):
    """Certify projected sign patterns on three through five vertices."""
    if not prefix or len(remaining) not in (3, 4, 5):
        return None
    allowed = {}
    for source, target in permutations(remaining, 2):
        signs = set()
        for size in range(len(prefix) + 1):
            for internal in permutations(prefix, size):
                path = (source, *internal, target)
                edges = [rows[j][i] for i, j in zip(path, path[1:])]
                if "0" not in edges:
                    signs.add("-" if edges.count("-") % 2 else "+")
        allowed[source, target] = signs
    if len(remaining) == 3 and not any(
            all("-" in allowed[i, j] for i, j in zip(p, p[1:] + p[:1]))
            for p in permutations(remaining)):
        return "real P-matrix triple without a negative triangle"
    for size in range(2, len(remaining) + 1):
        for path in permutations(remaining, size):
            if path[0] != min(path):
                continue
            edges = [allowed[i, j] for i, j in zip(path, path[1:] + path[:1])]
            if all(edges) and (any(len(s) == 2 for s in edges) or edges.count({"-"}) != 1):
                return None
    if len(remaining)==5:
        order=sorted(remaining)
        if any(len(signs)>1 for signs in allowed.values()):
            return None
        projected=["".join("-" if i==j else next(iter(allowed[j,i]),"0") for j in order) for i in order]
        if len(list(components(projected)))!=1 or any(embedding(m,projected) for m in MOTIFS):
            return None
        return "certified five-species Schur complement"
    return "admissible reduced sign patterns on at most four species"


def matching_certificate(rows, block):
    """Check all possible positive intrinsic-growth sets on the component."""
    block = tuple(block)
    n = len(block)
    full = (1 << n) - 1
    members = [[i for i in range(n) if s & (1 << i)] for s in range(full + 1)]
    incoming = [[rows[block[i]][block[j]] for j in range(n)] for i in range(n)]
    plus = [sum(1 << j for j in range(n) if incoming[i][j] == "+") for i in range(n)]
    minus = [sum(1 << j for j in range(n) if i != j and incoming[i][j] == "-")
             for i in range(n)]
    need, unharmed, gain, terminal = [], [], [], []
    @lru_cache(maxsize=None)
    def has_path(inside,source,target,sign):
        direct=incoming[target][source]
        if direct!= "0" and (1 if direct=="+" else -1)==sign:
            return True
        return any(incoming[j][source]!="0" and has_path(inside^(1<<j),j,target,
                       sign*(1 if incoming[j][source]=="+" else -1)) for j in members[inside])
    for s in range(full + 1):
        need.append(sum(1 << i for i in members[s] if not (plus[i] & s)))
        missing = members[full ^ s]
        unharmed.append(sum(1 << i for i in missing if not (minus[i] & s)))
        # Track every positive simple path starting outside s and passing only
        # through residents until its last edge. Each candidate is a distinct target.
        reached = set()
        for start in missing:
            def walk(i, sign, seen):
                for j in range(n):
                    edge = incoming[j][i]
                    if j == start or j in seen or edge == "0":
                        continue
                    next_sign = sign if edge == "+" else -sign
                    if s & (1 << j):
                        walk(j, next_sign, seen | {j})
                    elif next_sign > 0:
                        reached.add(j)
            walk(start, 1, set())
        gain.append(sum(1 << i for i in missing if i not in reached))
        rem = {block[i] for i in missing}
        prefix = {block[i] for i in members[s]}
        terminal.append(len(rem) <= 2 or bool(reduced_terminal(rows, rem, prefix)))

    for growers in range(1, full + 1):
        if need[full] & ~growers:
            continue
        contexts = [set() for _ in block]
        for s in range(full):
            if need[s] & ~growers:
                continue
            unknown = full & ~(s | gain[s] | (growers & unharmed[s]))
            for i in members[unknown]:
                contexts[i].add(s | (1 << i))

        @lru_cache(maxsize=None)
        def excludes(s,i):
            # A feasible T containing i forces a strict positive rate at S
            # when each contribution to lambda_i(S)-lambda_i(T) is nonnegative.
            bad=set()
            for t in range(1,full+1):
                if not t & (1<<i):
                    continue
                h=s&t
                if all(not has_path(h,k,i,1) for k in members[(t&~s)&~(1<<i)]) and all(
                        not has_path(h,k,i,-1) for k in members[s&~t]):
                    bad.add(t)
            return bad

        def simultaneous(choices,prefix):
            certain={0,full}|{1<<i for i in members[growers]}
            nonpositive={s: sum(1<<i for i in members[full^s]
                                if not (growers&(1<<i) or plus[i]&s)) for s in range(full)}
            def search(remaining,selected,forbidden,active):
                if not remaining:
                    return True
                options={i:{ctx^(1<<i) for ctx in contexts[i] if ctx&prefix==prefix}-forbidden
                         for i in remaining}
                i=min(remaining,key=lambda v:len(options[v]))
                for s in options[i]:
                    rejected=excludes(s,i)
                    if selected&rejected:
                        continue
                    old=nonpositive[s]
                    nonpositive[s]|=1<<i
                    incompatible=any(t!=s and not ((s&~t)&~nonpositive[t]) and
                                     not ((t&~s)&~nonpositive[s]) for t in active)
                    found=not incompatible and search(remaining-{i},selected|{s},
                                                       forbidden|rejected,active|{s})
                    nonpositive[s]=old
                    if found:
                        return True
                return False
            return search(set(choices),certain,set(),set())
        @lru_cache(maxsize=None)
        def finish(prefix):
            if terminal[prefix]:
                return True
            choices = []
            candidate_species = []
            for i in members[full ^ prefix]:
                if finish(prefix | (1 << i)):
                    possible = {t for t in contexts[i] if t & prefix == prefix}
                    if not possible:
                        return True
                    choices.append(possible)
                    candidate_species.append(i)
            # Every jointly failed step needs a different saturated submodel.
            # Hall's condition tests whether such an assignment is possible.
            hall = any(len(set().union(*(choices[i] for i in members[subset]))) < len(members[subset])
                       for subset in range(1, 1 << len(choices)))
            return hall or not simultaneous(candidate_species,prefix)

        if not finish(0):
            return False
    return True


def positive_block(rows, block):
    species = labels(block)
    if len(block) <= 3:
        return {"species": species, "criterion": "HKS dimension at most three"}
    if len(block) == 4:
        return {"species": species, "criterion": "four-species sequential certificate"}
    if not any(len(path) >= 3 for path, _ in cycles(rows, block)):
        return {"species": species, "criterion": "qualitative diagonal Lyapunov stability"}
    order = food_chain(rows, block)
    if order is not None:
        return {"species": species, "criterion": "HKS generalized food chain",
                "order": labels(order)}
    predecessors = positive_path_predecessors(rows, block)
    @lru_cache(maxsize=None)
    def peel(remaining):
        if len(remaining) <= 2:
            return (), remaining, "terminal pair"
        terminal = reduced_terminal(rows, remaining, set(block) - remaining)
        if terminal:
            return (), remaining, terminal
        for i in sorted(remaining):
            if predecessors[i] & remaining:
                continue
            certificate = peel(remaining - {i})
            if certificate:
                prefix, residual, reason = certificate
                return (i, *prefix), residual, reason
        return None

    certificate = peel(frozenset(block))
    if certificate:
        prefix, residual, reason = certificate
        return {"species": species, "criterion": "sequential invasion by path signs",
                "prefix": labels(prefix), "terminal_species": labels(sorted(residual)),
                "terminal_criterion": reason}
    if matching_certificate(rows, block):
        return {"species": species, "criterion": "growth signs and saturated-support matching"}
    recorded = catalogued_positive(rows, block)
    if recorded:
        return recorded
    if len(block) == 6:
        signs = ["".join(rows[i][j] for j in block) for i in block]
        unsigned, negative = canonical_masks(signs)
        table = certified_mask_tables().get((unsigned, negative))
        if table:
            if table == "endpoint-growth.tsv":
                reason = "return-point growth constraints on actual boundary connections"
            elif table == "filtered-comparison.tsv":
                reason = "shared abundance orders rule out cycles before return-point comparisons"
            elif table == "filtered-condensed.tsv":
                reason = "infeasible roots and species elimination on the remaining boundary components"
            elif table == "condensed-growth.tsv":
                reason = "species elimination and growth inequalities on every active boundary support"
            elif table == "grouped-discriminants.tsv":
                reason = "positive principal minors force positive mean growth in every boundary mixture"
            elif table == "return-radicals.tsv":
                reason = "protected zero-growth identities and square-root bounds on return cycles"
            elif table == "size-biased-endpoints.tsv":
                reason = "resident-weighted means exclude a necessary edge of every boundary cycle"
            elif table in ("priced-moments.tsv", "priced-refinements.tsv"):
                reason = "common optimal price at ordinary and resident-weighted boundary means"
            elif table == "forced-communities.tsv":
                reason = "feasible intermediate communities constrain the common optimizing price"
            elif table == "eleven-mixtures.tsv":
                reason = "exact four- and five-support inequalities and priced boundary-mixture exclusions"
            elif table == "extended-mixtures.tsv":
                reason = "exact extended-support inequalities, incompatible faces and priced boundary mixtures"
            elif table == "b01-mixtures.tsv":
                reason = "B01 rooted boundary-mixture exclusions"
            elif table == "driver-mixtures.tsv":
                reason = "absorbing growth-row comparison and rooted boundary replay"
            elif table == "frontier-mixtures.tsv":
                reason = "complete rooted boundary-mixture exclusion"
            elif table == "cube-mixtures.tsv":
                reason = "complete boundary-mixture exclusion in an optional-arc cube"
            elif table == "minimal-mixtures.tsv":
                reason = "complete boundary-mixture exclusion on a deletion-minimal class"
            elif table == "nested-mixtures.tsv":
                reason = "nested-community population comparisons and complete exact boundary-mixture certificates"
            elif table == "twelve-mixtures.tsv":
                reason = "four- and five-support coefficient comparisons, incompatible feasible faces and exact boundary certificates"
            elif table == "optimal-size-cuts.tsv":
                reason = "optimal resident-weighted mixtures excluded by fixed-support certificates"
            elif table == "optimal-size-biased.tsv":
                reason = "resident-weighted means exclude an optimizing boundary mixture"
            elif table == "optimal-mixtures.tsv":
                reason = "a linear objective rules out every optimal saturated mixture"
            elif table == "size-biased.tsv":
                reason = "resident-weighted boundary abundances exclude a saturated mixture"
            elif table == "weighted-returns.tsv":
                reason = "weighted abundance and growth equations at a boundary return"
            elif table == "ordered-mixtures.tsv":
                reason = "shared orders of abundance and interaction inputs rule out a boundary mixture"
            elif table == "compare-growth.tsv":
                reason = "signed abundance and growth comparisons at boundary returns"
            elif table == "covariance-growth.tsv":
                reason = "covariance constraints on boundary growth mixtures"
            elif table == "resource-rank.tsv":
                reason = "resource-rank permanence certificate"
            elif table == "coordinate-deficits.tsv":
                reason = "positive weighted coordinate deficit on every boundary support"
            elif table.startswith("portfolio-"):
                reason = "support exclusions and positive growth weights on boundary components"
            elif table == "row-dual.tsv.gz":
                reason = "conditional comparisons of per-capita growth on boundary components"
            else:
                reason = "acyclic invasion graph from integer multipliers"
            return {"species": species, "criterion": reason,
                    "table": table, "support_hex": format(unsigned,"x"), "negative_hex": format(negative,"x")}
        if certifies_masks(6, unsigned, negative):
            return {"species": species, "criterion": "acyclic invasion graph from simultaneous anchor signs"}
    return {"species": species, "criterion": "unresolved"}


@lru_cache(maxsize=1)
def minimal_rule_tables():
    here = Path(__file__).resolve().parent
    with (here / "minimal-unresolved-6.tsv").open(encoding="ascii", newline="") as stream:
        minima = [r["pattern"] for r in csv.DictReader(stream, delimiter="\t")]
    with (here / "positive-superpattern-exceptions.tsv").open(encoding="ascii", newline="") as stream:
        exceptions = {(int(r["support_hex"], 16), int(r["negative_hex"], 16))
                      for r in csv.DictReader(stream, delimiter="\t")}
    return minima, exceptions


def structural_obstruction(rows):
    """Find a five-species seed directly or through one relay, or one of eight six-species seeds."""
    for index, motif in enumerate(MOTIFS, start=1):
        arcs = [(i, j, sign) for i, row in enumerate(motif.split("/"))
                for j, sign in enumerate(row) if i != j and sign != "0"]
        for order in permutations(range(6)):
            relay = order[5]
            missing = [(order[i], order[j], sign) for i, j, sign in arcs
                       if rows[order[i]][order[j]] != sign]
            witness = {"motif": f"M{index}", "embedding": labels(order[:5])}
            if not missing:
                return {"criterion": "five-species obstruction", **witness}
            common_source = all(j == missing[0][1] for _, j, _ in missing)
            common_target = all(i == missing[0][0] for i, _, _ in missing)
            if not (common_source or common_target):
                continue
            def routed(i, j, sign):
                first, second = rows[relay][j], rows[i][relay]
                return first != "0" and second != "0" and (first == second) == (sign == "+")
            if all(routed(i, j, sign) for i, j, sign in missing):
                return {"criterion": "five-species obstruction through a common relay",
                        **witness, "relay": relay + 1,
                        "routed_arcs": [[j + 1, i + 1] for i, j, _ in missing]}
    for name, pattern in {**NEW_OBSTRUCTIONS, **FAST_OBSTRUCTIONS, **TERMINAL_OBSTRUCTIONS}.items():
        order = embedding(pattern, rows)
        if order is not None:
            return {"criterion": "six-species obstruction", "motif": name, "embedding": labels(order)}
    return None


def classify(pattern, *, minimal_rule=False):
    rows = parse(pattern)
    for path, signs in cycles(rows, range(6)):
        if signs.count("-") != 1:
            return {"verdict": "not qualitatively permanent", "criterion": "HKS cycle violation",
                    "cycle": labels(path), "edge_signs": "".join(signs)}
    if minimal_rule:
        obstruction = structural_obstruction(rows)
        if obstruction is not None:
            return {"verdict": "not qualitatively permanent", **obstruction}
        if not reciprocal_features(support_mask(rows))[2]:
            return {"verdict": "qualitatively permanent",
                    "criterion": "avoids the obstructions and a reciprocal path disjoint from a reciprocal pair"}
        minima, exceptions = minimal_rule_tables()
        if exceptions and canonical_masks(rows) in exceptions:
            return {"verdict": "qualitatively permanent", "criterion": "certified positive exception"}
        for motif in minima:
            order = embedding(motif, rows)
            if order is not None:
                return {"verdict": "unresolved", "criterion": "contains a minimal undecided pattern",
                        "pattern": motif, "embedding": labels(order)}
        return {"verdict": "qualitatively permanent", "criterion": "avoids all listed obstructions and open minima"}
    obstructions = list(zip(("M1", "M2", "M3", "M4", "W6"), (*MOTIFS, SIX)))
    for name, motif in [*obstructions, *RELAYS.items(), *NEW_OBSTRUCTIONS.items(),
                        *FAST_OBSTRUCTIONS.items(), *TERMINAL_OBSTRUCTIONS.items()]:
        order = embedding(motif, rows)
        if order is not None:
            return {"verdict": "not qualitatively permanent", "criterion": "obstruction",
                    "motif": name, "embedding": labels(order)}
    strong = list(components(rows))
    if len(strong) == 1:
        clone = clone_obstruction(rows, MOTIFS)
        if clone:
            return {"verdict": "not qualitatively permanent", "criterion": "synchronous quotient", **clone}
    blocks = [positive_block(rows, block) for block in strong]
    verdict = ("unresolved" if any(b["criterion"] == "unresolved" for b in blocks)
               else "qualitatively permanent")
    return {"verdict": verdict, "blocks": blocks}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pattern", help="six sign rows separated by slashes; precede by --")
    parser.add_argument("--minimal-rule", action="store_true", help="use the finite signed-subgraph rule and positive exceptions")
    args = parser.parse_args()
    try:
        result = classify(args.pattern, minimal_rule=args.minimal_rule)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))
