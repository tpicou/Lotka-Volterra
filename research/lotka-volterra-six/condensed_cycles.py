"""Exact species elimination for nonpositive mixtures on single-expanding itineraries."""
from collections import Counter
from functools import lru_cache

from growth_elimination import AnchoredElimination, GrowthElimination
from pair_cycle import PairCycle
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field


def simple_itineraries(field):
    """Hamiltonian orderings of the support set in each closure record with one gaining outsider."""
    result = set()
    for mask, high, low in parse_scope_field(field):
        supports = tuple(s for s in range(1, 63) if mask >> s & 1)
        if not supports:
            continue
        successors = {}
        for source in supports:
            positive = sum(1 << i for i in range(6) if not source >> i & 1 and high[i] >> source & 1)
            nonpositive = sum(1 << i for i in range(6) if not source >> i & 1 and low[i] >> source & 1)
            successors[source] = []
            for target in supports:
                gain = target & ~source
                if ((source | target) == 63 or gain.bit_count() != 1
                        or positive & ~gain or gain & nonpositive):
                    continue
                if any(high[i] >> target & 1 for i in range(6) if (source & ~target) >> i & 1):
                    continue
                successors[source].append(target)

        def extend(path):
            if len(path) == len(supports):
                if path[0] in successors[path[-1]]:
                    result.add(path)
                return
            for following in successors[path[-1]]:
                if following not in path:
                    extend(path+(following,))

        extend((supports[0],))
    return sorted(result)


def condensed_repels(solver, columns):
    """Each column has a positive gainer, possible losses and a union of resident supports."""
    @lru_cache(None)
    def visit(state):
        if not state:
            return True
        loss_union = 0
        for _, losses, _ in state:
            loss_union |= losses
        # A species with no loss makes the mass of every column gaining it zero.
        kept = tuple(col for col in state if loss_union >> col[0] & 1)
        if kept != state:
            return visit(kept)

        if all(losses.bit_count() <= 1 and not losses & residents for _, losses, residents in state):
            outgoing = [[] for _ in solver.indices]
            for gain, losses, _ in state:
                if losses:
                    outgoing[losses.bit_length()-1].append(gain)

            def rings_pass(path):
                for target in outgoing[path[-1]]:
                    if target == path[0]:
                        if not solver.repels(path):
                            return False
                    elif target > path[0] and target not in path and not rings_pass(path+(target,)):
                        return False
                return True

            if all(rings_pass((i,)) for i in solver.indices):
                return True

        for k, (pivot, pivot_losses, pivot_residents) in enumerate(state):
            others = state[:k]+state[k+1:]
            if any(gain == pivot for gain, _, _ in others):
                continue
            if any(losses >> pivot & 1 and pivot_losses >> gain & 1 for gain, losses, _ in others):
                continue
            # Offset a nonpositive pivot rate by adding the uniquely pivot-gaining
            # column. Its losses can only lower the other rates. The test above
            # ensures that the original gain in each retained column stays positive.
            updated = tuple(sorted(
                (gain, (losses & ~(1 << pivot)) | pivot_losses, residents | pivot_residents)
                if losses >> pivot & 1 else (gain, losses, residents)
                for gain, losses, residents in others))
            if visit(updated):
                return True
        return False

    return visit(tuple(sorted(columns)))


def single_gain_repels(solver, supports, high, low):
    """A sufficient nonpositive-mixture exclusion using certified growth signs."""
    columns = []
    for support in supports:
        candidates = [i for i in solver.indices if not support >> i & 1 and not low[i] >> support & 1]
        if len(candidates) != 1:
            return False
        gain, = candidates
        # A principal inverse block sends the outsider growths to the strictly
        # positive missing coordinates of the full equilibrium. Its P-property
        # forces some rate positive, hence the sole remaining candidate gains.
        columns.append((gain, 63 ^ support ^ (1 << gain), support))
    return bool(columns) and condensed_repels(solver, columns)


class SimpleCycleAudit:
    def __init__(self, pattern):
        self.pairs = PairCycle(pattern)
        self.signs = PrincipalSigns(pattern)
        self.growth = GrowthElimination(pattern)
        self.anchors = AnchoredElimination(pattern)

    def certificate(self, path):
        high, low = [0]*6, [0]*6
        columns = []
        for source, target in zip(path, path[1:]+path[:1]):
            gain = target & ~source
            if gain.bit_count() != 1 or (source | target) == 63:
                raise ValueError("Expected a unique gaining outsider on a proper face")
            columns.append((gain.bit_length()-1, 63 ^ source ^ gain, source))
            for i in range(6):
                if source >> i & 1:
                    # A positive resident coordinate equals the one-species
                    # invasion rate at its deletion times a positive minor ratio.
                    high[i] |= 1 << (source ^ (1 << i))
                else:
                    (high if gain >> i & 1 else low)[i] |= 1 << source
        if condensed_repels(self.pairs, columns):
            return "condensed"
        signs = self.signs.propagate(high, low)
        if signs is None:
            return "principal"
        if self.growth.inconsistent(*signs):
            return "growth"
        if self.anchors.inconsistent(sum(1 << s for s in path), *signs):
            return "anchor"
        return "open"


def scan_simple(pattern, field):
    audit = SimpleCycleAudit(pattern)
    return Counter((len(path), audit.certificate(path)) for path in simple_itineraries(field))
