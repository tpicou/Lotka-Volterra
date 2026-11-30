"""Propagate bordered growth signs across principal bases and saturated equilibria."""
from invasion_query import polynomials, setup


def literal(species, support):
    return 1 << (64*species + support)


class PrincipalSigns:
    def __init__(self, pattern):
        entries, _ = setup(pattern)
        self.outputs = 0
        coefficients = []
        for forms in (polynomials(entries,True), polynomials(entries)):
            by_source = []
            for j in range(6):
                positive = negative = 0
                for (s,i), terms in forms.items():
                    bit = literal(i,s)
                    self.outputs |= bit
                    if any(k == j and c > 0 for (_,k),c in terms.items()):
                        positive |= bit
                    if any(k == j and c < 0 for (_,k),c in terms.items()):
                        negative |= bit
                both = positive | negative
                # Outputs with a possible negative term, a possible positive term,
                # and a strictly positive term. The source is unknown, >0 or <=0.
                by_source.append(((both,both,0),(negative,positive,positive),(positive,negative,0)))
            coefficients.append(by_source)
        self.bases = [
            [(literal(i, u & ~(1 << i)), coefficients[(u >> i) & 1][i]) for i in range(6)]
            for u in range(64)]
        self.faces = []
        for carrier in range(64):
            choices = []
            support = carrier
            while True:
                resident = sum(literal(i,support ^ (1 << i)) for i in range(6) if support >> i & 1)
                missing = sum(literal(i,support) for i in range(6) if (carrier ^ support) >> i & 1)
                choices.append((resident,missing))
                if support == 0:
                    break
                support = (support-1) & carrier
            self.faces.append(choices)

    def propagate(self, high, low):
        yes = sum(v << (64*i) for i,v in enumerate(high))
        no = sum(v << (64*i) for i,v in enumerate(low))
        while not yes & no:
            previous = yes,no
            for basis in self.bases:
                possible_negative = possible_positive = strict_positive = 0
                for bit,options in basis:
                    state = 1 if bit & yes else 2 if bit & no else 0
                    neg,pos,strict = options[state]
                    possible_negative |= neg
                    possible_positive |= pos
                    strict_positive |= strict
                yes |= strict_positive & ~possible_negative
                no |= self.outputs & ~possible_positive
            if yes & no:
                return None
            for choices in self.faces:
                possible = [(p,q) for p,q in choices if not (p & no or q & yes)]
                if not possible:
                    return None
                if len(possible) == 1:
                    p,q = possible[0]
                    yes |= p
                    no |= q
                    continue
                certain = [(p,q) for p,q in possible if not (p & ~yes or q & ~no)]
                if len(certain) > 1:
                    return None
                if certain:
                    for p,q in possible:
                        undecided_yes, undecided_no = p & ~yes, q & ~no
                        if (undecided_yes | undecided_no).bit_count() == 1:
                            yes |= undecided_no
                            no |= undecided_yes
            if previous == (yes,no):
                mask = (1 << 64)-1
                return ([(yes >> (64*i)) & mask for i in range(6)],
                        [(no >> (64*i)) & mask for i in range(6)])
        return None
