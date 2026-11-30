"""Check signed minor witnesses that a boundary itinerary is infeasible."""
import csv
from functools import lru_cache
from pathlib import Path

from growth_comparisons import product
from invasion_query import polynomials,setup
from portfolio_repulsion import nonnegative_terms


class ItineraryMinors:
    """Each row expresses a required inequality in the positive equilibrium z."""

    def __init__(self, pattern):
        entries,self.gains = setup(pattern)
        self.n = len(entries)
        self.bits = self.n.bit_length()
        self.forms = {}
        for (support,i),terms in polynomials(entries).items():
            for strict in (0,1):
                key = (self.n*support+i)*2+strict
                row = [{} for _ in range(self.n)]
                for (m,j),c in terms.items():
                    packed = sum(1 << (self.bits*k) for k in range(self.gains) if m >> k & 1)
                    row[j][packed] = c if strict else -c
                self.forms[key] = row
        for i in range(self.n):
            self.forms[-1-i] = [{0:1} if j==i else {} for j in range(self.n)]
        self.proofs = []

    def add(self, rows, columns, orientation):
        if (not rows or tuple(sorted(set(rows))) != rows or any(r not in self.forms for r in rows)
                or tuple(sorted(set(columns))) != columns or any(j not in range(self.n) for j in columns)
                or len(columns) != len(rows)-1 or orientation not in (1,-1)):
            raise ValueError("Malformed minor certificate")

        @lru_cache(None)
        def determinant(ks,js):
            if not ks:
                return {0:1}
            if len(ks)==1:
                return self.forms[ks[0]][js[0]]
            result = {}
            for t,j in enumerate(js):
                entry = self.forms[ks[0]][j]
                if not entry:
                    continue
                cofactor = determinant(ks[1:],js[:t]+js[t+1:])
                for m,c in product(entry,cofactor).items():
                    result[m] = result.get(m,0) + (-1)**t*c
            return {m:c for m,c in result.items() if c}

        def nonnegative(ks,js,sign):
            poly = {m:sign*c for m,c in determinant(ks,js).items()}
            terms = nonnegative_terms(poly,self.bits,self.gains)
            if terms is None:
                raise ValueError("A signed-minor coefficient test failed")
            return bool(terms)

        strict = False
        for k,r in enumerate(rows):
            nonzero = nonnegative(rows[:k]+rows[k+1:],columns,orientation*(-1)**(k+len(columns)))
            if nonzero and (r<0 or r%2==1):
                strict = True
        for j in range(self.n):
            if j not in columns and nonnegative(rows,columns+(j,),-orientation):
                strict = True
        if not strict:
            raise ValueError("The weighted inequalities give no strict contradiction")
        self.proofs.append(tuple((r//(2*self.n),r//2%self.n,r%2)
                                 for r in rows if r >= 0))

    def inconsistent(self, high, low):
        return any(all((high if sign else low)[i] >> support & 1 for support,i,sign in required)
                   for required in self.proofs)


@lru_cache(maxsize=1)
def read_bases():
    grouped = {}
    with Path(__file__).with_name("growth-minors.tsv").open() as stream:
        for row in csv.DictReader(stream,delimiter="\t"):
            rows = tuple(int(v) for v in row["rows"].split(","))
            cols = tuple(int(v) for v in row["columns"].split(",") if v)
            grouped.setdefault(row["pattern"],[]).append((rows,cols,int(row["orientation"])))
    return grouped


def certified_bases(pattern):
    bases = read_bases().get(pattern,())
    if not bases:
        return None
    checker = ItineraryMinors(pattern)
    for rows,cols,orientation in bases:
        checker.add(rows,cols,orientation)
    return checker
