"""Small exact integer polynomial ring for an independent arithmetic replay."""
from collections import defaultdict
import hashlib
import json


class Ring:
    def __init__(self,names):
        self.names=tuple(names)
        self.zero=(0,)*len(self.names)

    def __call__(self,value):
        if isinstance(value,Poly):
            if value.ring is not self: raise ValueError('Different rings')
            return value
        if type(value) is not int: raise TypeError('Only integer constants')
        return Poly(self,{} if not value else {self.zero:value})

    def variable(self,name):
        exponent=list(self.zero)
        exponent[self.names.index(name)]=1
        return Poly(self,{tuple(exponent):1})


class Poly:
    def __init__(self,ring,terms):
        self.ring=ring
        self.terms={m:c for m,c in terms.items() if c}

    def __add__(self,other):
        other=self.ring(other)
        result=defaultdict(int,self.terms)
        for m,c in other.terms.items(): result[m]+=c
        return Poly(self.ring,result)
    __radd__=__add__

    def __neg__(self): return Poly(self.ring,{m:-c for m,c in self.terms.items()})
    def __sub__(self,other): return self+-self.ring(other)
    def __rsub__(self,other): return self.ring(other)+-self

    def __mul__(self,other):
        other=self.ring(other)
        result=defaultdict(int)
        for left,a in self.terms.items():
            for right,b in other.terms.items():
                result[tuple(x+y for x,y in zip(left,right))]+=a*b
        return Poly(self.ring,result)
    __rmul__=__mul__

    def __pow__(self,n):
        if type(n) is not int or n<0: raise ValueError('Expected a nonnegative integer exponent')
        result=self.ring(1)
        factor=self
        while n:
            if n&1: result=result*factor
            n//=2
            if n: factor=factor*factor
        return result

    def by_degree(self,name):
        index=self.ring.names.index(name)
        groups=defaultdict(dict)
        for powers,coefficient in self.terms.items():
            degree=powers[index]
            reduced=list(powers);reduced[index]=0
            groups[degree][tuple(reduced)]=coefficient
        return {degree:Poly(self.ring,terms) for degree,terms in groups.items()}

    def substitute(self,name,value):
        return sum((coefficient*value**degree for degree,coefficient in self.by_degree(name).items()),self.ring(0))

    def fingerprint(self):
        payload=json.dumps({'variables':self.ring.names,'terms':sorted(self.terms.items())},separators=(',',':'))
        return hashlib.sha256(payload.encode('ascii')).hexdigest()

    def evaluate(self,values):
        return sum(c*__import__('math').prod(values[name]**degree for name,degree in zip(self.ring.names,m))
                   for m,c in self.terms.items())
