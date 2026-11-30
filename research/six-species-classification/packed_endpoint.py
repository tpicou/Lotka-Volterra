"""Exact sparse integer arithmetic with carry-checked packed exponent vectors."""
from collections import defaultdict
NAMES=("c","delta","g","f","B","u","q","nu","omega","l0","kappa")
N=len(NAMES);WIDTH=8;MASK=255

def require(b,m):
 if not b:raise ValueError(m)

class Poly:
 def __init__(self,d,degrees=None):
  self.terms={m:c for m,c in d.items() if c}
  self.degrees=degrees if degrees is not None else tuple(max((m>>(WIDTH*(N-1-i)))&MASK for m in self.terms) if self.terms else 0 for i in range(N))
 @staticmethod
 def constant(x):
  if isinstance(x,Poly):return x
  require(type(x) is int,'integer constant')
  return Poly({0:x},(0,)*N)
 def __add__(self,o):
  o=Poly.constant(o);d=self.terms.copy()
  for m,c in o.terms.items():d[m]=d.get(m,0)+c
  return Poly(d,tuple(max(a,b) for a,b in zip(self.degrees,o.degrees)))
 __radd__=__add__
 def __neg__(self):return Poly({m:-c for m,c in self.terms.items()},self.degrees)
 def __sub__(self,o):return self+-Poly.constant(o)
 def __rsub__(self,o):return Poly.constant(o)+-self
 def __mul__(self,o):
  o=Poly.constant(o);degree=tuple(a+b for a,b in zip(self.degrees,o.degrees))
  require(all(x<1<<WIDTH for x in degree),'exponent addition would carry')
  d=defaultdict(int)
  for m,a in self.terms.items():
   for n,b in o.terms.items():d[m+n]+=a*b
  return Poly(d,degree)
 __rmul__=__mul__
 def __pow__(self,n):
  require(type(n) is int and n>=0,'power')
  result=Poly.constant(1);factor=self
  while n:
   if n&1:result=result*factor
   n//=2
   if n:factor=factor*factor
  return result

def variables():return [Poly({1<<(WIDTH*(N-1-i)):1}) for i in range(N)]

def decode(m):return [(m>>(WIDTH*(N-1-i)))&MASK for i in range(N)]

def self_check():
 import sys,random
 from exact_polynomials import Ring
 rng=random.Random(314159);ring=Ring(NAMES);xs=[ring.variable(n) for n in NAMES];ys=variables()
 for trial in range(12):
  coeff=[rng.randrange(-5,6) for _ in range(N)]
  old=sum((a*x for a,x in zip(coeff,xs)),ring(0));new=sum((a*x for a,x in zip(coeff,ys)),Poly.constant(0))
  pold=(old+2)**3-(old-3)**2;pnew=(new+2)**3-(new-3)**2
  require(pold.terms=={tuple(decode(m)):c for m,c in pnew.terms.items()},'independent ring self-check')
 try: Poly({(255<<(WIDTH*(N-1))):1})*ys[0]
 except ValueError:pass
 else:raise ValueError('carry boundary rejection')
 return 13

