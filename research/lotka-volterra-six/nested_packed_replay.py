"""Independent standard-library replay using packed, carry-checked exponent vectors."""
from pathlib import Path
from collections import defaultdict
import hashlib,json,time,gc
HERE=Path(__file__).resolve().parent
NAMES=('c','delta','g','f','B','u','q','nu','w','kappa','l0')
N=len(NAMES);WIDTH=8;MASK=255
EXPECTED={'high':(1503261,'bbecbfab6445f21e52abcff7c537c4f191499a9a2148bd503cbfa81c8df505df'),'low':(3546373,'092ac6f4a788341153d25685c985be759d7b205bd9109087688df4cd716205eb')}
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
def construct(regime):
 c,delta,g,f,B,u,q,nu,w,kappa,l0=variables()
 A=1+B*u;L=1+q;M=A+q;J=M+A*nu;T=A*(M+L*w);Dt=B*J;Dnum=(c+delta)*Dt+T;D=B*Dt*c
 Z=B*T+Dnum*(A+w);HH=Z+g*D+f*T*B*c
 PE=c*f*M*A*Dt*D+J*c*g*B*Dt*D+(M*Dt+J*Dnum)*A*(D+HH)
 GD=A*M+B*J;I0=Dnum*(A*u*q-J)-A*Dt*L
 if regime=='low':E=1+kappa;ln=E*l0+1;Q=A*kappa
 elif regime=='high':E=Poly.constant(1);ln=l0;Q=A*(1+kappa)
 else:raise ValueError('regime')
 H=D*E+HH*ln
 GB=D*E+ln*Z+Q*(1+w)*B*J*c
 GC=A*H*(Dt+Dnum)+c*f*D*Dt*A*E+c*g*B*D*Dt*E+c*HH*Q*Dt
 ID=I0*H-c*(f-g)*A*Dt*L*D*E-c*HH*Q*(A*u+J)*Dt
 UE=(ln-E)*(f*Dnum*A-g*B*Dt)*D+Q*Dt*((f*c+1)*D+HH)
 return PE*GD*GB*GC-UE*w*nu*ID*A**2*D
def self_check():
 import sys,random
 sys.path.insert(0,str(HERE))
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
def verify():
 checks=self_check();results=[]
 for regime,(expected_count,expected_hash) in EXPECTED.items():
  start=time.time();p=construct(regime);require(len(p.terms)==expected_count,'term count')
  sha=hashlib.sha256();sha.update(b'[');boundary=0;positive=0
  for index,m in enumerate(sorted(p.terms)):
   c=p.terms[m];require(c>0,'positive coefficient');positive+=1;powers=decode(m)
   if powers[9]==0:boundary+=1
   if index:sha.update(b',')
   sha.update(('['+json.dumps(powers,separators=(',',':'))+','+str(c)+']').encode('ascii'))
  sha.update(b']');digest=sha.hexdigest();require(digest==expected_hash,'coefficient hash matches SymPy');require(boundary>0,'strict kappa zero boundary')
  result={'regime':regime,'positive_coefficients':positive,'sha256':digest,'terms_surviving_kappa_zero':boundary,'maximum_degrees':p.degrees,'seconds':round(time.time()-start,3)}
  print(json.dumps(result),flush=True);results.append(result);del p;gc.collect()
 return results
if __name__=='__main__':verify()

