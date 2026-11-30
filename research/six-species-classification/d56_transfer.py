"""Guarded removal of the common resident in the gain-five correlated four-core."""
from pathlib import Path
from itertools import permutations
from functools import lru_cache
import sys,json,hashlib
HERE=Path(__file__).resolve().parent
PUBLIC=Path(__file__).resolve().parent
OLD=PUBLIC/'continuation/twelve-final-2026-11-27'
sys.path[:0]=[str(PUBLIC),str(OLD/'rectangle')]
from exact_polynomials import Ring
from current_four_variants import verify as verify_old_variants
KEY=(0x464198a30,0x20190020);ACTIVE=(26,37,43,60)
HIGH=((2,26),(0,60),(4,43),(1,37));LOW=((5,26),(3,37))
def require(b,m):
 if not b:raise ValueError(m)
def identities():
 ring=Ring(tuple('abcdefghijln'));a,b,c,d,e,f,g,h,i,j,l,n=[ring.variable(x) for x in ring.names]
 mat=[[-1,0,a,0,b,0],[0,-1,0,c,-d,n],[-e,0,-1,0,0,0],[0,-f,g,-1,0,-h],[-i,j,0,0,-1,0],[0,0,0,l,0,-1]]
 mat=[[ring(v) if type(v) is int else v for v in row] for row in mat];r=[-sum(row,ring(0)) for row in mat]
 def det(a):
  out=ring(0)
  for p in permutations(range(len(a))):
   t=ring((-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p))))
   for ii,jj in enumerate(p):t*=a[ii][jj]
   out+=t
  return out
 checks=[]
 def eq(a,b,name):
  require(not(a-b).terms,name);checks.append(name)
 L=1+b*i;H=1+h*l;Rn=a+b*j
 ID=(d*(i-j)-1)*H-(c+n*l)*(f-g)
 IDvN=L*ID+d*i*(Rn-L)*H;GDvN=L+e*Rn
 Lam=(d*i+e*d*j+e)*H+e*(c+n*l)*(f-g)
 fs={}
 for support in [56,57]:
  S=[i for i in range(6) if support>>i&1];A=[[-mat[i][j] for j in S] for i in S];den=det(A);X=[ring(0)]*6
  for col,species in enumerate(S):X[species]=det([[r[i] if jj==col else A[ii][jj] for jj in range(len(S))] for ii,i in enumerate(S)])
  growth=[r[i]*den+sum((mat[i][j]*X[j] for j in range(6)),ring(0)) for i in range(6)]
  for row in S:eq(growth[row],ring(0),f'resident{support}/{row}')
  fs[support]=(den,X,growth)
 eq(fs[56][0],H,'det56');eq(fs[57][0],L*H,'det57')
 eq(fs[56][1][3],H+f-g,'x3_56');eq(fs[56][1][5],H+l*(f-g),'x5_56')
 eq(fs[56][1][4],H*(1+i-j),'x4_56')
 eq(fs[56][2][0],H*(L-Rn),'weak_missing_common_resident')
 eq(fs[56][2][2],H*(1+e),'gain56');eq(fs[56][2][1],-ID,'loss56')
 eq(fs[57][1][3],L*(H+f-g),'x3_virtual57');eq(fs[57][1][5],L*(H+l*(f-g)),'x5_virtual57')
 eq(fs[57][2][2],H*GDvN,'gain_virtual57');eq(fs[57][2][1],-IDvN,'loss_virtual57')
 eq((1+e)*IDvN-GDvN*ID,(Rn-L)*Lam,'favorable_ratio')
 bracket=l*(d*j+1)-c-n*l
 eq(bracket,l*d*(j-1)+l*(d-c-n)+c*(l-1)+l,'positive_bracket')
 eq(l*Lam,l*d*i*H+e*(bracket*H+l*(c+n*l)*f+(c+n*l)*(H-l*g)),'positive_comparison')
 eq(H-l*g,1+l*(h-g),'positive_Hminus')
 return {'identities':len(checks),'labels':checks}
@lru_cache(maxsize=1)
def verify():return {'new_identities':identities(),'prior_variants_dependency':verify_old_variants()}
def excludes(key,active,record):
 if not isinstance(key,tuple) or len(key)!=2 or any(type(v) is not int for v in key) or key!=KEY:return False
 if not isinstance(active,(tuple,list)) or any(type(v) is not int for v in active) or tuple(active)!=ACTIVE:return False
 if not isinstance(record,(tuple,list)) or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope) is not int or not 0<=scope<1<<64:return False
 if any(not isinstance(z,(tuple,list)) or len(z)!=6 for z in [hi,lo]):return False
 if any(type(v) is not int or not 0<=v<1<<64 for z in [hi,lo] for v in z):return False
 if any(a&b for a,b in zip(hi,lo)):return False
 if any(not(scope>>s&1) for s in active):return False
 if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
 if any(not(hi[i]>>s&1) for i,s in HIGH):return False
 if any(not(lo[i]>>s&1) for i,s in LOW):return False
 return True
def certifies(key,active,record):
 if not excludes(key,active,record):return False
 verify();return True
if __name__=='__main__':
 out=verify();out['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
 Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))


