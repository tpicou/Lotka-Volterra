"""Exact face57 compensation and strict selectors; see COUPLED-57.md.

This local theorem supplements coupled_extension; it supplies no whole-class
verdict without complete regenerated root coverage and solver replay.
"""
from pathlib import Path
from functools import lru_cache
from itertools import permutations
import sys,json,hashlib
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import coupled_extension as base
from exact_polynomials import Ring
FAMILIES=((22,51,57,60),(22,23,51,57,60),(51,54,57,60))
ALLOWED=(22,23,41,45,51,54,57,60)
def require(ok,label):
 if not ok:raise ValueError(label)
@lru_cache(maxsize=1)
def bindings():
 return {key:dict(profile_to_canonical=spec['profile_to_canonical'],
   families=tuple(tuple(sorted(base.mapmask(s,spec['profile_to_canonical']) for s in fam)) for fam in FAMILIES),
   allowed=tuple(base.mapmask(s,spec['profile_to_canonical']) for s in ALLOWED),
   middle57=base.mapmask(57,spec['profile_to_canonical']),
   incompatible=tuple(base.mapmask(s,spec['profile_to_canonical']) for s in (41,45)))
   for key,spec in base.bindings().items()}
@lru_cache(maxsize=1)
def verify():
 old=base.verify();checks=[]
 def eq(x,y,label):
  require(not(x-y).terms,label);checks.append(label)
 ring=Ring(('a','b','c','d','e','f','g','h','i','j','k','p','m','n','o'))
 a,b,c,d,e,f,g,h,i,j,k,p,m,n,o=[ring.variable(v) for v in ring.names]
 P=1+a*k;T=1+i*g;l=P*p-k*m;F=f+n*p
 A=[[-1,0,m,0,0,-a],[0,-1,0,0,b,c],[0,0,-1,d,0,-e],
    [0,0,-f,-1,g,-n],[0,-h,-o,-i,-1,-j],[k,0,l,0,0,-1]]
 A=[[ring(v) if type(v)is int else v for v in row]for row in A]
 r=[-sum(row,ring(0))for row in A]
 def det(mat):
  ans=ring(0)
  for pp in permutations(range(len(mat))):
   term=ring((-1)**sum(pp[ii]>pp[jj]for ii in range(len(mat))for jj in range(ii+1,len(mat))))
   for ii,jj in enumerate(pp):term*=mat[ii][jj]
   ans+=term
  return ans
 live=[0,3,4,5];M=[[-A[ii][jj]for jj in live]for ii in live]
 den=det(M);eq(den,P*T,'face57_determinant')
 X=[ring(0)for _ in range(6)]
 for col,idx in enumerate(live):X[idx]=det([[r[row]if jj==col else M[ii][jj]for jj in range(len(live))]for ii,row in enumerate(live)])
 growth=[r[ii]*den+sum((A[ii][jj]*X[jj]for jj in range(6)),ring(0))for ii in range(6)]
 for ii in live:eq(growth[ii],ring(0),f'face57_resident{ii}')
 L=i*(F-g)-1-h-j*p-o;C=b-1+c*p;U=1+d*(F-g)+e*p
 eq(X[0],P*T*(1-m+a*p),'face57_physical_x0')
 eq(X[3],P*(T*(1+F-g)-g*L),'face57_x3')
 eq(X[4],-P*L,'face57_x4')
 eq(X[5],P*T*(1-p),'face57_x5')
 eq(growth[1],-P*(T*C+b*L),'face57_row1')
 eq(growth[2],P*(T*U-d*g*L),'face57_row2')
 eq(T*(F-g)-g*L,F+g*(h+j*p+o),'strict_middle_gain')
 # The final comparison uses population variables and retains both row residuals.
 ring=Ring(('b','c','d','e','F','g','h','i','j','p','q','s','u','v','y','z','n','o','v0'))
 b,c,d,e,F,g,h,i,j,p,q,s,u,v,y,z,n,o,v0=[ring.variable(vv)for vv in ring.names]
 T=1+i*g;Z=z-p*u;J=q+p*s;Q=1+b*h
 L=i*(F-g)-1-h-j*p-o
 delta=F-g+g*v0-y
 rho57=T*v0+L
 rho60h=h-v-o*u-i*y-j*z
 rho60g=g*v-y-F*u-n*Z
 eq(T*delta-((F+g*o)*(1+u)+n*Z+g*j*(z+p)),
    g*rho57+g*rho60h+rho60g,'strict_terminal_middle_compensation')
 R=1+b*v+c*z;Cs=b-1+c*p-b*v0;Us=1+d*(F-g+g*v0)+e*p
 eq(Us-d*y,1+e*p+d*delta,'strict_middle_row2_comparison')
 eq(R-Cs*s,1+s+b*(v-(1-v0)*s)+c*(z-p*s),'positive_source_bracket')
 eq((1+F)*R-(F*s-1)*Cs,F*(R-Cs*s)+R+Cs,'positive_source_gap_core')
 GQ=(1+F)*Q+g*(i+p*(c*h+j)+o)
 WQ=(F*s-1-n*J)*Q-g*(i+q*(c*h+j)-o*s)
 eq(R*GQ-Cs*WQ,Q*((1+F)*R-(F*s-1)*Cs)+g*i*(R+Cs)+g*(c*h+j)*(p*R+q*Cs)+g*o*(R-Cs*s)+Cs*n*J*Q,'strict_effective_source_gap')
 eq(g*(v-(1-v0)*u),y+n*Z+u*(F-g+g*v0)+rho60g,'population_order')
 return {'status':'PASS','new_exact_identities':len(checks),'base_exact_identities':old['exact_identities'],
         'labels':checks,'bindings':{f'{a:x}:{b:x}':v for(a,b),v in bindings().items()}}
def eligible(key,active,record):
 if not isinstance(key,tuple)or len(key)!=2 or any(type(v)is not int for v in key)or key not in bindings():return False
 spec=bindings()[key]
 if not isinstance(active,(tuple,list))or any(type(v)is not int for v in active)or tuple(active)!=tuple(sorted(set(active)))or not 1<=len(active)<=6:return False
 main=tuple(active)in spec['families']
 incompatible=spec['middle57']in active and any(s in active for s in spec['incompatible'])and set(active)<=set(spec['allowed'])
 if not(main or incompatible):return False
 if not isinstance(record,(tuple,list))or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope)is not int or not 0<=scope<1<<64:return False
 if any(not isinstance(z,(tuple,list))or len(z)!=6 for z in [hi,lo]):return False
 if any(type(v)is not int or not 0<=v<1<<64 for z in [hi,lo]for v in z):return False
 if any(a&b for a,b in zip(hi,lo)):return False
 if any(not(scope>>s&1)for s in active):return False
 if any(not(hi[ii]>>(s^(1<<ii))&1)for s in active for ii in range(6)if s>>ii&1):return False
 return True
def excludes(key,active,record):
 if not eligible(key,active,record):return False
 verify();return True
if __name__=='__main__':
 out=verify();out['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
 Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
 print('PASS',out['new_exact_identities'],'new identities +',out['base_exact_identities'],'base identities;',len(out['bindings']),'bindings')
