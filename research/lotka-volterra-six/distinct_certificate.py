"""Exact local five-community exclusion for 346c18460:240018400.
The written strict-inequality proof is PROOF.md. This module checks identities,
positive polynomial coefficients, canonical binding, and applicability guards.
It does not itself enumerate roots or prove the dynamical permanence bridge.
"""
from pathlib import Path
from functools import lru_cache
from itertools import permutations
import hashlib,json,sys
PUBLIC=Path(__file__).resolve().parent
if str(PUBLIC) not in sys.path:sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring,Poly
KEY=(int('346c18460',16),int('240018400',16))
ACTIVE=(26,28,37,44,51)
HIGH=((26,0),(26,5),(28,0),(28,1),(37,3),(44,4),(51,2))

def fraction_substitute(poly,name,num,den):
 groups=poly.by_degree(name);degree=max(groups,default=0)
 return sum((coef*num**power*den**(degree-power) for power,coef in groups.items()),poly.ring(0)),degree

def jointly(poly,names):
 indices=[poly.ring.names.index(n) for n in names];groups={}
 for mon,coef in poly.terms.items():
  powers=tuple(mon[t] for t in indices);rest=list(mon)
  for t in indices:rest[t]=0
  row=groups.setdefault(powers,{})
  row[tuple(rest)]=row.get(tuple(rest),0)+coef
 return {powers:Poly(poly.ring,row) for powers,row in groups.items()}

def budget_substitute(poly,d,tau,x,y):
 groups=jointly(poly,(d,tau));degree=max(map(sum,groups),default=0)
 return sum((coef*x**pd*y**pt*(1+x+y)**(degree-pd-pt) for (pd,pt),coef in groups.items()),poly.ring(0)),degree

def polynomial_certificates():
 ring=Ring(('a','b','d','E','f','g','k','ell','t','u','x','y','v','w','tau'))
 a,b,d,E,f,g,k,ell,t,u,x,y,v,w,tau=[ring.variable(n) for n in ring.names];e=1+E
 P=1+b*k;VD=1+ell*(e*f+g);T=a*k+ell;S0=d*P+e*T
 C3=P+f*S0+g*T;D0=(a-1)*VD+b*d*ell*f-b*k
 Li=d*(1+ell*g)+e*k;Lj=f*(d+e*k)+g*k
 U=e*(1+b)*C3*VD+g*(e-1)*D0*P
 V=e*(1+b)*C3*Li+g*(e-1)*D0*S0
 W=e*(1+b)*C3*Lj-g*(e-1)*D0*P
 R=V+W;F=R+U*tau
 high,kh=fraction_substitute(R,'k',1+f+ell*g+(1+f)*t,1+f)
 high,dh=fraction_substitute(high,'d',ring(1),1+u)
 low_ge,kg=fraction_substitute(F,'k',1+f+ell*v,1+f)
 low_ge=low_ge.substitute('g',f*tau+v)
 low_ge,dg=budget_substitute(low_ge,'d','tau',x,y)
 groups=jointly(F,('g','k','ell'));L=max(p[2] for p in groups);N=max(p[1]+p[2] for p in groups);G=max(p[0] for p in groups)
 low_lt=ring(0)
 for (pg,pk,pl),coef in groups.items():
  low_lt=low_lt+coef*(f*tau)**(pg+L-pl)*v**(L-pl)*(1+f)**pl*w**pl*(1+v)**(G+pl-pg)*(1+w)**(N-pk-pl)
 low_lt,dl=budget_substitute(low_lt,'d','tau',x,y)
 return {'high':(high,dict(k_degree=kh,d_degree=dh)),
 'low_k_ge_one':(low_ge,dict(k_degree=kg,budget_degree=dg)),
 'low_k_lt_one':(low_lt,dict(ell_degree=L,kell_degree=N,g_degree=G,budget_degree=dl))}

@lru_cache(maxsize=1)
def verify():
 ring=Ring(('a','b','c','d','e','f','g','h','i','j','k','ell'))
 a,b,c,d,e,f,g,h,i,j,k,ell=[ring.variable(n) for n in ring.names]
 P=1+b*k;Q=1+c*h;RB=1+d*(i+f*j);VD=1+ell*(e*f+g)
 T=a*k+ell;S0=d*P+e*T;S=i+j*(f+g);q=i-j;VB=h+e*(i+f*j)+g*j
 Li=d*(1+ell*g)+e*k;Lj=f*(d+e*k)+g*k
 A0=(1+b)*Q+a*c*S;A2=(e-1)*Q-d*S;A5=1-k+ell*(f+g)
 B0=1-a+b;B1=RB+c*VB
 B5=k-1-ell*(g+e*f)+d*(k-1-ell*g)*i+d*f*(k-1)*j+ell*d*f*h
 C3=P+f*S0+g*T;C4=P*(j-h-1)-i*S0
 D0=(a-1)*VD+b*d*ell*f-b*k;D4=VD*(1+h)+Li*i+Lj*j
 E2=Q*(P-e*ell)+d*P*q+e*a*c*k*q
 E3=a*c*g*k*q-Q*(P*(1+f)+g*ell)
 matrix=[[-1,a,0,0,0,-b],[0,-1,0,0,c,0],[0,0,-1,0,d,e],
 [0,0,-f,-1,0,-g],[0,-h,-i,j,-1,0],[k,0,0,ell,0,-1]]
 matrix=[[ring(x) if type(x) is int else x for x in row] for row in matrix]
 growth_full=[-sum(row,ring(0)) for row in matrix]
 den={26:Q,28:RB,37:P,44:VD,51:P*Q}
 residents={26:{1:Q+c*S,3:Q*(1+f+g),4:Q+S},
 28:{2:1-e+d*S+d*h,3:1+g+e*f+d*i+d*g*i+d*f*j-d*f*h,4:RB+VB},
 37:{0:P-a+b*ell,2:P-S0,5:P-T},
 44:{2:1-d-d*ell*g+e*ell*f-e*k+ell*g,3:VD+d*f+k*(e*f+g),5:VD+d*ell*f-k},
 51:{0:P*Q+a*c*q+b*ell*Q,1:P*(Q+c*q),4:P*(Q+q),5:P*Q+a*c*k*q-ell*Q}}
 growth={26:{0:A0,2:-A2,5:Q*A5},28:{0:RB*B0,1:B1,5:-B5},
 37:{1:-(c-1)*P,3:C3,4:-C4},44:{0:-D0,1:-(c-1)*VD,4:D4},51:{2:E2,3:-E3}}
 identities=[]
 def equal(name,left,right=0):
  if (left-right).terms:raise ValueError('Identity failed: '+name)
  identities.append(name)
 for support,point in residents.items():
  live=tuple(point);det=ring(0)
  for perm in permutations(range(len(live))):
   inv=sum(perm[t]>perm[u] for t in range(len(live)) for u in range(t+1,len(live)))
   term=ring((-1)**inv)
   for row,col in enumerate(perm):term=term*(-matrix[live[row]][live[col]])
   det=det+term
  equal(f'determinant {support}',det,den[support])
  if any(v<=0 for v in den[support].terms.values()):raise ValueError('Nonpositive denominator coefficient')
  for row in range(6):
   actual=growth_full[row]*den[support]+sum((matrix[row][col]*value for col,value in point.items()),ring(0))
   equal(f'growth {support}:{row}',actual,ring(0) if row in point else growth[support][row])
 U=e*(1+b)*C3*VD+g*(e-1)*D0*P
 V=e*(1+b)*C3*Li+g*(e-1)*D0*S0
 W=e*(1+b)*C3*Lj-g*(e-1)*D0*P
 w=(1+f)*(k-1)-ell*g;alpha=k-1-ell*g;v0=1-k+ell*(g+e*f)
 gap=e*(1+b)*C3*D4-g*(e-1)*C4*D0
 equal('strong gap affine',gap,U*(1+h)+V*i+W*j)
 equal('strong gap q decomposition',gap,U*(1+h)+V*q+(V+W)*j)
 equal('B5 cone decomposition',B5,-v0+d*(alpha*q+w*j+ell*f*h))
 equal('low alpha sign identity',(1+f)*alpha,w-ell*g*f)
 equal('positive B5 constant',v0,A5+ell*f*(e-1))
 equal('C4 physical budget',C4,P*(j-h-1)-i*(d*P+e*T))
 equal('E ratio identity',g*E2-e*E3,g*P*Q+g*d*P*q+e*(1+f)*P*Q)
 equal('A0 lower bound',A0-(1+b)*Q,a*c*S)
 equal('A2 upper bound',(e-1)*Q-A2,d*S)
 equal('E3 controls q',E3,a*c*g*k*q-Q*(P*(1+f)+g*ell))
 equal('C resident physical budget',residents[37][2],(1-d)*P-e*T)
 equal('A5 B5 population identity',A5*RB+B5,ell*f*residents[28][2])
 from anchored_graph import canonical_masks
 pattern='-+000-/0-00+0/00-0++/00--0-/0--+-0/+00+0-'
 if canonical_masks(pattern.split('/'))!=KEY:raise ValueError('Wrong canonical binding')
 expected={'high':2356,'low_k_ge_one':4507,'low_k_lt_one':3890};certificates={}
 for name,(poly,recipe) in polynomial_certificates().items():
  if len(poly.terms)!=expected[name] or any(c<=0 for c in poly.terms.values()):raise ValueError('Polynomial positivity failure: '+name)
  boundary='t' if name=='high' else 'v' if name=='low_k_ge_one' else None
  if boundary:
   bp=poly.substitute(boundary,poly.ring(0))
   if not bp.terms or any(c<=0 for c in bp.terms.values()):raise ValueError('Boundary strictness failure')
  certificates[name]=dict(recipe=recipe,terms=len(poly.terms),sha256=poly.fingerprint(),weak_boundary=boundary,
   boundary_terms=None if not boundary else len(bp.terms))
 return dict(status='exact local proof certificate passed',key=f'{KEY[0]:x}:{KEY[1]:x}',active=ACTIVE,
  high_guards=HIGH,identity_count=len(identities),identities=identities,certificates=certificates,
  positive_coefficient_count=sum(c['terms'] for c in certificates.values()),
  scope='Local five-community exclusion under physical-resident and seven high-growth guards; no root enumeration or whole-class verdict')

def excludes(key,active,record):
 if type(key) is not tuple or len(key)!=2 or any(type(x) is not int for x in key) or key!=KEY:return False
 if not isinstance(active,(tuple,list)) or any(type(x) is not int for x in active) or tuple(active)!=ACTIVE:return False
 if not isinstance(record,(tuple,list)) or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope) is not int or not 0<=scope<2**64:return False
 if any(not isinstance(v,(tuple,list)) or len(v)!=6 for v in (hi,lo)):return False
 if any(type(x) is not int or not 0<=x<2**64 for v in (hi,lo) for x in v):return False
 if any(h&l for h,l in zip(hi,lo)):return False
 if any(not(scope>>s&1) for s in active):return False
 if any(not(hi[t]>>(s^(1<<t))&1) for s in active for t in range(6) if s>>t&1):return False
 if any(not(hi[t]>>s&1) for s,t in HIGH):return False
 verify();return True

if __name__=='__main__':
 result=verify();result['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
 Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result,indent=2))
