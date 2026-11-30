"""Exact face identities and guarded bindings for the row-one input theorem.

ROW-ONE-PROOF.md supplies the sign/inequality proof. Whole-class root coverage
and the dynamical bridge are separate. No numerical sampling is used here.
"""
from pathlib import Path
from functools import lru_cache
from itertools import combinations,permutations,product
import hashlib,json,sys
PUBLIC=Path(__file__).resolve().parent
sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks

COMMON_FAMILIES=tuple(sorted(tuple(sorted(source+(13,28)+terminal))
 for n in range(1,4) for source in combinations((3,7,11),n)
 if 3 in source or 11 in source for terminal in ((56,),(58,),(56,58))
 if len(source)+2+len(terminal)<=6))

def moved(s,p):return sum(1<<p[i] for i in range(6) if s>>i&1)

@lru_cache(None)
def bindings():
 out={}
 for d,t,ell,m,p,q in product((False,True),repeat=6):
  rows=['-+0+0'+('+' if ell else '0'),
        '--0'+('+' if p else '0')+('+' if q else '0')+('+' if t else '0'),
        ('-' if d else '0')+'0--00','-0+--'+('-' if m else '0'),'000+--','0000+-']
  key=canonical_masks(rows);target=pattern_from_masks(*key).split('/')
  perm=next(pp for pp in permutations(range(6)) if all(rows[i][j]==target[pp[i]][pp[j]] for i in range(6) for j in range(6)))
  if key in out:raise ValueError('Duplicate optional profile')
  out[key]=dict(d=d,t=t,ell=ell,m=m,p=p,q=q,profile_to_canonical=perm,pattern='/'.join(target),profile='/'.join(rows),
                families=tuple(sorted(tuple(sorted(moved(s,perm) for s in f)) for f in COMMON_FAMILIES)))
 return out

@lru_cache(None)
def verify():
 names=('a','b','c','d','f','g','h','i','j','k','l','t','ell','m','p','q');ring=Ring(names)
 a,b,c,d,f,g,h,i,j,k,l,t,ell,m,p,q=[ring.variable(n) for n in names]
 D0=1+a*c;Q=g+h*d;L=1+h*f;D1=L+b*Q;D2=L+i*j;B3=1+k*l;D3=B3+i*j+m*l*j
 D11=D0+g*(b+a*p);R0=1+c-t-q;C=j-k-1;D=l-1;k1=1+k
 T0=b+ell+a*(t+p+q);U0=D0-T0;R3=(R0-p)*D0-c*U0
 A0=(1+f)*D0+d*T0;B0=(h-i-m-1)*D0-g*T0;E0=h*A0-B0
 N1=i+m+(a+ell)*Q;x=(1-a-ell)*D1+b*N1;y=(1+(a+ell)*d)*D1-(d*b+f)*N1
 F=c*x-R0*D1-p*N1;G=k1*D1+j*N1
 Y=Q+m-i*k;H=(a+ell-1)*D2-b*Y;J=B3*D2+l*j*Y;X4=k1*D2+j*Y
 I28=R0*D2+p*Y+q*X4
 Z=B3*(g-h);K=(1-a)*D3+(b*B3+ell*l*j)*(g-h);M=f*Z-(1+d)*D3;V5=D3+l*j*(g-h)
 X4T=D3+j*(g-h);I56=R0*D3+p*Z+q*X4T+t*V5
 S0=D0*(h-i-m)-g*(ell+a*(t+q));T11=(b+a*p)*(h-i-m)+ell+a*(t+q);U11=D11-T11
 R11=R0*D11-p*S0-c*U11;A11=D11+f*S0+d*T11;C11=j*S0-k1*D11
 B=[[-1,a,0,b,0,ell],[-c,-1,0,p,q,t],[-d,0,-1,-f,0,0],[-g,0,h,-1,-i,-m],[0,0,0,j,-1,-k],[0,0,0,0,l,-1]]
 r=[-sum(row,ring(0)) for row in B]
 den={3:D0,7:D0,11:D11,13:D1,28:D2,56:D3,58:D3}
 residents={3:{0:U0,1:R3},7:{0:U0,1:R3,2:A0},11:{0:U11,1:R11,3:D11-S0},
  13:{0:x,2:y,3:D1+N1},28:{2:(1+d)*D2-f*Y,3:D2+Y,4:X4},
  56:{3:D3+Z,4:X4T,5:V5},58:{1:I56,3:D3+Z,4:X4T,5:V5}}
 growth={3:{2:A0,3:-B0,4:-C*D0,5:-D*D0},7:{3:E0,4:-C*D0,5:-D*D0},
  11:{2:A11,4:-C11,5:-D*D11},13:{1:-F,4:G,5:-D*D1},
  28:{0:-H,1:I28,5:J},56:{0:K,1:I56,2:-M},58:{0:K+a*I56,2:-M}}
 checks=[]
 def eq(name,left,right=0):
  if (left-right).terms:raise ValueError('Identity failed: '+name)
  checks.append(name)
 for support,pt in residents.items():
  live=tuple(pt);det=ring(0)
  for order in permutations(range(len(live))):
   inv=sum(order[u]>order[v] for u in range(len(live)) for v in range(u+1,len(live)));term=ring((-1)**inv)
   for row,col in enumerate(order):term=term*(-B[live[row]][live[col]])
   det+=term
  eq(f'principal determinant {support}',det,den[support])
  if any(co<=0 for co in den[support].terms.values()) or den[support].terms.get((0,)*len(names))!=1:raise ValueError('Denominator sign')
  for row in range(6):
   actual=r[row]*den[support]+sum((B[row][col]*val for col,val in pt.items()),ring(0))
   eq(f'face growth {support}:{row}',actual,ring(0) if row in pt else growth[support][row])
 eq('positive nested source growth',E0,D0*(h*f+i+m+1)+Q*T0)
 eq('nested source cancellation',E0+B0,h*A0)
 eq('source11 resident row3',D11-S0,-B0)
 eq('source11 theta positive',D0*T11,(b+a*p)*S0+(ell+a*(t+q))*D11)
 eq('source11 row3 relation',g*T11,(h-i-m)*D11-S0)
 eq('source3 row1 physical constant',R0*D0,R3+c*U0+p*D0)
 eq('source11 row1 physical constant',R0*D11,R11+c*U11+p*S0)
 eq('source3 middle row1 positivity',I28*D0,(R3+c*U0)*D2+p*(D2+Y)*D0+q*X4*D0)
 eq('source11 middle population comparison',S0*D2+Y*D11,h*A11+Q*U11+i*C11)
 eq('source11 middle row1 positivity',I28*D11,(R11+c*U11)*D2+p*(S0*D2+Y*D11)+q*X4*D11)
 eq('terminal row1 growth',I56,R0*D3+p*Z+q*X4T+t*V5)
 eq('source3 row1 separation',c*(x*D0-U0*D1)-F*D0,R3*D1+p*(D1+N1)*D0)
 eq('source11 row1 separation',c*(x*D11-U11*D1)-F*D11,R11*D1+p*(S0*D1+N1*D11))
 eq('positive row5 gain',J,B3*L+i*j+l*j*(Q+m))
 eq('row5 excess identity',J-i*j*D,B3*L+2*i*j+l*j*(Q+m-i))
 eq('middle population ratio',i*G,N1*D2-Y*D1+Q*x)
 eq('population H',H*D1,b*(N1*D2-Y*D1)-x*D2)
 eq('positive terminal K',K*D1,x*D3+b*(Z*D1-N1*D3)+ell*V5*D1)
 eq('row2 population difference',f*(Z*D1-N1*D3),M*D1+y*D3+d*x*D3)
 eq('terminal K over loss',(f*K-b*M)*D1,(f*x+b*y+b*d*x)*D3+f*ell*V5*D1)
 eq('source3 stronger ratio',E0*D1-h*f*(D1+N1)*D0,Q*(x*D0-U0*D1)+(D1+N1)*D0)
 eq('source11 stronger ratio',A11*D1-f*(S0*D1+N1*D11),y*D11+d*(x*D11-U11*D1))
 eq('source3 sum of gains',G+C*D1,j*(D1+N1))
 eq('source11 sum of gains',G*D11+C11*D1,j*(S0*D1+N1*D11))
 rr=Ring(('i','G','J','D','j','Z','D2','Q','x'));ii,GG,JJ,DD,jj,ZZ,DD2,QQ,xx=[rr.variable(n) for n in rr.names]
 eq('strict product combination',ii*(GG*JJ-DD*jj*ZZ),ZZ*(DD2*JJ-ii*jj*DD)+(ii*GG-DD2*ZZ)*JJ)
 cases=[dict(key=f'{key[0]:x}:{key[1]:x}',**val) for key,val in bindings().items()]
 return dict(status='exact identities passed',identity_count=len(checks),identities=checks,cases=cases,common_families=COMMON_FAMILIES,
   domain='a,b,c,f,g,h,i,j,k,l>0; d,t,ell,m,p,q>=0; all occupied residents positive.',
   scope='Local theorem with written sign proof; no full root enumeration or end-to-end dynamical formalization.')

def excludes(key,active,record):
 if type(key)is not tuple or len(key)!=2 or any(type(x)is not int for x in key) or key not in bindings():return False
 if not isinstance(active,(tuple,list)) or any(type(x)is not int for x in active) or tuple(active) not in bindings()[key]['families']:return False
 if not isinstance(record,(tuple,list)) or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope)is not int or not 0<=scope<2**64:return False
 if any(not isinstance(v,(tuple,list)) or len(v)!=6 for v in (hi,lo)):return False
 if any(type(x)is not int or not 0<=x<2**64 for v in (hi,lo) for x in v):return False
 if any(h&l for h,l in zip(hi,lo)):return False
 if any(not(scope>>s&1) for s in active):return False
 if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
 verify();return True

if __name__=='__main__':
 result=verify();result['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
 Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps({k:result[k] for k in ('status','identity_count','domain')},indent=2))
