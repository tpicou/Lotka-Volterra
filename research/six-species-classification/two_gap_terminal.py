"""Exact identities and guards; see NEGATIVE-TERMINAL-PROOF.md."""
from pathlib import Path
from functools import lru_cache
from itertools import combinations, permutations
import sys,json,hashlib
sys.dont_write_bytecode=True
PUBLIC=Path(__file__).resolve().parent
sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
COMMON_FAMILIES=tuple(sorted(tuple(sorted(source+(13,28)+terminal+extra))
 for n in range(1,4) for source in combinations((3,7,11),n)
 if 3 in source or 11 in source for terminal in ((56,),(58,),(56,58))
 for extra in ((),(30,),(57,),(30,57))
 if len(source)+2+len(terminal)+len(extra)<=6))
def moved(mask,perm):return sum(1<<perm[i] for i in range(6) if mask>>i&1)

@lru_cache(None)
def bindings():
 from anchored_graph import canonical_masks
 from check_scoped_portfolios import pattern_from_masks
 out={}
 for feedback in (False,True):
  rows=['-+0+00','--0'+('+' if feedback else '0')+'00','-0--00','-0+---','+00+--','0000+-']
  key=canonical_masks(rows);target=pattern_from_masks(*key).split('/')
  perm=next(p for p in permutations(range(6)) if all(rows[i][j]==target[p[i]][p[j]] for i in range(6) for j in range(6)))
  out[key]=dict(feedback=feedback,profile_to_canonical=perm,profile='/'.join(rows),pattern='/'.join(target),
   families=tuple(sorted(tuple(sorted(moved(s,perm) for s in f)) for f in COMMON_FAMILIES)))
 return out

@lru_cache(None)
def verify_base():
 names=('a','b','c','d','f','g','h','i','j','k','l','t','m','nu');ring=Ring(names)
 a,b,c,d,f,g,h,i,j,k,l,t,m,nu=[ring.variable(n) for n in names]
 D0=1+a*c;b0=b+a*m;q=g+h*d;L=1+h*f;D1=L+b*q;D2=L+i*j;B3=1+k*l;it=i+nu*l;D3=B3+it*j;D11=D0+b0*g;D57=D3+b*(B3*g+it*t)
 I0=1+c;D=l-1;k1=1+k
 Q=D0-b0;R=D0+b*c-m;A0=(1+f)*D0+d*b0;B0=(h-i-nu-1)*D0-g*b0;E0=h*A0-B0
 N=i+nu+a*q;x=(1-a)*D1+b*N;y=(1+a*d)*D1-(d*b+f)*N
 F=c*x-I0*D1-m*N;G=k1*D1+j*N+t*(x-D1)
 Yn=q+nu-i*k+i*t;wn=(k1-t)*D2+j*Yn;H=(a-1)*D2-b*Yn;J=(B3-l*t)*D2+l*j*Yn;n=(1+d)*D2-f*Yn
 Z=B3*(g-h)+it*t;K=(1-a)*D3+b*Z;M=f*Z-(1+d)*D3;v=D3+l*j*(g-h)-l*t
 S0=D0*(h-i-nu);U11=D11-b0*(h-i-nu);R11=D11+(b*c-m)*(h-i-nu);A11=D11+f*S0+d*b0*(h-i-nu)
 C3=(j-k1)*D0+t*b0;C11=j*S0-k1*D11+t*b0*(h-i-nu)
 IY=I0*D2+m*Yn;Iz=I0*D3+m*Z
 z57=B3*(g*a-h)+it*a*t;x57=(1-a)*D57+b*z57;dw57=j*(g*a-h)-t*(a+b*h);w57=D57+dw57;v57=D57+l*dw57
 F57=(b*c-m)*z57-D0*D57;A57=(1+d)*D57-d*x57-f*z57
 B=[[-1,a,0,b,0,0],[-c,-1,0,m,0,0],[-d,0,-1,-f,0,0],[-g,0,h,-1,-i,-nu],[t,0,0,j,-1,-k],[0,0,0,0,l,-1]]
 r=[-sum(row,ring(0)) for row in B]
 den={3:D0,7:D0,11:D11,13:D1,28:D2,30:D2,56:D3,57:D57,58:D3}
 pts={3:{0:Q,1:R},7:{0:Q,1:R,2:A0},11:{0:U11,1:R11,3:D11-S0},
 13:{0:x,2:y,3:D1+N},28:{2:n,3:D2+Yn,4:wn},
 30:{1:IY,2:n,3:D2+Yn,4:wn},56:{3:D3+Z,4:D3+j*(g-h)-t,5:v},57:{0:x57,3:D57+z57,4:w57,5:v57},58:{1:Iz,3:D3+Z,4:D3+j*(g-h)-t,5:v}}
 gr={3:{2:A0,3:-B0,4:-C3,5:-D*D0},7:{3:E0,4:-C3,5:-D*D0},
 11:{2:A11,4:-C11,5:-D*D11},13:{1:-F,4:G,5:-D*D1},
 28:{0:-H,1:IY,5:J},30:{0:a*IY-H,5:J},56:{0:K,1:Iz,2:-M},57:{1:-F57,2:A57},58:{0:K+a*Iz,2:-M}}
 checks=[]
 def eq(name,left,right=0):
  if (left-right).terms:raise ValueError(name)
  checks.append(name)
 for support,pt in pts.items():
  live=tuple(pt);det=ring(0)
  for order in permutations(range(len(live))):
   term=ring((-1)**sum(order[u]>order[v] for u in range(len(live)) for v in range(u+1,len(live))))
   for row,col in enumerate(order):term=term*(-B[live[row]][live[col]])
   det=det+term
  eq(f'positive determinant {support}',det,den[support])
  if any(co<=0 for co in den[support].terms.values()):raise ValueError('denominator sign')
  for row in range(6):eq(f'face growth {support}:{row}',r[row]*den[support]+sum((B[row][col]*val for col,val in pt.items()),ring(0)),ring(0) if row in pt else gr[support][row])
 eq('source7 strict gain',E0,D0*(h*f+i+nu+1)+q*b0)
 eq('mixed source incompatibility',D11-S0,-B0)
 eq('middle resident relation',(i+nu)*D1,q*(x-D1)+L*N)
 eq('projective gain correction',D0*(x-D1)-b0*N,a*F)
 eq('middle row0 difference',H*D1,b*(N*D2-Yn*D1)-x*D2)
 eq('terminal row2 difference',f*(Z*D1-N*D3),M*D1+y*D3+d*x*D3)
 eq('terminal row0 positivity',(f*K-b*M)*D1,(f*x+b*y+b*d*x)*D3)
 eq('changed terminal J product',f*(i*k-nu)*J,D2*M+n*(B3*L+it*j))
 eq('physical positive terminal L',it*v,(it-l*h+l*g)*D3-l*Z)
 eq('terminal transfer coefficient',a*IY-H,D0*D2+b0*Yn)
 eq('source3 stronger gain',E0*D1-h*f*(D1+N)*D0,q*(x*D0-Q*D1)+(D1+N)*D0)
 eq('source11 stronger gain',h*(A11*D1-f*(S0*D1+N*D11)),q*((x-D1)*D11+b0*(h-i-nu)*D1)+(S0*D1+N*D11))
 eq('source3 physical bracket',j*(Yn+D2)*D0,wn*D0+C3*D2+t*Q*D2)
 eq('source11 physical bracket',j*(Yn*D11+S0*D2),wn*D11+C11*D2+t*U11*D2)
 eq('57 source comparison',D0*(x57-D57)-b0*z57,a*F57)
 eq('57 physical contradiction',(i+nu-h)*D57,g*(x57-D57)+z57+i*w57+nu*v57)
 eq('57 middle comparison',(1+g*b)*(N*D57-z57*D1),h*y*D57+i*w57*D1+nu*v57*D1)
 eq('57 positive missing2',A57*D1,y*D57+(d*b+f)*(N*D57-z57*D1))
 eq('feedback F factorization',F,(b*c-m)*N-D0*D1)
 eq('weighted first cone coefficient',IY*K+Iz*H,(b*I0+m*(a-1))*(Z*D2-Yn*D3))
 eq('feedback lower branch factor',(b*I0+m*(a-1))*D1-b*F,(2*b+2*a*m)*D1+(D1-(x-D1))*(b*c-m))
 # Abstract positive-sum step, independently expanded over integer polynomials.
 rr=Ring(('b','k','j','t','theta','tau','F','X','Y','x','s'))
 bb,kk,jj,tt,th,ta,FF,XX,YY,xx,ss=[rr.variable(nm) for nm in rr.names]
 kp=1+kk;jp=jj+tt*th;CC=ss*jp-kp;GG=kp+jp*XX+ta*FF;HH=bb*(XX-YY)-xx;ww=kp+jj*YY-tt
 eq('positive compensated middle product',jp*(ss*bb*GG-CC*HH),bb*(kp**2+jp*kp*XX+CC*ww+CC*tt*(1+th*YY)+ss*jp*ta*FF)+jp*CC*xx)
 rr=Ring(('alpha','f','W','G','I0','K','H','F','C','M','b','Z','V'))
 al,ff,WW,GG,II,KK,HH,FF,CC,MM,bb,ZZ,VV=[rr.variable(nm) for nm in rr.names]
 # K+H=b(Z+V), so use that common exact expression throughout.
 KH=bb*(ZZ+VV)
 gap=al*GG*II*KH-FF*CC*HH*MM
 recipe=(al-ff*WW)*GG*II*KH+ff*(II-FF)*WW*GG*KH+ff*FF*(bb*WW*GG*ZZ+VV*(bb*WW*GG-CC*HH))+FF*CC*HH*(ff*VV-MM)
 eq('four positive summands for row1 gap',gap,recipe)
 return dict(status='PASS',identity_count=len(checks),identities=checks,
  cases=[dict(key=f'{key[0]:x}:{key[1]:x}',**value) for key,value in bindings().items()],
  domain='a,b,c,d,f,g,h,i,j,k,l,t,nu>0; m>=0. All occupied residents positive, strict g1(13)<0.',
  scope='Nine actual faces; lower gap uses only rows0,1,2,4; upper signs use actual terminal positivity before weighted-column transformations.')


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
 perm=bindings()[key]['profile_to_canonical']
 if not(lo[perm[1]]>>moved(13,perm)&1):return False
 verify();return True


@lru_cache(maxsize=1)
def verify():
 base=verify_base();checks=[]
 def eq(label,x,y):
  if (x-y).terms:raise ValueError(label)
  checks.append(label)
 ring=Ring(('p','e','r','mu','d','f','delta','X','Y','z','s','u','Btail','j','k','l','t','w'))
 p,e,r,mu,d,f,de,X,Y,z,s,u,tail,j,k,l,t,w=[ring.variable(n) for n in ring.names]
 us=1-u;R=de+u;W=X+s;V=z-X;Z=X-Y;Dt=z-Y;y=1-d*de-f*X;N=1+d-f*X
 src=y-p*R-e*(W+tail);rd=(p+d)*de+(e+f)*X
 D=l-1;ri=r-mu;reff=r+D*mu
 A=1-p+e*z;B=N+f*Z+e*Dt;L=reff-l*A;R0=r-A
 alpha=f*W+(p+d)*R+e*W;G=1+k+j*X+t*de;C=s*j+u*t-1-k;J=1+l*(w-1)
 rate=ri*(w-1)-(p+d+mu-(e+f)*Y)
 mid=w-(1+k-t+j*Y)
 term=(e*(1+k*l)+reff*j)*z-(1+k*l)*(p-1)-reff*t
 eq('source rate normalization',rd-(1-p*u-e*(s+tail)),-src)
 eq('resident N compensation',N-p*R,src+e*(W+tail)+d*(1+de))
 eq('positive A decomposition',A,src+d*de+f*X+p*(R-1)+e*(W+tail)+e*z)
 eq('changed physical B relation',A+r*(w-1)-mu*w-B,rate)
 eq('changed terminal denominator',L*k-reff*j*Dt-B-mu*J,-term-reff*mid+rate)
 eq('source R0 upper bound',R0-(p*us-e*(s+z+tail)),r-rd-src)
 eq('changed L R0 comparison',R0-L,D*(A-mu))
 eq('physical positive R0',L,l*R0-D*ri)
 eq('restored resident w comparison',R0*J-D*B,w*L+D*rate)
 eq('source total identity',G+C,j*W+t*R)
 eq('delta comparison',de*R-us*us,(de-1)*(de+1)+u*(de+2-u))
 eq('restored squared comparison',reff*N-R0*L,(r*N-R0*R0)+D*(mu*(N-R0)+A*R0))
 ring=Ring(('r','N','p','delta','u','R0','alpha','f','W','Delta','L','X','j','k','t','B','reff','mu','J'))
 r,N,p,de,u,R0,alpha,f,W,Dt,L,X,j,k,t,B,reff,mu,J=[ring.variable(n) for n in ring.names]
 R=de+u;us=1-u;G=1+k+j*X+t*de;sumGC=j*W+t*R
 eq('strict squared source comparison',r*N-R0*R0,(r-p*de)*N+p*de*(N-p*R)+p*p*(de*R-us*us)+(p*us-R0)*(p*us+R0))
 eq('strict alpha delta comparison',alpha*de-R0*R,de*(alpha-p*R)+p*R*(de-us)+R*(p*us-R0))
 eq('restored alpha terminal comparison',alpha*reff*Dt-R0*L*W,reff*Dt*(alpha-f*W)+W*(reff*(f*Dt-N)+(reff*N-R0*L)))
 eq('restored coupled G identity',L*(alpha*G-R0*sumGC),alpha*(L+B+mu*J)+j*(alpha*reff*Dt+L*alpha*X-L*R0*W)+t*L*(alpha*de-R0*R)+alpha*(L*k-reff*j*Dt-B-mu*J))
 ring=Ring(('alpha','G','C','R0','J','K','D','B','f','Z','H','V','M','b','x'))
 al,G,C,R0,J,K,D,B,f,Z,H,V,M,b,x=[ring.variable(n) for n in ring.names]
 eq('terminal geometric comparison',(b*V+x)*Z-(b*Z-x)*V,x*(Z+V))
 gap=al*G*J*K-D*H*M*(G+C)
 recipe=(al*G-R0*(G+C))*J*K+(R0*J-D*B)*(G+C)*K+D*(B-f*Z)*(G+C)*K+D*f*(Z*K-H*V)*(G+C)+D*H*(f*V-M)*(G+C)
 eq('five positive summands for row5 gap',gap,recipe)
 return dict(status='PASS',base_identity_count=base['identity_count'],new_identity_count=len(checks),new_identities=checks,
  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),cases=base['cases'],
  scope='Exact identities supporting written all-domain local exclusion; full scanner replay separate.')

if __name__=='__main__':
 report=verify();Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({k:report[k] for k in ('status','base_identity_count','new_identity_count','source_sha256')},indent=2))
