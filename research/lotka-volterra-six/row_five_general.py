"""Exact local row-five exclusion for four optional chord coefficients.
Full root coverage and a whole-class verdict are separate obligations.
"""
from pathlib import Path
from functools import lru_cache
from itertools import combinations,permutations
import sys,json,hashlib
PUBLIC=Path(__file__).resolve().parent
sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
SPECS={(27423441952, 1620050944): ((3, 2, 0, 5, 4, 1), ('d', 't', 'ell', 'm')), (27423573024, 1652719616): ((4, 1, 0, 5, 3, 2), ('d', 't', 'ell')), (27423507488, 1652588544): ((4, 1, 0, 5, 3, 2), ('d', 't', 'm')), (14705951264, 1686765568): ((3, 1, 0, 5, 2, 4), ('d', 't')), (27423450144, 1652588544): ((4, 1, 0, 5, 3, 2), ('d', 'ell', 'm')), (14605287968, 1686765568): ((3, 1, 0, 5, 2, 4), ('d', 'ell')), (14202634784, 1149894656): ((3, 1, 0, 5, 2, 4), ('d', 'm')), (32435274256, 21496397824): ((3, 1, 0, 4, 2, 5), ('d',)), (30694572560, 4924113408): ((4, 0, 2, 5, 3, 1), ('t', 'ell', 'm')), (28514093072, 2743238656): ((4, 0, 1, 5, 3, 2), ('t', 'ell')), (28514027536, 2743107584): ((4, 0, 1, 5, 3, 2), ('t', 'm')), (24223320080, 2744254464): ((4, 0, 1, 5, 2, 3), ('t',)), (27440227360, 1669365760): ((4, 1, 0, 5, 3, 2), ('ell', 'm')), (23145907232, 1670512640): ((4, 1, 0, 5, 2, 3), ('ell',)), (23141712928, 1662124032): ((4, 1, 0, 5, 2, 3), ('m',)), (31378572296, 21513437184): ((3, 0, 1, 4, 2, 5), ())}
COMMON_FAMILIES=tuple(sorted(tuple(sorted(source+(13,28)+terminal))
 for n in range(1,4) for source in combinations((3,7,11),n)
 if 3 in source or 11 in source for terminal in ((56,),(58,),(56,58))
 if len(source)+2+len(terminal)<=6))
def moved(mask,p):return sum(1<<p[i] for i in range(6) if mask>>i&1)
def families(key):
 return tuple(sorted(tuple(sorted(moved(s,SPECS[key][0]) for s in fam)) for fam in COMMON_FAMILIES))
@lru_cache(None)
def verify():
 names=('a','b','c','d','f','g','h','i','j','k','l','t','ell','m');ring=Ring(names)
 a,b,c,d,f,g,h,i,j,k,l,t,ell,m=[ring.variable(n) for n in names]
 D0=1+a*c;q=g+h*d;L=1+h*f;D1=L+b*q;D2=L+i*j;B3=1+k*l;D3=B3+i*j+m*l*j;D11=D0+b*g
 I0=1+c-t;C=j-k-1;D=l-1;k1=1+k
 Q=D0-b-ell-a*t;R=D0+(b+ell)*c-t;A0=(1+f)*D0+d*(b+ell+a*t);B0=(h-i-m-1)*D0-g*(b+ell+a*t);E0=h*A0-B0
 N1=i+m+(a+ell)*q;x=(1-a-ell)*D1+b*N1;y=(1+(a+ell)*d)*D1-(d*b+f)*N1
 F=c*x-I0*D1;G=k1*D1+j*N1;Y=q+m-i*k;H=(a+ell-1)*D2-b*Y;J=B3*D2+l*j*Y
 Z=B3*(g-h);K=(1-a)*D3+(b*B3+ell*l*j)*(g-h);M=f*Z-(1+d)*D3;V5=D3+l*j*(g-h);I56=I0*D3+t*V5
 S0=D0*(h-i-m)-g*ell-g*a*t;U11=D11-b*(h-i-m)-ell-a*t;R11=I0*D11-c*U11
 A11=D11+f*S0+d*(b*(h-i-m)+ell+a*t);C11=j*S0-k1*D11
 B=[[-1,a,0,b,0,ell],[-c,-1,0,0,0,t],[-d,0,-1,-f,0,0],[-g,0,h,-1,-i,-m],[0,0,0,j,-1,-k],[0,0,0,0,l,-1]]
 r=[-sum(row,ring(0)) for row in B]
 den={3:D0,7:D0,11:D11,13:D1,28:D2,56:D3,58:D3}
 residents={3:{0:Q,1:R},7:{0:Q,1:R,2:A0},11:{0:U11,1:R11,3:D11-S0},13:{0:x,2:y,3:D1+N1},28:{2:(1+d)*D2-f*Y,3:D2+Y,4:k1*D2+j*Y},56:{3:D3+Z,4:D3+j*(g-h),5:V5},58:{1:I56,3:D3+Z,4:D3+j*(g-h),5:V5}}
 growth={3:{2:A0,3:-B0,4:-C*D0,5:-D*D0},7:{3:E0,4:-C*D0,5:-D*D0},11:{2:A11,4:-C11,5:-D*D11},13:{1:-F,4:G,5:-D*D1},28:{0:-H,1:I0*D2,5:J},56:{0:K,1:I56,2:-M},58:{0:K+a*I56,2:-M}}
 checked=[]
 def eq(name,left,right=0):
  if (left-right).terms:raise ValueError(name)
  checked.append(name)
 for support,pt in residents.items():
  live=tuple(pt);det=ring(0)
  for order in permutations(range(len(live))):
   inv=sum(order[p]>order[q] for p in range(len(live)) for q in range(p+1,len(live)))
   term=ring((-1)**inv)
   for row,col in enumerate(order):term=term*(-B[live[row]][live[col]])
   det=det+term
  eq(f'principal determinant {support}',det,den[support])
  if any(co<=0 for co in den[support].terms.values()):raise ValueError('denominator sign')
  for row in range(6):
   actual=r[row]*den[support]+sum((B[row][col]*val for col,val in pt.items()),ring(0))
   eq(f'face growth {support}:{row}',actual,ring(0) if row in pt else growth[support][row])
 eq('positive nested source growth',E0,D0*(h*f+i+m+1)+q*(b+ell+a*t))
 eq('nested source cancellation',E0+B0,h*A0)
 eq('source resident row1',I0*D0-c*Q,R)
 eq('source11 resident row1',I0*D11-c*U11,R11)
 eq('mixed source sign',D11-S0,-B0)
 eq('source11 nonnegative theta',D11-U11,b*(h-i-m)+ell+a*t)
 eq('source11 theta alternative',D0*(D11-U11),b*S0+(ell+a*t)*D11)
 eq('source11 resident row3',g*(D11-U11),(h-i-m)*D11-S0)
 eq('positive row5 gain',J,B3*L+i*j+l*j*(q+m))
 eq('row5 excess identity',J-i*j*D,B3*L+2*i*j+l*j*(q+m-i))
 eq('middle population ratio',i*G,N1*D2-Y*D1+q*x)
 eq('population H',H*D1,b*(N1*D2-Y*D1)-x*D2)
 eq('positive terminal K',K*D1,x*D3+b*(Z*D1-N1*D3)+ell*V5*D1)
 eq('row2 population difference',f*(Z*D1-N1*D3),M*D1+y*D3+d*x*D3)
 eq('terminal K over loss', (f*K-b*M)*D1,(f*x+b*y+b*d*x)*D3+f*ell*V5*D1)
 eq('source3 stronger ratio',E0*D1-h*f*(D1+N1)*D0,q*(x*D0-Q*D1)+(D1+N1)*D0)
 eq('source11 stronger ratio',A11*D1-f*(S0*D1+N1*D11),y*D11+d*(x*D11-U11*D1))
 eq('source3 sum of gains',G+C*D1,j*(D1+N1))
 eq('source11 sum of gains',G*D11+C11*D1,j*(S0*D1+N1*D11))
 eq('terminal insertion gain',I56,I0*D3+t*V5)
 # Independent abstract identity used in the strict product comparison.
 rr=Ring(('i','G','J','D','j','Z','D2','q','x'));ii,GG,JJ,DD,jj,ZZ,DD2,qq,xx=[rr.variable(n) for n in rr.names]
 eq('strict product combination',ii*(GG*JJ-DD*jj*ZZ),ZZ*(DD2*JJ-ii*jj*DD)+(ii*GG-DD2*ZZ)*JJ)
 from anchored_graph import canonical_masks
 names_at={(0,1):'a',(0,3):'b',(0,5):'ell',(1,0):'c',(1,5):'t',(2,0):'d',(2,3):'f',(3,0):'g',(3,2):'h',(3,4):'i',(3,5):'m',(4,3):'j',(4,5):'k',(5,4):'l'}
 positive={'a','b','ell','t','h','j','l'};cases=[]
 for key,(p,zero) in SPECS.items():
  rows=[['-' if a==b else '0' for b in range(6)] for a in range(6)]
  for (row,col),name in names_at.items():
   if name not in zero:rows[p[row]][p[col]]='+' if name in positive else '-'
  pattern='/'.join(''.join(row) for row in rows)
  if canonical_masks(pattern.split('/'))!=key:raise ValueError('canonical binding')
  cases.append({'key':f'{key[0]:x}:{key[1]:x}','profile_to_canonical':p,'zero_parameters':zero,'pattern':pattern,'families':families(key)})
 return {'status':'exact identities passed','identity_count':len(checked),'identities':checked,'cases':cases,'common_families':COMMON_FAMILIES,'domain':'a,b,c,f,g,h,i,j,k,l>0; d,t,ell,m>=0. Positive full equilibrium and positive residents on every occupied support.','scope':'Universal local mixture exclusion with written positivity proof; all-root coverage separate.'}

def excludes(key,active,record):
 if type(key) is not tuple or len(key)!=2 or any(type(x) is not int for x in key) or key not in SPECS:return False
 if not isinstance(active,(tuple,list)) or any(type(x) is not int for x in active) or tuple(active) not in families(key):return False
 if not isinstance(record,(tuple,list)) or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope) is not int or not 0<=scope<2**64:return False
 if any(not isinstance(v,(tuple,list)) or len(v)!=6 for v in (hi,lo)):return False
 if any(type(x) is not int or not 0<=x<2**64 for v in (hi,lo) for x in v):return False
 if any(h&l for h,l in zip(hi,lo)):return False
 if any(not(scope>>s&1) for s in active):return False
 if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
 verify();return True
if __name__=='__main__':
 result=verify();result['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
 Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))

