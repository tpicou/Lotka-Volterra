"""Exact shared nested-support algebra. Local theorem; full root coverage separate."""
from pathlib import Path
from itertools import permutations, combinations
from functools import lru_cache
import sys,json,hashlib
PUBLIC=Path(__file__).resolve().parent
sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
SPECS={
 (0x36c8b0260,0x648a0000):((3, 1, 0, 5, 2, 4), ('d',)),
 (0x563d28460,0x63920000):((4, 1, 0, 5, 2, 3), ()),
 (0x5a3d28810,0xa3920000):((4, 0, 1, 5, 2, 3), ('e',)),
 (0x662918460,0x62808000):((4, 1, 0, 5, 3, 2), ('d', 'm')),
 (0x663918460,0x63808000):((4, 1, 0, 5, 3, 2), ('m',)),
 (0x663928460,0x63828000):((4, 1, 0, 5, 3, 2), ('ell',)),
 (0x6a3918810,0xa3808000):((4, 0, 1, 5, 3, 2), ('e', 'm')),
 (0x6a3928810,0xa3828000):((4, 0, 1, 5, 3, 2), ('e', 'ell')),
 (0x6a6852808,0xa6800008):((4, 2, 1, 5, 3, 0), ('ell', 'm')),
}
COMMON_FAMILIES=tuple(sorted(
 tuple(sorted(source+(13,28)+terminal))
 for n in range(1,4) for source in combinations((3,7,11),n)
 if 3 in source or 11 in source
 for terminal in ((56,),(58,),(56,58))
 if len(source)+2+len(terminal)<=6))

def moved(mask,permutation):return sum(1<<permutation[i] for i in range(6) if mask>>i&1)
@lru_cache(None)
def verify():
 names=("a","b","c","d","e","f","g","h","i","j","k","l","ell","m")
 ring=Ring(names);a,b,c,d,e,f,g,h,i,j,k,l,ell,m=[ring.variable(n) for n in names]
 q=g+h*d;L=1+h*f;D0=1+a*c;D1=L+b*q;D2=L+i*j;D3=1+i*j+k*l+j*m*l;B3=1+k*l;D11=D0+b*g
 W=b+ell;I=1+c;C=j-k-1;D=l-1
 A0=(1+f)*D0+(d+c*e)*W;B0=(h-1-i-m)*D0-g*W;E0=h*A0-B0
 N1=i+m-h*e+q*(a+ell);N2=q-h*e+m-i*k;Z=B3*(g-h)
 x=(1-a-ell)*D1+b*N1
 u=(1-e+d*(a+ell))*D1-(d*b+f)*N1
 F=c*x-I*D1;G=(1+k)*D1+j*N1
 H=(a+ell-1)*D2-b*N2;J=(1+l*k)*D2+l*j*N2
 K=(1-a)*D3+(b*B3+ell*l*j)*(g-h)
 M=(e-1-d)*D3+f*Z
 V5=D3+l*j*(g-h)
 S0=D0*(h-i-m)-g*ell
 A11=D11+f*S0+(d+c*e)*(b*(h-i-m)+ell)
 C11=j*S0-(1+k)*D11
 B=[[-1,a,0,b,0,ell],[-c,-1,0,0,0,0],[-d,e,-1,-f,0,0],
    [-g,0,h,-1,-i,-m],[0,0,0,j,-1,-k],[0,0,0,0,l,-1]]
 r=[-sum(row,ring(0)) for row in B]
 den={3:D0,7:D0,11:D11,13:D1,28:D2,56:D3,58:D3}
 residents={
 3:{0:D0-W,1:D0+c*W},
 7:{0:D0-W,1:D0+c*W,2:A0},
 11:{0:D11-b*(h-i-m)-ell,1:D11+c*(b*(h-i-m)+ell),3:D11-S0},
 13:{0:x,2:u,3:D1+N1},
 28:{2:(1+d-e)*D2-f*N2,3:D2+N2,4:(1+k)*D2+j*N2},
 56:{3:D3+Z,4:D3+j*(g-h),5:V5},
 58:{1:I*D3,3:D3+Z,4:D3+j*(g-h),5:V5}}
 growth={
 3:{2:A0,3:-B0,4:-C*D0,5:-D*D0},
 7:{3:E0,4:-C*D0,5:-D*D0},
 11:{2:A11,4:-C11,5:-D*D11},
 13:{1:-F,4:G,5:-D*D1},
 28:{0:-H,1:I*D2,5:J},
 56:{0:K,1:I*D3,2:-M},
 58:{0:K+a*I*D3,2:-M+e*I*D3}}
 identities=[]
 def equal(name,left,right=0):
  if (left-right).terms:raise ValueError(name)
  identities.append(name)
 for support,point in residents.items():
  determinant=ring(0);live=tuple(point)
  for order in permutations(range(len(live))):
   inv=sum(order[t]>order[u] for t in range(len(live)) for u in range(t+1,len(live)))
   term=ring((-1)**inv)
   for row,col in enumerate(order):term=term*(-B[live[row]][live[col]])
   determinant=determinant+term
  equal(f"determinant {support}",determinant,den[support])
  if any(v<=0 for v in den[support].terms.values()):raise ValueError("denominator sign")
  for row in range(6):
   actual=r[row]*den[support]+sum((B[row][col]*v for col,v in point.items()),ring(0))
   equal(f"growth {support}:{row}",actual,ring(0) if row in point else growth[support][row])
 equal("nested growth cancellation",E0+B0,h*A0)
 equal("positive nested growth",E0,D0*(1+i+m+h*f)+(g+h*(d+c*e))*W)
 equal("loss numerator controls e",F,b*c*(i+m-h*e)-b*q-(D0+c*ell)*L)
 equal("resident13 controls F",q*(x-D1),(i+m-h*e)*D1-L*N1)
 equal("positive population gap",f*(Z*D1-N1*D3),M*D1+u*D3+d*x*D3)
 equal("H population identity",H*D1,b*(N1*D2-N2*D1)-x*D2)
 equal("K positive population identity",K*D1,x*D3+b*(Z*D1-N1*D3)+ell*V5*D1)
 equal("terminal insertion improvement",a*I*D2-H,(D0-b-ell)*D2+b*(D2+N2))
 equal("positive row5 optional",J,(1+l*k)*L+i*j+l*j*(q-h*e+m))
 equal("source11 resident sign",D11-S0,-B0)
 equal("source11 x0 identity",D0*residents[11][0],D0*D11-b*S0-ell*D11)
 equal("source11 row2 lower bound",D0*(A11-f*S0),D0*D11+(d+c*e)*(b*S0+ell*D11))
 equal("source11 row4 upper bound",C*S0-C11,(1+k)*(D11-S0))
 equal("source11 terminal insertion identity",(a*I*D2-H)*D11,
       D0*residents[11][0]*D2+b*(N2*D11+S0*D2))
 # Abstract population decomposition uses only identities already checked above.
 rr=Ring(("b","j","k","X","Y","z","x","v","ell","I","E","h","f","F","Apos"))
 bb,jj,kk,X,Y,z,xx,v,ee,II,EE,hh,ff,FF,Apos=[rr.variable(n) for n in rr.names]
 k1=1+kk;CC=jj-k1;GG=k1+jj*X;HH=bb*(X-Y)-xx;ww=k1+jj*Y
 KK=bb*(z-Y)+ee*v-HH;MM=ff*z-Apos
 equal("positive coefficient compensation",jj*(bb*GG-CC*HH),
       bb*(k1*k1+jj*k1*X+CC*ww)+jj*CC*xx)
 comp=GG*(KK+HH)-CC*HH*z
 equal("positive population compensation",comp,
       (z-X)*(bb*GG-CC*HH)+GG*xx+HH*k1*(1+X)+ee*GG*v)
 gap=II*EE*GG*(KK+HH)-CC*hh*FF*HH*MM
 equal("final strict gap decomposition",gap,
       (II*EE-hh*ff*FF)*GG*(KK+HH)+hh*ff*FF*comp+CC*hh*FF*HH*Apos)
 equal("simplified source ratio strict gap",II*ff*GG*(KK+HH)-CC*FF*HH*MM,
       ff*(II-FF)*GG*(KK+HH)+ff*FF*comp+CC*FF*HH*Apos)
 # Independently bind canonical patterns to the four optional-zero specializations.
 from anchored_graph import canonical_masks
 names_at={(0,1):"a",(0,3):"b",(0,5):"ell",(1,0):"c",(2,0):"d",(2,1):"e",(2,3):"f",(3,0):"g",(3,2):"h",(3,4):"i",(3,5):"m",(4,3):"j",(4,5):"k",(5,4):"l"}
 signs={n:1 for n in ("a","b","ell","e","h","j","l")}
 binding=[]
 for key,(permutation,zero) in SPECS.items():
  rows=[["-" if r==c else "0" for c in range(6)] for r in range(6)]
  for (r,c),name in names_at.items():
   if name not in zero:rows[permutation[r]][permutation[c]]="+" if name in signs else "-"
  pattern="/".join("".join(row) for row in rows)
  if canonical_masks(pattern.split("/"))!=key:raise ValueError("wrong key binding")
  binding.append({"key":f"{key[0]:x}:{key[1]:x}","common_to_canonical":permutation,"zero_parameters":zero,"pattern":pattern,
   "families":[sorted(moved(s,permutation) for s in active) for active in COMMON_FAMILIES]})
 return {"status":"exact identities passed","identity_count":len(identities),"identities":identities,"cases":binding,
 "domain":"a,b,c,f,g,h,i,j,k,l>0; d,e,ell,m>=0; positive full equilibrium and positive residents on occupied supports",
 "scope":"Local support-family exclusion; no root enumeration or whole-class verdict"}
def excludes(key,active,record):
 if type(key) is not tuple or len(key)!=2 or any(type(x) is not int for x in key) or key not in SPECS:return False
 if not isinstance(active,(tuple,list)) or any(type(x) is not int for x in active):return False
 p,_=SPECS[key];families={tuple(sorted(moved(s,p) for s in family)) for family in COMMON_FAMILIES}
 if tuple(active) not in families:return False
 if not isinstance(record,(tuple,list)) or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope) is not int or not 0<=scope<2**64:return False
 if any(not isinstance(v,(tuple,list)) or len(v)!=6 for v in (hi,lo)):return False
 if any(type(x) is not int or not 0<=x<2**64 for v in (hi,lo) for x in v):return False
 if any(h&l for h,l in zip(hi,lo)):return False
 if any(not(scope>>s&1) for s in active):return False
 if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
 verify();return True
if __name__=="__main__":
 result=verify();result["source_sha256"]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
 Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n")
 print(json.dumps(result,indent=2))

