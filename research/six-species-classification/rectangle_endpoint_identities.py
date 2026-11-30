"""Exact integer polynomial checks for the joint k,m rectangle endpoint argument."""
from pathlib import Path
from functools import lru_cache
from itertools import permutations
import sys,json
PUBLIC=Path(__file__).resolve().parent
sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring

def require(ok,message):
 if not ok:raise ValueError(message)

@lru_cache(maxsize=1)
def verify():
 ring=Ring(tuple('abcdefghijklm'));a,b,c,d,e,f,g,h,i,j,k,l,m=[ring.variable(n) for n in ring.names]
 zero=ring(0);checks=[]
 def eq(x,y,label):
  require(not (x-y).terms,label);checks.append(label)
 def det(mat):
  out=zero
  for p in permutations(range(len(mat))):
   term=ring((-1)**sum(p[ii]>p[jj] for ii in range(len(p)) for jj in range(ii+1,len(p))))
   for ii,jj in enumerate(p):term*=mat[ii][jj]
   out+=term
  return out
 mat=[[-1,0,a,0,b,0],[0,-1,0,c,-d,0],[-e,0,-1,0,0,0],[-m,-f,g,-1,0,-h],[-i,j,0,0,-1,0],[k,0,0,l,0,-1]]
 mat=[[ring(v) if type(v) is int else v for v in row] for row in mat]
 r=[-sum(row,zero) for row in mat]
 A=1+a*e;L=1+b*i;M=A+b*i;B=b*e;H=1+h*l;Q=b*k;z=b*m
 D23=M+A*j*d;NGA=M+A*j*(d-c)
 Vn=A*f*d-g*B-z;wn=A*(f*(d-c)-1-h)-g*B-z
 PEn=c*f*M+j*c*(g*B+z)+D23*(1+h)
 UEn=(l-1)*Vn+Q*(f*c+1+h)
 Delta=a+b*j-L;I=1+e
 ID=(d*(i-j)-1)*H-c*(m+f-g)-c*h*k
 GDvn=M+B*j
 IDvn=(d*(a*i-j)-L)*H-c*(f-g)*L-c*(m+h*k)*(a+b*j)
 DB=L*(1+c*f)+d*j+c*m*b*j
 faces={}
 for support,expected in ((7,A),(23,D23),(27,DB),(45,A*H),(56,H),(57,L*H),(60,H)):
  live=[s for s in range(6) if support>>s&1]
  mm=[[-mat[row][col] for col in live] for row in live]
  den=det(mm);eq(den,expected,f'determinant{support}')
  X=[zero for _ in range(6)]
  for col,species in enumerate(live):
   X[species]=det([[r[row] if jj==col else mm[ii][jj] for jj in range(len(live))] for ii,row in enumerate(live)])
  growth=[r[row]*den+sum((mat[row][col]*X[col] for col in range(6)),zero) for row in range(6)]
  for row in live:eq(growth[row],zero,f'resident{support}/{row}')
  faces[support]=(den,X,growth)
 eq(faces[7][1][0],A-b,'Aphysical0')
 eq(faces[7][2][4],NGA,'source_gain')
 eq(faces[7][2][5],A*(1-l)-Q,'source_loss')
 eq(faces[7][2][3],-wn,'source_weak_row')
 eq(faces[23][1][4],NGA,'theta_numerator')
 eq(faces[23][2][3],PEn,'positive_source_auxiliary')
 eq(faces[23][2][5],(1-l)*D23-Q*j*c,'nested_source_loss')
 eq(D23-NGA,A*j*c,'theta_less_one')
 eq(NGA*Vn-wn*D23,A*PEn,'source_endpoint_gain')
 eq((A*(l-1)+Q)*Vn-Q*wn,A*UEn,'source_endpoint_loss')
 T=faces[27][1][1]-DB;Z=faces[27][1][3]-DB
 eq(L*c*Z,L*T+d*(a*i*DB+j*T),'B_coordinate_relation')
 eq(L*((h-g)*DB-f*T-Z),m*(b*j*T-a*DB),'B_h_relation')
 eq(-L*faces[27][2][2],B*j*T-M*DB,'B_loss')
 eq(faces[27][2][5]*L,(DB+l*Z)*L+k*(b*j*T-a*DB),'B_gain')
 eq(faces[45][2][4],H*(M-A*j),'C_loss')
 eq(faces[45][2][1],A*H*(1+d)+c*(A*f+z+g*B+h*Q),'C_gain')
 eq(faces[56][1][4],H*(1+i-j),'Dphysical4')
 eq(faces[56][1][5],H+l*(m+f-g)-k,'Dphysical5')
 eq(faces[56][2][0],-H*Delta,'Dweak0')
 eq(faces[56][2][2],H*I,'Dgain')
 eq(faces[56][2][1],-ID,'Dloss')
 eq(faces[57][2][2],H*GDvn,'virtual_gain')
 eq(faces[57][2][1],-IDvn,'virtual_loss')
 eq(faces[60][1][2],H*I,'Eresident2')
 eq(faces[60][1][4],H*(1+i-j),'Eresident4')
 eq(faces[60][2][0],H*(-Delta+a*I),'Epositive0')
 eq(faces[60][2][1],-ID+c*g*I,'Eloss')
 eq(a*I-Delta,M-b*j,'terminal_endpoint_gain')
 eq(IDvn,L*ID+(d*i*H-c*m-c*h*k)*Delta,'virtual_loss_transfer')
 eq((a*I-Delta)*IDvn-GDvn*(a*ID-c*g*Delta),
    Delta*((d*j*A+M)*H+c*(M*f+g*B*j)+c*j*(z+Q*h)),
    'terminal_endpoint_comparison')

 # Independent b-affine coordinates. t below denotes the upper endpoint b1.
 nr=Ring(('b','t','u','B','q','Q','z','c','d','f','g','h','l','j'))
 bb,t,u,BB,q,QQ,zz,cc,dd,ff,gg,hh,ll,jj=[nr.variable(v) for v in nr.names]
 AA=1+u*BB;LL=1+q;HH=1+hh*ll
 S=HH+ll*(ff-gg)
 Idb=(dd*q-bb*(dd*jj+1))*HH-bb*cc*(ff-gg)-cc*zz-cc*hh*QQ
 N5=bb*S+ll*zz-QQ
 Idupper=-t*(dd+1)*HH-t*cc*(ff-gg)-cc*zz-cc*hh*QQ
 Nupper=t*S+ll*zz-QQ
 eq(ll*Idupper+cc*Nupper,-HH*(cc*(QQ+t*ll-t)+t*ll*(dd+1-cc)),
    'upper_loss_identity')
 eq(AA*(QQ+t*ll-t),t*(AA*(ll-1)+QQ)+QQ*(AA-t),'upper_source_identity')
 eq(Nupper-N5,(t-bb)*S,'physical5_extends_to_upper')
 eq(Idupper-Idb,(bb-t)*((dd*jj+1)*HH+cc*(ff-gg))+dd*HH*(t*(jj-1)-q),
    'upper_substitution')
 # b0=L/(u+j); both threshold differences vanish after clearing u+j.
 Ithreshold=(dd*q*(u+jj)-LL*(dd*jj+1))*HH-LL*cc*(ff-gg)-cc*(zz+hh*QQ)*(u+jj)
 IV=((dd*(u*q-jj)-LL)*HH-cc*(ff-gg)*LL-cc*(zz+hh*QQ)*(u+jj))
 eq(Ithreshold,IV,'threshold_loss_clearing')
 eq(LL+BB*(u+jj),AA+q+BB*jj,'threshold_gain_clearing')
 return {'status':'PASS','exact_identities':len(checks),'labels':checks,
         'scope':'Integer polynomial identities only; written proof supplies signs and endpoint argument.'}

if __name__=='__main__':print(json.dumps(verify(),indent=2))
