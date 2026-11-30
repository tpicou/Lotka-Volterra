"""Exact source and terminal identities for the four root0 support families."""
from pathlib import Path
from itertools import permutations
from functools import lru_cache
import sys,json,hashlib
HERE=Path(__file__).resolve().parent
PUBLIC=Path(__file__).resolve().parent;sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
KEY=(0x464198a30,0x20190020)
FAMILIES=((26,37,43,60),(26,30,37,43,60),(26,37,39,43,60),(26,30,37,39,43,60))
HIGH=((2,26),(0,60),(4,43),(1,37));LOW=((5,26),(3,37))
def require(x,m):
 if not x:raise ValueError(m)
def identities():
 ring=Ring(tuple('abcdefghijln'));a,b,c,d,e,f,g,h,i,j,l,n=[ring.variable(v) for v in ring.names]
 mat=[[-1,0,a,0,b,0],[0,-1,0,c,-d,n],[-e,0,-1,0,0,0],[0,-f,g,-1,0,-h],[-i,j,0,0,-1,0],[0,0,0,l,0,-1]]
 mat=[[ring(v) if type(v) is int else v for v in row] for row in mat];r=[-sum(row,ring(0)) for row in mat]
 def det(M):
  out=ring(0)
  for p in permutations(range(len(M))):
   t=ring((-1)**sum(p[ii]>p[jj] for ii in range(len(p)) for jj in range(ii+1,len(p))))
   for ii,jj in enumerate(p):t*=M[ii][jj]
   out+=t
  return out
 checks=[]
 def eq(x,y,label):
  require(not(x-y).terms,label);checks.append(label)
 A=1+a*e;L=1+b*i;M=A+b*i;B=b*e;H=1+h*l;C=c+n*l;Delta=a+b*j-L
 D23=M+A*j*d;NGA=M+A*j*(d-c-n)
 Vn=A*f*d-g*B;wn=A*(f*(d-c-n)-1-h)-g*B
 PEn=(c+n)*f*M+j*(c+n)*g*B+D23*(1+h)
 GD=1+e;ID=(d*(i-j)-1)*H-C*(f-g)
 GDvN=M+B*j;IDvN=L*ID+d*i*Delta*H
 faces={}
 for support in [23,60]:
  live=[row for row in range(6) if support>>row&1];mm=[[-mat[row][col] for col in live] for row in live];den=det(mm);X=[ring(0) for _ in range(6)]
  for col,species in enumerate(live):X[species]=det([[r[row] if jj==col else mm[ii][jj] for jj in range(len(live))] for ii,row in enumerate(live)])
  growth=[r[row]*den+sum((mat[row][col]*X[col] for col in range(6)),ring(0)) for row in range(6)]
  for row in live:eq(growth[row],ring(0),f'resident{support}/{row}')
  faces[support]=(den,X,growth)
 eq(faces[23][0],D23,'detY');eq(faces[23][1][4],NGA,'theta_numerator')
 eq(faces[23][2][3],PEn,'positive_g3Y');eq(faces[23][2][5],(1-l)*D23,'constant_source_loss')
 eq(-wn*D23+NGA*Vn,A*PEn,'source_affine_growth')
 eq(NGA*Vn-wn*D23,A*PEn,'source_endpoint_gain')
 eq(D23-NGA,A*j*(c+n),'theta_less_one')
 eq(faces[60][0],H,'detE')
 eq(faces[60][1][2],H*GD,'E_resident2')
 eq(faces[60][1][4],H*(1+i-j),'E_resident4')
 eq(faces[60][1][3],H+f-g+g*GD,'E_resident3')
 eq(faces[60][1][5],H+l*(f-g)+l*g*GD,'E_resident5')
 eq(faces[60][2][0],H*(-Delta+a*GD),'terminal_growth0')
 eq(-Delta+a*GD,M-b*j,'positive_terminal_endpoint_gain')
 eq(faces[60][2][1],-ID+C*g*GD,'terminal_loss_change')
 terminal_gain=a*GD-Delta;terminal_loss=a*ID-C*g*Delta
 eq(terminal_gain*IDvN-GDvN*terminal_loss,Delta*((d*j*A+M)*H+C*(M*f+g*B*j)),'terminal_endpoint_ratio')
 return {'exact_identities':len(checks),'labels':checks}
@lru_cache(maxsize=1)
def verify():
 import d56_transfer
 from gain_nested_endpoint import verify as endpoint
 return {'new_identities':identities(),'terminal_and_old_four_dependency':d56_transfer.verify(),'source_endpoint':endpoint()}
def excludes(key,active,record):
 if not isinstance(key,tuple) or len(key)!=2 or any(type(v) is not int for v in key) or key!=KEY:return False
 if not isinstance(active,(tuple,list)) or any(type(v) is not int for v in active) or tuple(active) not in FAMILIES:return False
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
 if 39 in active and not(hi[3]>>39&1):return False
 return True
if __name__=='__main__':
 out=identities();out['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
 (Path(__file__).with_suffix('.json')).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))

