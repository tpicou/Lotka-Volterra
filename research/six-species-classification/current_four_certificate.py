"""Exact common-resident four-core algebra; exploratory until written-proof audit."""
from pathlib import Path
import sys,json,hashlib
from itertools import permutations
sys.path.insert(0,str(Path(__file__).resolve().parent))
from exact_polynomials import Ring
NAMES=('c','t','delta','g','f','B','u','q','v','kappa','l0')
EXPECTED={'low':(7640,'bd069ae6d805c352f63265fb40d3dea5b4a8789ec432e36649440ae6019f4785'),'high':(2916,'40f405e2bc259f3d864e1848410d465c346e7c09b4faa1082e4a5a3c0e4d3c11')}
def require(value,label):
 if not value:raise ValueError(label)
def numerator(regime):
 ring=Ring(NAMES);c,t,delta,g,f,B,u,q,v,kappa,l0=[ring.variable(n) for n in NAMES]
 A=1+B*u;L=1+q;d=c+t+delta;D=c*L
 Z=L*t+d*u*L+d*v;H=Z+(g+f*t)*D
 if regime=='low':E=1+kappa;ln=E*l0+1;Q=A*kappa
 elif regime=='high':E=ring(1);ln=l0;Q=A*(1+kappa)
 else:raise ValueError('regime')
 HH=D*E+H*ln
 GB=D*E+ln*Z+c*Q*v
 GC=A*HH*(1+d)+c*A*f*D*E+c*g*B*D*E+c*H*Q
 I0=d*(u*q*t-u-v)-L*t;W=u*(t+1)+v
 ID=I0*HH-c*(f-g)*D*L*t*E-c*H*Q*W
 UA=A*(ln-E)+Q
 return (t+delta)*GB*GC-c*UA*ID

def det(a):
 n=len(a);out=0
 for p in permutations(range(n)):
  sign=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n));term=sign
  for i in range(n):term*=a[i][p[i]]
  out+=term
 return out

def verify_faces():
 ring=Ring(tuple('abcdefghijkl'));a,b,c,d,e,f,g,h,i,j,k,l=[ring.variable(n) for n in ring.names]
 B=[[-1,0,a,0,b,0],[0,-1,0,c,-d,0],[-e,0,-1,0,0,0],[0,-f,g,-1,0,-h],[-i,j,0,0,-1,0],[k,0,0,l,0,-1]]
 B=[[ring(v) if isinstance(v,int) else v for v in row] for row in B];r=[-sum(row) for row in B]
 A=1+a*e;L=1+b*i;M=1+a*e+b*i;BB=b*e;K=a*i;Q=b*k;HH=1+h*l;DB=L*(1+c*f)+d*j
 N1=L*(1+c*(f-g+h))+d*(j-K);T=N1-DB;ZB=(1+f-g+h)*DB-f*N1
 expectedD={7:A,27:DB,45:A*HH,57:L*HH};faces={};count=0
 def eq(left,right,label):
  nonlocal count
  require(not (left-right).terms,label);count+=1
 for support in [7,27,45,57]:
  I=[v for v in range(6) if support>>v&1];mat=[[-B[x][y] for y in I] for x in I];den=det(mat);eq(den,expectedD[support],f'determinant{support}')
  X=[ring(0) for _ in range(6)]
  for col,species in enumerate(I):
   replaced=[[r[x] if jj==col else mat[ii][jj] for jj in range(len(I))] for ii,x in enumerate(I)]
   X[species]=det(replaced)
  growth=[r[row]*den+sum(B[row][col]*X[col] for col in range(6)) for row in range(6)]
  for row in I:eq(growth[row],ring(0),f'resident{support}/{row}')
  faces[support]=(den,X,growth)
 eq(faces[7][1][1],A*(1+d-c),'Aresident1');eq(faces[7][1][2],A+BB,'Aresident2')
 eq(faces[45][1][2],HH*(A+BB),'Cresident2');eq(faces[57][1][4],HH*(L+K-j),'Dresident4')
 eq(faces[27][1][1],N1,'Bresident1');eq(faces[27][1][3],ZB,'Bresident3')
 eq(faces[27][1][4]*L,DB*(L+K)+j*T,'Bresident4')
 eq(faces[7][2][3],A*(1+h-f*(d-c))+BB*g,'extra nonpositive row')
 eq(faces[7][2][4],M+A*j*(d-c),'gainA');eq(faces[7][2][5],A*(1-l)-Q,'lossA')
 eq(-faces[27][2][2]*L,BB*j*T-M*DB,'lossB')
 eq(L*faces[27][2][5],L*DB+l*L*(ZB-DB)+Q*j*T-a*k*DB,'gainB')
 eq(faces[45][2][1],A*HH*(1+d)+c*(A*f+g*BB+h*Q),'gainC');eq(faces[45][2][4],HH*(M-A*j),'lossC')
 eq(faces[57][2][2],HH*(M+BB*j),'gainD');eq(faces[57][2][1],HH*(L+d*(j-K))+c*L*(f-g)+c*h*k*(a+b*j),'lossD')
 eq(M,A*L-BB*K,'Mdetidentity')
 eq(L*c*(ZB-DB),T*L+d*(K*DB+j*T),'Zidentity')
 return count

def verify():
 count=verify_faces();out=[]
 for regime,(expected_count,expected_hash) in EXPECTED.items():
  p=numerator(regime);terms=sorted(p.terms.items());payload=json.dumps([(list(a),int(b)) for a,b in terms],separators=(',',':'));sha=hashlib.sha256(payload.encode()).hexdigest()
  require(len(terms)==expected_count,'coefficient count');require(sha==expected_hash,'coefficient digest');require(all(c>0 for _,c in terms),'strictly positive coefficients')
  boundary=sum(1 for m,c in terms if m[NAMES.index('kappa')]==0);require(boundary>0,'high equality boundary remains strict')
  out.append({'regime':regime,'positive_coefficients':len(terms),'sha256':sha,'terms_surviving_kappa_zero':boundary})
 return {'face_and_related_identities':count,'positive_coefficients':sum(x['positive_coefficients'] for x in out),'regimes':out}
if __name__=='__main__':print(json.dumps(verify(),indent=2))
