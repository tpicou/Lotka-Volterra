"""Two exact transfers of the persistent four-core inequality."""
import json,hashlib
from current_four_certificate import Ring,require,det
NAMES=('c','t','delta','g','f','B','u','q','v','m','l0')
EXPECTED={'inhibit_common':(3453,'d2498c75b72672aab788a42db08d7f68527996de80e928c0b3c582a86af8c319'),'gain_five':(6136,'bac080b67ce8fc2c3716815aff0480f544d9faa2359d000949ddae518c40b4e0')}
def numerator(kind):
 ring=Ring(NAMES);c,t,delta,g,f,B,u,q,v,m,l0=[ring.variable(n) for n in NAMES]
 A=1+B*u;L=1+q;D=c*L;ell=1+l0
 d=c+t+delta+(m if kind=='gain_five' else 0)
 Z=L*(t+(m if kind=='gain_five' else 0))+d*u*L+d*v
 H=Z+(g+f*t)*D+(m*v*c if kind=='inhibit_common' else 0);HH=D+H*ell
 GB=D+ell*Z;I0=d*(u*q*t-u-v)-L*t;W=u*(t+1)+v
 if kind=='inhibit_common':
  GC=A*HH*(1+d)+c*A*f*D+c*g*B*D+c*m*D
  ID=I0*HH-c*(f-g)*D*L*t-c*m*D*W
 elif kind=='gain_five':
  GC=A*HH*(1+d)+(c+m*ell)*(A*f+g*B)*D
  ID=I0*HH-(c+m*ell)*(f-g)*D*L*t
 else:raise ValueError(kind)
 return (t+delta)*GB*GC-c*A*l0*ID

def verify_faces(kind):
 ring=Ring(tuple('abcdefghijklmn'));a,b,c,d,e,f,g,h,i,j,k,l,m,n=[ring.variable(x) for x in ring.names]
 zero=ring(0);m=m if kind=='inhibit_common' else zero;n=n if kind=='gain_five' else zero
 B=[[-1,0,a,0,b,0],[0,-1,0,c,-d,n],[-e,0,-1,0,0,0],[-m,-f,g,-1,0,-h],[-i,j,0,0,-1,0],[0,0,0,l,0,-1]]
 B=[[ring(v) if isinstance(v,int) else v for v in row] for row in B];r=[-sum(row) for row in B]
 A=1+a*e;L=1+b*i;M=1+a*e+b*i;BB=b*e;K=a*i;HH=1+h*l;DB=L*(1+c*f)+d*j+c*m*b*j
 expectedD={7:A,27:DB,45:A*HH,57:L*HH};faces={};count=0
 def eq(left,right,label):
  nonlocal count
  require(not (left-right).terms,kind+':'+label);count+=1
 for support in [7,27,45,57]:
  I=[v for v in range(6) if support>>v&1];mat=[[-B[x][y] for y in I] for x in I];den=det(mat);eq(den,expectedD[support],f'determinant{support}')
  X=[ring(0) for _ in range(6)]
  for col,species in enumerate(I):X[species]=det([[r[x] if jj==col else mat[ii][jj] for jj in range(len(I))] for ii,x in enumerate(I)])
  growth=[r[row]*den+sum(B[row][col]*X[col] for col in range(6)) for row in range(6)]
  for row in I:eq(growth[row],zero,f'resident{support}/{row}')
  faces[support]=(den,X,growth)
 T=faces[27][1][1]-DB;ZB=faces[27][1][3]
 eq(faces[7][1][1],A*(1+d-c-n),'Aresident1');eq(faces[7][1][2],A+BB,'Aresident2')
 eq(faces[45][1][2],HH*(A+BB),'Cresident2');eq(faces[57][1][4],HH*(L+K-j),'Dresident4')
 eq(faces[7][2][3],A*(1+h-f*(d-c-n))+BB*g+m*b,'extra weak row')
 eq(faces[7][2][4],M+A*j*(d-c-n),'gainA');eq(faces[7][2][5],A*(1-l),'lossA')
 eq(-faces[27][2][2]*L,BB*j*T-M*DB,'lossB');eq(faces[27][2][5],DB+l*(ZB-DB),'gainB')
 eq(faces[45][2][1],A*HH*(1+d)+(c+n*l)*(A*f+g*BB)+c*m*b,'gainC');eq(faces[45][2][4],HH*(M-A*j),'lossC')
 eq(faces[57][2][2],HH*(M+BB*j),'gainD');eq(faces[57][2][1],HH*(L+d*(j-K))+(c+n*l)*L*(f-g)+c*m*(a+b*j),'lossD')
 eq(L*c*(ZB-DB),T*L+d*(K*DB+j*T)+n*L*DB,'Zidentity')
 eq(L*((h-g)*DB-f*T-(ZB-DB)),m*(b*j*T-a*DB),'hidentity')
 return count

def verify():
 out=[]
 for kind,(count,digest) in EXPECTED.items():
  identities=verify_faces(kind);p=numerator(kind);terms=sorted(p.terms.items());payload=json.dumps([(list(a),int(b)) for a,b in terms],separators=(',',':'));sha=hashlib.sha256(payload.encode()).hexdigest()
  require(len(terms)==count and sha==digest,'coefficient agreement');require(all(c>0 for m,c in terms),'positive coefficients');out.append({'kind':kind,'identities':identities,'positive_coefficients':count,'sha256':sha})
 return out
if __name__=='__main__':print(json.dumps(verify(),indent=2))
