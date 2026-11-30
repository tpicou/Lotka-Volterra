"""Independent exact replay of the positive-input nested-source endpoint."""
from pathlib import Path
import sys,json,hashlib,time
HERE=Path(__file__).resolve().parent
PUBLIC=Path(__file__).resolve().parent
sys.path.insert(0,str(PUBLIC))
from packed_polynomials import Poly,variables,decode,self_check
NAMES=('c','delta','g','f','B','u','q','nu','w','n','l0')
EXPECTED=(3100926,'ab6e1530f00c032e43275b1ed8ac23aa2d55f0eb655912cec16cb69723858ce8')
def require(x,m):
 if not x:raise ValueError(m)
def numerator():
 c,delta,g,f,B,u,q,nu,w,n,l0=variables()
 A=1+B*u;L=1+q;M=A+q;J=M+A*nu;T=A*(M+L*w);Dt=B*J
 Dnum=(c+n+delta)*Dt+T;D=B*Dt*c
 Z=B*T+n*B*Dt+Dnum*(A+w);HH=Z+g*D+f*T*B*c
 l=1+l0;C=c+n*l
 PE=(c+n)*f*M*A*Dt*D+J*(c+n)*g*B*Dt*D+(M*Dt+J*Dnum)*A*(D+HH)
 GD=A*M+B*J;H=D+HH*l
 GB=D+l*Z
 GC=A*H*(Dt+Dnum)+C*(f*A+g*B)*D*Dt
 I0=Dnum*(A*u*q-J)-A*Dt*L
 ID=I0*H-C*(f-g)*A*Dt*L*D
 UE=l0*(f*Dnum*A-g*B*Dt)*D
 return PE*GD*GB*GC-UE*w*nu*ID*A**2*D
def verify():
 start=time.time();checks=self_check();p=numerator();require(len(p.terms)==EXPECTED[0],'termcount')
 sha=hashlib.sha256();sha.update(b'[')
 for index,m in enumerate(sorted(p.terms)):
  c=p.terms[m];require(c>0,'strictly positive coefficient')
  if index:sha.update(b',')
  sha.update(('['+json.dumps(decode(m),separators=(',',':'))+','+str(c)+']').encode())
 sha.update(b']');require(sha.hexdigest()==EXPECTED[1],'independent coefficient digest')
 return {'status':'passed','independent_engine':'standard-library carry-checked packed integer polynomial ring','positive_coefficients':len(p.terms),'sha256':sha.hexdigest(),'self_checks':checks,'maximum_degrees':p.degrees,'seconds':round(time.time()-start,3)}
if __name__=='__main__':
 out=verify();out['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
 (HERE/'gain-nested-endpoint-replay.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))

