"""Uniform actual-face certificate for ROOT2-SHARED.md; strict exact-family dispatch."""
from pathlib import Path
from itertools import permutations
from functools import lru_cache
import sys,json,hashlib
HERE=Path(__file__).resolve().parent
PUBLIC=Path(__file__).resolve().parent;sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
SPECS={
 (0x1c9528c10,0x180408010):(((21,51,58,60),(21,23,51,58,60)),((1,21),(3,51),(0,60),(2,58)),((5,21),)),
 (0x589528c10,0x580408010):(((21,51,58,60),(21,23,51,58,60)),((1,21),(3,51),(0,60),(2,58)),((5,21),)),
 (0x464198a30,0x20190020):(((37,43,58,60),(37,39,43,58,60)),((1,37),(4,43),(0,60),(2,58)),((3,37),)),
}
def require(x,m):
 if not x:raise ValueError(m)
def verify():
 checks=[]
 def eq(x,y,label):
  require(not(x-y).terms,label);checks.append(label)
 ring=Ring(('a','b','c','d','f','g','h','i','j','k','l','eta','eps','mu'))
 a,b,c,d,f,g,h,i,j,k,l,eta,eps,mu=[ring.variable(v) for v in ring.names]
 mat=[[-1,-a,0,-mu,b,-c],[d,-1,0,eta,0,0],[0,0,-1,-f,0,g],[0,0,h,-1,i,0],[0,0,0,-j,-1,0],[k,eps,-l,0,0,-1]]
 mat=[[ring(v) if type(v) is int else v for v in row] for row in mat];r=[-sum(row,ring(0)) for row in mat]
 def det(M):
  out=ring(0)
  for p in permutations(range(len(M))):
   t=ring((-1)**sum(p[ii]>p[jj] for ii in range(len(p)) for jj in range(ii+1,len(p))))
   for ii,jj in enumerate(p):t*=M[ii][jj]
   out+=t
  return out
 P=1+i*j;D0=1+c*k;D1=1+a*d;DC=D0*(1+f*h)+g*(l+k*mu*h);x=1+f-g
 UN=D0*f*i+g*(k*(a-b+mu*i)-eps);ZN=h*UN-i*DC;ABN=a*DC-mu*ZN
 Knum=k+d*eps;Rnum=Knum*mu+eta*(a*k-eps)
 expected={7:D1,23:D1,27:D1*P,45:DC,57:D0*P};faces={}
 for support in [7,23,27,45,57]:
  live=[row for row in range(6) if support>>row&1];mm=[[-mat[row][col] for col in live] for row in live];den=det(mm);X=[ring(0) for _ in range(6)]
  eq(den,expected[support],f'determinant{support}')
  for col,species in enumerate(live):X[species]=det([[r[row] if jj==col else mm[ii][jj] for jj in range(len(live))] for ii,row in enumerate(live)])
  growth=[r[row]*den+sum((mat[row][col]*X[col] for col in range(6)),ring(0)) for row in range(6)]
  for row in live:eq(growth[row],ring(0),f'resident{support}/{row}')
  faces[support]=(den,X,growth)
 XA=faces[7][1];XB=faces[27][1];XC=faces[45][1];XD=faces[57][1];XY=faces[23][1]
 eq(XA[2],x*D1,'x2_A');eq(XA[0],D1+c-b+mu+a*eta,'x0_A');eq(XA[1],D1+d*(c-b+mu)-eta,'x1_A')
 eq(XB[3],D1*(P-h),'x3_B');eq(XB[4],D1*(P+j*h),'x4_B')
 eq(XB[0],D1*P+c*P+(mu+a*eta+b*j)*h,'x0_B');eq(XB[1],D1*P+d*(c*P+(mu+b*j)*h)-eta*h,'x1_B')
 eq(XC[2],DC+UN,'x2_C');eq(XC[3],DC+ZN,'x3_C')
 eq(D0*XC[0],DC*(D0+a-b+c*eps)+c*l*UN-mu*ZN,'x0_C')
 eq(D0*XC[5],DC*(D0+k*(a-b)-eps)-l*UN-k*mu*ZN,'x5_C')
 eq(XD[3],D0*(P-h),'x3_D');eq(XD[4],D0*(P+j*h),'x4_D')
 eq(XD[0],D0*P+a*P+(mu+b*j)*h+c*(eps-l)*P,'x0_D')
 eq(XD[5],D0*P+(l-eps)*P+k*(a*P+(mu+b*j)*h),'x5_D')
 eq(faces[7][2][4],(1+j)*D1,'gain_A')
 eq(-faces[7][2][5],D1*(l*(x-1)-1)-Knum*(c-b)-Rnum,'loss_A')
 eq(-faces[27][2][2],D1*(f*(P-h)-x*P),'loss_B')
 eq(faces[27][2][5],(1+l)*D1*P+Knum*(c*P+b*j*h)+Rnum*h,'gain_B')
 eq(D0*faces[45][2][1],D0*DC+d*(DC*(a-b+c*eps)+c*l*UN-mu*ZN)+eta*D0*ZN,'gain_C')
 eq(-faces[45][2][4],j*ZN-DC,'loss_C')
 eq(faces[57][2][2],D0*(x*P-f*(P-h))+g*XD[5],'gain_D')
 eq(-faces[57][2][1],-D0*P+d*(c*(l-eps)*P-a*P-(mu+b*j)*h)+eta*h*D0,'loss_D')
 eq(faces[7][2][3],D1*(1-i+h*(x-1)),'weak_A')
 eq(g*(k*(ABN-b*DC)-eps*DC),D0*(UN+f*ZN)+g*l*UN,'positive_abar_minus_b')
 eq(faces[57][2][2]*DC,D0*P*(DC+UN)+f*D0*(P*XC[3]-(P-h)*DC)+g*(P*l*(DC+UN)+k*b*(P+j*h)*DC+k*mu*(P*ZN+h*DC)),'large_gain_D')
 eq(XY[2],x*D1,'x2_Y');eq(XY[4],(1+j)*D1,'x4_Y')
 eq(faces[23][2][3],D1*(P+h*(x-1)),'positive_g3_Y')
 eq(faces[23][2][5]-faces[7][2][5],Knum*b*(1+j),'source_loss_change')
 eq(faces[23][2][3]-faces[7][2][3],D1*i*(1+j),'source_row3_change')
 weak=i-1-h*(x-1)
 eq(i*(1+j)-weak,P+h*(x-1),'source_effective_gain_endpoint')
 eq(P+h*(x-1),(P-h)+h*x,'strict_effective_gain_bound')
 # Independent indeterminates for the remaining ordered comparison identities.
 ring=Ring(('abar','b','c','d','eps','k','l','j','x','U','H','eta','mu','Z','E'))
 abar,b,c,d,eps,k,l,j,x,U,H,eta,mu,Z,E=[ring.variable(v) for v in ring.names]
 D0=1+c*k;W=1+j*H;Ca0=c-b;Cb0=c+b*j*H
 CN0=D0+d*(abar-b+c*eps+c*l*U);IN0=-D0+d*(c*(l-eps)-abar-b*j*H)
 CN=CN0+eta*D0*Z;IN=IN0-d*mu*(Z+H)+eta*D0*H
 eq(CN0*Cb0+IN0*Ca0,b*W*(D0+d*(abar-c+c*eps))+d*c*l*((1+U)*c+b*(U*j*H-1)),'positive_Sbar')
 eq(Z*Cb0+H*Ca0,c*(Z+H)+b*H*(j*Z-1),'positive_eta_S_increment')
 eq(CN*(Cb0+E*H)+IN*(Ca0+E),CN0*Cb0+IN0*Ca0+eta*D0*(Z*Cb0+H*Ca0)-d*mu*(Z+H)*Ca0+E*(H*CN+IN),'S_optional_edge_decomposition')
 eq(CN0-IN0*(x-1),D0*x+d*(abar*x-b+b*(x-1)*j*H+c*eps*x+c*l*(1+U-x)),'positive_Gbar_minus_Ibar_times_xminus1')
 eq(CN-IN*(x-1),CN0-IN0*(x-1)+d*mu*(Z+H)*(x-1)+eta*D0*(Z-H*(x-1)),'optional_edge_G_minus_I_decomposition')
 # The final source comparison is linear in an arbitrary positive K.
 ring2=Ring(('GC','ID','l','x','K','Ca','Cb'))
 GC,ID,ll,xx,K,Ca,Cb=[ring2.variable(v) for v in ring2.names]
 eq(GC*(1+ll+K*Cb)-ID*(ll*(xx-1)-1-K*Ca),GC*(1+ll)+ID*(1-ll*(xx-1))+K*(GC*Cb+ID*Ca),'two_row_gap_decomposition')
 return {'exact_identities':len(checks),'labels':checks}
verify=lru_cache(maxsize=1)(verify)
def excludes(key,active,record):
 if not isinstance(key,tuple) or len(key)!=2 or any(type(v) is not int for v in key) or key not in SPECS:return False
 families,highguards,lowguards=SPECS[key]
 if not isinstance(active,(tuple,list)) or any(type(v) is not int for v in active) or tuple(active) not in families:return False
 if not isinstance(record,(tuple,list)) or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope) is not int or not 0<=scope<1<<64:return False
 if any(not isinstance(z,(tuple,list)) or len(z)!=6 for z in [hi,lo]):return False
 if any(type(v) is not int or not 0<=v<1<<64 for z in [hi,lo] for v in z):return False
 if any(a&b for a,b in zip(hi,lo)):return False
 if any(not(scope>>s&1) for s in active):return False
 if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
 if any(not(hi[i]>>s&1) for i,s in highguards):return False
 if any(not(lo[i]>>s&1) for i,s in lowguards):return False
 return True
def certifies(key,active,record):
 if not excludes(key,active,record):return False
 verify();return True
if __name__=='__main__':
 report=verify();report['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
 Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))

