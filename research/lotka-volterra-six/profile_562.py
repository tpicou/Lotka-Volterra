"""Literal averaged-population certificate; full proof in PROFILE-562.md."""
from pathlib import Path
from functools import lru_cache
from itertools import permutations,combinations
import sys,json
HERE=Path(__file__).resolve().parent;PUBLIC=Path(__file__).resolve().parent;sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
from check_scoped_portfolios import pattern_from_masks
KEY=(0x562909610,0x540100400)
MIDDLE=tuple(sorted(set(ss for allowed in [(26,30,58),(27,58)] for n in range(1,len(allowed)+1) for ss in combinations(allowed,n))))
FAMILIES=tuple(sorted(tuple(sorted((*ss,*tt,23,53))) for ss in MIDDLE for n in range(1,4) for tt in combinations((44,45,60),n)))
def require(ok,label):
 if not ok:raise ValueError(label)
@lru_cache(maxsize=1)
def verify():
 checks=[]
 def eq(left,right,label):
  require(not(left-right).terms,label);checks.append(label)
 ring=Ring(tuple('abcdefghijkl'));a,b,c,d,e,f,g,h,i,j,k,l=[ring.variable(v)for v in ring.names]
 mat=[[-1,0,a,0,0,-b],[0,-1,0,0,c,0],[0,0,-1,-d,0,-e],[0,f,g,-1,0,0],[h,-i,0,0,-1,-j],[0,0,0,k,l,-1]]
 mat=[[ring(v) if type(v)is int else v for v in row]for row in mat];r0=[-sum(row,ring(0))for row in mat]
 def det(mm):
  ans=ring(0)
  for pp in permutations(range(len(mm))):
   term=ring((-1)**sum(pp[ii]>pp[jj] for ii in range(len(mm))for jj in range(ii+1,len(mm))))
   for ii,jj in enumerate(pp):term*=mm[ii][jj]
   ans+=term
  return ans
 Q=1+c*i;T=h*(a*e+b)+j;Q44=1+d*g+e*g*k
 expected={23:Q,26:Q,27:Q,30:Q*(1+d*g),44:Q44,45:Q44,53:1+l*T,58:Q+j*(k*f*c+l),60:(1+d*g)*(1+j*l)+e*g*k}
 faces={}
 for mask,wanted in expected.items():
  live=[ii for ii in range(6)if mask>>ii&1];mm=[[-mat[ii][jj]for jj in live]for ii in live];den=det(mm);X=[ring(0)for _ in range(6)]
  eq(den,wanted,f'determinant{mask}')
  for col,idx in enumerate(live):X[idx]=det([[r0[row]if jj==col else mm[ii][jj]for jj in range(len(live))]for ii,row in enumerate(live)])
  G=[r0[ii]*den+sum((mat[ii][jj]*X[jj]for jj in range(6)),ring(0))for ii in range(6)]
  for ii in live:eq(G[ii],ring(0),f'resident{mask}/{ii}')
  faces[mask]=(den,X,G)
 da,xa,ga=faces[23];S=d+e;vA=h*(a*S+b)+j
 eq(xa[2],(1+S)*da,'fixed23_x2');eq(xa[0],(1+a*S+b)*da,'fixed23_x0')
 eq(xa[4]-da,vA,'fixed23_vA');eq(xa[1],da+c*vA,'fixed23_x1')
 eq(ga[3],(1+g*S)*da+f*c*vA,'fixed23_G');eq(-ga[5],(k-1)*da-l*vA,'fixed23_U')
 dc,xc,gc=faces[53];tn=xc[5]-dc;Vn=xc[4]-dc;En=-gc[3];Kn=gc[1]
 eq(tn,l*(h*a*d+i)-k,'fixed53_t');eq(Vn,h*a*d+i+T*k,'fixed53_V')
 eq(tn,-k*dc+l*Vn,'fixed53_row5');eq(xc[2]-dc,d*dc-e*tn,'fixed53_row2')
 eq(Kn,dc+c*Vn,'fixed53_K');eq(En,(f-1)*dc-g*(xc[2]-dc),'fixed53_E')
 for mask in [44,45,60]:
  dd,xd,gd=faces[mask];X=xd[2]-dd;u=xd[3]-dd;v=dd-xd[4];w=dd-xd[5]
  eq(u,g*X-f*dd,f'terminal{mask}_row3');eq(X,-d*u+e*w,f'terminal{mask}_row2')
  eq(l*v,w+k*u,f'terminal{mask}_row5');eq(gd[1],dd-c*v,f'terminal{mask}_row1')
  eq((1+d*g+e*g*k)*w,l*v*(1+d*g)+k*f*dd,f'terminal{mask}_positive_w')
  eq((1+d*g)*X,d*f*dd+e*w,f'terminal{mask}_positive_X')
  eq(gd[4],h*(xd[0]-dd)+i*dd+v+j*w,f'terminal{mask}_row4')
  eq(gd[0],dd-xd[0]+a*X+b*w,f'terminal{mask}_row0')
  delta=X*dc-(xc[2]-dc)*dd;W=tn*dd+w*dc
  eq(g*delta,En*dd+xd[3]*dc,f'terminal{mask}_delta')
  eq(e*W,delta+d*xd[3]*dc,f'terminal{mask}_W')
  eq(h*(xc[0]*dd-xd[0]*dc),Vn*dd+v*dc+j*W-gd[4]*dc,f'terminal{mask}_x0_separation')
  eq(gd[0]*dc,xc[0]*dd-xd[0]*dc+a*delta+b*W,f'terminal{mask}_gain_comparison')
  eq(v*Kn-(-gd[1])*Vn,dc*v+dd*Vn,f'terminal{mask}_ratio_gap')
 for mask in [26,30,58]:
  db,xb,gb=faces[mask];zeta=db-xb[2];tau=db-xb[5];uB=xb[3]-db;yB=xb[4]-db
  eq(uB,f*c*yB-g*zeta,f'middle{mask}_row3')
  eq(gb[2],zeta-d*uB+e*tau,f'middle{mask}_row2')
  eq(-gb[0],a*zeta-b*tau-db,f'middle{mask}_loss0')
  eq(gb[5],tau+k*uB+l*yB,f'middle{mask}_gain5')
 db,xb,gb=faces[58];w58=db-xb[5];y58=xb[4]-db;u58=xb[3]-db
 eq(Q*y58,j*w58-h*db,'middle58_row4')
 eq(xb[1],db+c*y58,'middle58_physical1')
 eq(u58,f*c*y58-g*db,'middle58_row3_again')
 eq(-w58,k*u58+l*y58,'middle58_row5')
 eq(gb[2],db-d*u58+e*w58,'middle58_gain2')
 eq(-gb[0],(a-1)*db-b*w58,'middle58_loss0')
 db,xb,gb=faces[27];u27=xb[3]-db;y27=xb[4]-db
 eq(-gb[2],d*u27-(1+e)*db,'middle27_loss2')
 eq(u27,f*c*y27-g*db,'middle27_row3')
 eq(gb[5],db+k*u27+l*y27,'middle27_gain5')
 # Elementary positive product rearrangements used after the literal signs.
 ring=Ring(('G','tau','k','uB','g','zeta','w','u','S','d','e','Z','K58','u27'))
 G,tau,k,uB,g,zeta,w,u,S,d,e,Z,K58,u27=[ring.variable(v)for v in ring.names]
 eq(G*(tau+k*uB)-g*zeta*(w+k*u),G*tau+k*(G*uB-g*zeta*(1+u))+g*zeta*(k-w),'first_product_gap')
 eq(G*K58*(1+k*u27)-g*Z*(w+k*u),G*K58+k*(G*K58*u27-g*Z*(1+u))+g*Z*(k-w),'second_product_gap')
 eq((d+e)*(zeta+e*tau)-zeta*(d+e),(d+e)*e*tau,'positive_middle_bound')
 require(pattern_from_masks(*KEY)=='-0+00-/0-00+0/00--0-/0++-00/+-00--/000++-','literal canonical binding')
 require(len(FAMILIES)==63 and len(set(FAMILIES))==63,'exact63families')
 return dict(status='PASS',exact_identities=len(checks),labels=checks,key=f'{KEY[0]:x}:{KEY[1]:x}',families=FAMILIES)
def eligible(key,active,record):
 if type(key)is not tuple or key!=KEY or any(type(v)is not int for v in key):return False
 if not isinstance(active,(tuple,list)) or any(type(v)is not int for v in active) or tuple(active)not in FAMILIES:return False
 if not isinstance(record,(tuple,list)) or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope)is not int or not 0<=scope<1<<64:return False
 if any(not isinstance(z,(tuple,list)) or len(z)!=6 for z in (hi,lo)):return False
 if any(type(v)is not int or not 0<=v<1<<64 for z in (hi,lo)for v in z):return False
 if any(a&b for a,b in zip(hi,lo)):return False
 if any(not(scope>>ss&1)for ss in active):return False
 if any(not(hi[ii]>>(ss^(1<<ii))&1)for ss in active for ii in range(6)if ss>>ii&1):return False
 return True
def excludes(key,active,record):
 if not eligible(key,active,record):return False
 verify();return True
if __name__=='__main__':
 out=verify();Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n');print('PASS',out['exact_identities'],'identities',len(FAMILIES),'families')
