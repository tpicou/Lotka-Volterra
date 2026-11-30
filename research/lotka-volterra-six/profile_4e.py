"""Exact local 4e endpoint certificate: see CORE/EXTENDED/SOURCE53-4E.md."""
from pathlib import Path
from functools import lru_cache
from itertools import permutations,combinations
import sys,json
HERE=Path(__file__).resolve().parent
PUBLIC=Path(__file__).resolve().parent;sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
from check_scoped_portfolios import pattern_from_masks
KEY=(0x4e4509620,0x440500400)
SOURCE_OPTIONS=tuple(sorted(set(ss for allowed in [(37,39,45),(37,39,53)] for n in range(1,4) for ss in combinations(allowed,n))))
TERMINAL=(28,29,60)
FAMILIES=tuple(sorted(tuple(sorted((*ss,*tt,43,58))) for ss in SOURCE_OPTIONS for n in range(1,4) for tt in combinations(TERMINAL,n)))
def require(ok,label):
 if not ok:raise ValueError(label)
@lru_cache(maxsize=1)
def verify():
 checks=[]
 def eq(left,right,label):
  require(not(left-right).terms,label);checks.append(label)
 ring=Ring(tuple('abcdefghijkl'));a,b,c,d,e,f,g,h,i,j,k,l=[ring.variable(v) for v in ring.names]
 rows=[[-1,0,a,0,0,-b],[0,-1,0,0,0,c],[0,0,-1,-d,e,0],[0,f,g,-1,0,0],[0,-h,0,-i,-1,-j],[k,0,0,0,l,-1]]
 rows=[[ring(v) if type(v)is int else v for v in row]for row in rows];r0=[-sum(row,ring(0)) for row in rows]
 def det(mat):
  ans=ring(0)
  for pp in permutations(range(len(mat))):
   term=ring((-1)**sum(pp[ii]>pp[jj] for ii in range(len(mat)) for jj in range(ii+1,len(mat))))
   for ii,jj in enumerate(pp):term*=mat[ii][jj]
   ans+=term
  return ans
 D=1+b*k;J=c*h+i*c*f+j;Q=1+d*g+e*i*g
 expected={28:Q,29:Q,37:D,39:D,43:D,45:D*(1+d*g),53:D+j*(l+a*e*k),58:1+l*J,60:(1+d*g)*(1+j*l)+e*i*g}
 faces={}
 for mask,wanted in expected.items():
  live=[ii for ii in range(6) if mask>>ii&1];mm=[[-rows[ii][jj] for jj in live]for ii in live];den=det(mm);X=[ring(0)for _ in range(6)]
  eq(den,wanted,f'determinant{mask}')
  for col,idx in enumerate(live):X[idx]=det([[r0[row] if jj==col else mm[ii][jj]for jj in range(len(live))]for ii,row in enumerate(live)])
  G=[r0[ii]*den+sum((rows[ii][jj]*X[jj]for jj in range(6)),ring(0))for ii in range(6)]
  for ii in live:eq(G[ii],ring(0),f'resident{mask}/{ii}')
  faces[mask]=(den,X,G)
 den,X,G=faces[43]
 eq(X[1],D-c*(k*a+l),'middle43_x1');eq(X[3],D*(1-g)-c*f*(k*a+l),'middle43_x3')
 eq(G[4],D*(1+i*g)+J*(k*a+l),'middle43_positive4');eq(-G[2],D*(e-1-d*g)-d*c*f*(k*a+l),'middle43_loss2')
 for mask in [37,39,45]:
  den,X,G=faces[mask];Hn=den-X[3];sn=X[2]-den;An=X[5]-den
  eq(sn,d*Hn-e*den,f'source{mask}_shift2');eq(D*An,k*a*sn-l*den,f'source{mask}_shift5')
  eq(G[1],den+c*An-X[1],f'source{mask}_gain1')
  eq(G[3],Hn-f*den+f*X[1]+g*sn,f'source{mask}_growth3')
  eq(-G[4],j*An-(1+h)*den-i*Hn+h*X[1],f'source{mask}_loss4')
  eq(j*G[1]+c*G[4],(j+c+c*h)*den+c*i*Hn-(j+c*h)*X[1],f'source{mask}_ratio')
  eq(d*(Hn+g*sn),e*den+(1+d*g)*sn,f'source{mask}_df')
  if mask==45:eq((1+d*g)*Hn,(f+e*g)*den,'source45_positiveH')
  else:eq(Hn,den,f'source{mask}_Hone')
 for mask in [28,29,60]:
  den,X,G=faces[mask];xn=X[2]-den;un=X[3]-den;vn=X[4]-den;wn=den-X[5]
  eq(un,g*xn-f*den,f'terminal{mask}_row3');eq(xn,-d*un+e*vn,f'terminal{mask}_row2')
  eq(vn,h*den-i*un+j*wn,f'terminal{mask}_row4');eq(G[1],den-c*wn,f'terminal{mask}_loss1')
  eq(G[5],k*X[0]+l*vn+wn-k*den,f'terminal{mask}_row5')
  eq(k*G[0]+G[5],k*a*xn+l*vn+D*wn,f'terminal{mask}_corrected_row0')
  eq(Q*vn,(1+d*g)*(h*den+j*wn)+i*f*den,f'terminal{mask}_positivev')
 den,X,G=faces[58]
 eq(X[5]-den,l*i*g-k,'face58_t');eq(X[4]-den,i*g+J*k,'face58_V')
 eq(G[2],(1+d*g)*den-d*c*f*(l*i*g-k)+e*(i*g+J*k),'face58_K')
 eq(-k*G[0],k*a*den+D*(l*i*g-k)-l*(i*g+J*k),'face58_scaled_I')
 den,X,G=faces[53];s=d-e;Un=j*(k*a*s-l)-D*(1+h+i)
 eq((D+j*(k*a*e+l))*X[4],-Un*den,'source53_beta')
 eq(D*G[1],(D+c*(k*a*s-l))*den+c*(k*a*e+l)*X[4],'source53_gain1')
 eq(D*G[3],D*(1-f+g*s)*den+D*g*e*X[4],'source53_growth3')
 require(all(v>0 for v in G[1].terms.values()),'source53 strictly positive row1 numerator')
 eq(-faces[39][2][4],(j+c*h)*(k*a*s-l)-D*(1+i),'source39_loss4')

 # Polynomial endpoint identities, with the actual resident equations retained
 # explicitly as remainders where needed.
 ring=Ring(('c','d','e','f','g','h','i','alpha','l','q','p','X','w'))
 c,d,e,f,g,h,i,alpha,l,q,p,X,w=[ring.variable(v)for v in ring.names]
 j=c*alpha;J=c*(h+i*f+alpha);r=c*q;z=c*p;M=c*w-1;N=h+i*f+alpha;u=g*X-f;v=h-i*u+j*w;k0=l*v+w
 Knum=(1+d*g)*(1+l*J)-d*c*f*(l*i*g-k0)+e*(i*g+J*k0)
 Kconst=1+d*g+d*c*f*w+e*i*g+e*J*w;Khat=N*(1+X)+d*((h+alpha)*g*(1+X)+alpha*f*M)
 eq(Knum-Kconst-l*c*Khat,l*J*(e*v-X-d*u),'affine_K_resident_remainder')
 Inum=q*(1+l*J)+(l*i*g-k0)-p*(i*g+J*k0);Iconst=q-w-p*i*g-p*J*w;Ihat=N*(r-z*v)+i*g-v
 eq(Inum,Iconst+l*Ihat,'affine_I');eq(1+i*g+N*(r+z)-Ihat,(1+v)*(1+N*z),'endpoint_B_minus_I')
 eq(c*(q*X+p*v+w),r*X+z*v+1+M,'normalized_L')

 ring=Ring(('e','s','f','g','h','i','alpha','r','z','M'))
 e,s,f,g,h,i,alpha,r,z,M=[ring.variable(v)for v in ring.names]
 d=e+s;T=h+alpha;N=T+i*f;Q=1+d*g+e*i*g;vbar_num=N+d*g*T;ubar_num=e*g*T-f
 eq(vbar_num,T*Q-i*ubar_num,'zero_M_resident_relation')
 eq(((h+alpha*(1+M))*(1+d*g)+i*f)-vbar_num,alpha*(1+d*g)*M,'zero_M_v_difference')
 eq(N*r+i*g-(T+i),-(1-r)*T+i*(f*r+g-1),'negative_ubar_endpoint')
 F=f-1-g*s;eq(Q+ubar_num,e*g*(1+i+T)-F,'forced_f_bound')
 P0=1+g*s;U=alpha*(r*s-z)-1-h-i;Dsrc=1+alpha*(r*e+z);C0num=f*(1+i)+T*P0;C1num=T*g*e-f
 eq(Dsrc*C0num-U*C1num,alpha*f*(r*(d+e*i)+z*i)+alpha*T*(r*e+z*(1+d*g))+alpha*P0-h*F+T*g*e*(1+i+h),'source53_endpoint_compensation')
 eq(T*(1+i+h)-h*(1+i+T),alpha*(1+i),'source53_positive_gap')
 require(pattern_from_masks(*KEY)=='-0+00-/0-000+/00--+0/0++-00/0-0---/+000+-','literal canonical binding')
 require(len(FAMILIES)==77 and len(set(FAMILIES))==77,'exact77families')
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
