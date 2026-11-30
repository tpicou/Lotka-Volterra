"""Exact m=0 positive row4<-0 extension; see COUPLED-T.md."""
from pathlib import Path
from functools import lru_cache
from itertools import permutations,product
import sys,json,hashlib
HERE=Path(__file__).resolve().parent
PUBLIC=Path(__file__).resolve().parent;sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks
F41=((22,41,51,60),(22,23,41,51,60),(22,41,45,51,60),(22,23,41,45,51,60),(41,51,54,60),(41,45,51,54,60))
F57=((22,51,57,60),(22,23,51,57,60),(51,54,57,60))
ALLOWED=(22,23,41,45,51,54,57,60)
def require(ok,label):
 if not ok:raise ValueError(label)
def mapmask(s,p):return sum(1<<p[i]for i in range(6)if s>>i&1)
@lru_cache(maxsize=1)
def bindings():
 out={}
 for n,o in product((False,True),repeat=2):
  rows=['-0000-','0-00++','00-+0-','00--+'+('-'if n else'0'),'+-'+('-'if o else'0')+'---','+0+00-']
  key=canonical_masks(rows);target=pattern_from_masks(*key).split('/')
  p=next(pp for pp in permutations(range(6))if all(rows[i][j]==target[pp[i]][pp[j]]for i in range(6)for j in range(6)))
  out[key]={'n':n,'o':o,'t':True,'m':False,'profile_to_canonical':p,'pattern':'/'.join(target),
   'families41':tuple(tuple(sorted(mapmask(s,p)for s in fam))for fam in F41),
   'families57':tuple(tuple(sorted(mapmask(s,p)for s in fam))for fam in F57),
   'allowed':tuple(mapmask(s,p)for s in ALLOWED),'middle57':mapmask(57,p),
   'incompatible':(mapmask(41,p),mapmask(45,p)),'high':(p[2],mapmask(41,p))}
 return out
@lru_cache(maxsize=1)
def verify():
 checks=[]
 def eq(x,y,label):
  require(not(x-y).terms,label);checks.append(label)
 ring=Ring(('a','b','c','d','e','f','g','h','i','j','k','p','n','o','t'))
 a,b,c,d,e,f,g,h,i,j,k,p,n,o,t=[ring.variable(v)for v in ring.names]
 P=1+a*k;Q=1+b*h;l=P*p;F=f+n*p;jb=j+a*t;T=1+i*g
 rows=[[-1,0,0,0,0,-a],[0,-1,0,0,b,c],[0,0,-1,d,0,-e],[0,0,-f,-1,g,-n],[t,-h,-o,-i,-1,-j],[k,0,l,0,0,-1]]
 rows=[[ring(x)if type(x)is int else x for x in row]for row in rows];r=[-sum(row,ring(0))for row in rows]
 def det(mat):
  ans=ring(0)
  for pp in permutations(range(len(mat))):
   term=ring((-1)**sum(pp[ii]>pp[jj]for ii in range(len(mat))for jj in range(ii+1,len(mat))))
   for ii,jj in enumerate(pp):term*=mat[ii][jj]
   ans+=term
  return ans
 S=e-d;E=d-1-e*p;D=1+d*F+e*p;U=D-d*g;C=b-1+c*p
 L=i*(F-g)-1-h-jb*p-o;AA=i*F-jb*p-o;BB=1+h+i*g;HN=D*BB-AA*d*g
 GQ=(1+F)*Q+g*(i+p*(c*h+jb)+o)
 W22Q=(f*S-n-1)*Q-g*(i+c*h+j-o*S-t)
 Vden=1+e*l;qn=k+l*d;sn=e*k-d
 last=1+d*f+e*l+d*n*l+g*i+e*g*i*l+d*g*j*l+d*g*o
 expected={22:Q,23:Q,41:P,45:P*D,51:P*Q,54:Q*Vden,57:P*T,60:last};faces={}
 for ss in expected:
  live=[ii for ii in range(6)if ss>>ii&1];mat=[[-rows[ii][jj]for jj in live]for ii in live];den=det(mat);X=[ring(0)for _ in range(6)]
  eq(den,expected[ss],f'determinant{ss}')
  for col,idx in enumerate(live):X[idx]=det([[r[row]if jj==col else mat[ii][jj]for jj in range(len(live))]for ii,row in enumerate(live)])
  growth=[r[ii]*den+sum((rows[ii][jj]*X[jj]for jj in range(6)),ring(0))for ii in range(6)]
  for ii in live:eq(growth[ii],ring(0),f'resident{ss}/{ii}')
  faces[ss]=(den,X,growth)
 def pop(ss,ii,num,label):eq(faces[ss][1][ii],num,label)
 def gr(ss,ii,num,label):eq(faces[ss][2][ii],num,label)
 for ss in [22,23]:pop(ss,2,Q*(1+S),f'source{ss}_x2')
 pop(22,4,Q+i+c*h+j-o*S-t,'source22_x4');pop(23,4,Q+i+c*h+jb-o*S,'source23_x4')
 gr(22,3,-W22Q,'source22_row3');gr(23,3,-W22Q+g*t*(1+a),'source23_row3')
 gr(22,0,(1+a)*Q,'source22_row0');gr(22,5,(1-k+l*S)*Q,'source22_row5');gr(23,5,P*(1+p*S)*Q,'source23_row5')
 for ss in [41,57]:pop(ss,0,faces[ss][0]*(1+a*p),f'face{ss}_x0');pop(ss,5,faces[ss][0]*(1-p),f'face{ss}_x5')
 pop(41,3,P*(1+F-g),'face41_x3');gr(41,1,-P*C,'face41_row1');gr(41,2,P*U,'face41_row2');gr(41,4,-P*L,'face41_row4')
 pop(45,2,P*U,'face45_x2');pop(45,3,P*(D*(1+F-g)-F*U),'face45_x3');pop(45,5,P*(D-p*(D-U)),'face45_x5')
 gr(45,1,-P*(D*C-c*p*U),'face45_row1');gr(45,4,P*HN,'face45_row4')
 pop(51,5,P*Q*(1-p),'face51_x5');pop(51,4,P*(Q+i+p*(c*h+jb)+o),'face51_x4')
 gr(51,2,-P*Q*E,'face51_row2');gr(51,3,P*GQ,'face51_row3')
 pop(54,5,Q*(Vden-qn),'face54_x5');pop(54,2,Q*(Vden+sn),'face54_x2')
 pop(54,4,Q*Vden+(i-t)*Vden+(c*h+j)*qn-o*sn,'face54_x4')
 gr(54,0,Q*(Vden+a*qn),'face54_row0')
 gr(54,3,-((f*sn-n*qn-Vden)*Q-g*((i-t)*Vden+(c*h+j)*qn-o*sn)),'face54_row3')
 eq(sn,e*qn-d*Vden,'source54_s');eq(qn,k*Vden-l*sn,'source54_q')
 pop(57,3,P*(T*(1+F-g)-g*L),'face57_x3');pop(57,4,-P*L,'face57_x4')
 gr(57,1,-P*(T*C+b*L),'face57_row1');gr(57,2,P*(T*U-d*g*L),'face57_row2')
 eq(T*(F-g)-g*L,F+g*(h+jb*p+o),'strict_middle57_gain')
 den,X,_=faces[60];un=X[2]-den;yn=X[3]-den;zn=X[5]-den;vn=X[4]-den
 eq(l*un,k*den+zn,'terminal_row5');eq(d*yn,un+e*zn,'terminal_row2')
 eq(g*vn,yn+f*un+n*zn,'terminal_row3');eq(h*den,vn+o*un+i*yn+j*zn+t*den,'terminal_row4')
 gr(60,0,den-a*zn,'terminal_growth0');gr(60,1,den+b*vn+c*zn,'terminal_growth1')
 eq(k*(a*zn-den),P*(zn-p*un),'source_terminal_combination')
 for ss in [22,23]:eq(faces[ss][2][5]+k*faces[ss][2][0],P*(1+p*S)*faces[ss][0],f'combined_source{ss}')
 eq(faces[54][2][5]+k*faces[54][2][0],P*Q*(qn+p*sn),'combined_source54')
 eq(HN,D*(1+h)+i*g*(1+e*p)+(jb*p+o)*d*g,'positive_face45_gain')
 eq(C*HN+(D*C-c*p*U)*L,U*(C*AA-c*p*L),'nested_endpoint_ratio')
 # Population-coordinate comparisons.
 ring=Ring(('a','b','c','d','e','F','g','i','j','p','q','s','u','v','y','z','n','o','t','v0'))
 a,b,c,d,e,F,g,i,j,p,q,s,u,v,y,z,n,o,t,v0=[ring.variable(vv)for vv in ring.names]
 h0=v+o*u+i*y+j*z;h=h0+t;jb=j+a*t;Q0=1+b*h0;Q=1+b*h
 E=d-1-e*p;D=1+d*F+e*p;AA=i*F-jb*p-o;BB=1+h+i*g;HN=D*BB-AA*d*g
 eq(HN-AA*d*y,D*(1+v)+i*(1+e*p)*(y+g)+j*(D*z+d*p*(g+y))+o*(D*u+d*(g+y))+t*(D+a*d*p*(g+y)), 'strict_nested_t_compensation')
 # Above still contains a*z-1 term: correct cancellation requires h=h0+t, not old jbar.
 # Expanded RHS is intentionally checked directly and interpreted below.
 L=i*(F-g)-1-h-jb*p-o;delta=F-g+g*v0-y;Z=z-p*u;J=q+p*s;rho57=(1+i*g)*v0+L;rhog=g*v-y-F*u-n*Z
 eq((1+i*g)*delta-((F+g*o)*(1+u)+n*Z+g*j*(z+p)+g*t*(1+a*p)),g*rho57+rhog,'strict57_terminal_compensation')
 Cs=b-1+c*p-b*v0;R=1+b*v+c*z;A=R-Cs*s
 GQ=(1+F)*Q+g*(i+p*(c*h+jb)+o);WtQ=(F*s-1-n*J)*Q-g*(i+q*(c*h+j)-o*s-t)
 Delta0=Q0*(F*A+R+Cs)+g*i*(R+Cs)+g*(c*h0+j)*(p*R+q*Cs)+g*o*A+Cs*n*J*Q0
 Delta1=b*(F*A+R+Cs)+b*Cs*n*J+g*(p*R*(c+a)+Cs*(c*q-1))
 eq(R*GQ-Cs*WtQ,Delta0+t*Delta1,'positive_t_source_decomposition')
 eq(Delta1,(b*F*A-g*Cs)+b*(R+Cs)+b*Cs*n*J+g*(p*R*(c+a)+Cs*c*q),'small_cq_decomposition')
 eq(A,1+s+b*(v-(1-v0)*s)+c*(z-p*s),'positive_source_bracket')
 eq(d*y*J-Z*E-u*(J+p*E)-z*(1+s)*(1+e*p),J*(d*y-u-e*z)+z*(e*q-d-s),'physical_population_comparison')
 eq(e*(q-p)-(1+s+E),e*q-d-s,'q_exceeds_p')
 return {'status':'PASS','exact_identities':len(checks),'labels':checks,'bindings':{f'{x:x}:{y:x}':v for(x,y),v in bindings().items()}}
def eligible(key,active,record):
 if not isinstance(key,tuple)or len(key)!=2 or any(type(v)is not int for v in key)or key not in bindings():return False
 spec=bindings()[key]
 if not isinstance(active,(tuple,list))or any(type(v)is not int for v in active)or tuple(active)!=tuple(sorted(set(active)))or not 1<=len(active)<=6:return False
 typ41=tuple(active)in spec['families41'];typ57=tuple(active)in spec['families57']
 incompatible=spec['middle57']in active and any(s in active for s in spec['incompatible'])and set(active)<=set(spec['allowed'])
 if not(typ41 or typ57 or incompatible):return False
 if not isinstance(record,(tuple,list))or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope)is not int or not 0<=scope<1<<64:return False
 if any(not isinstance(z,(tuple,list))or len(z)!=6 for z in [hi,lo]):return False
 if any(type(v)is not int or not 0<=v<1<<64 for z in [hi,lo]for v in z):return False
 if any(a&b for a,b in zip(hi,lo)):return False
 if any(not(scope>>s&1)for s in active):return False
 if any(not(hi[ii]>>(s^(1<<ii))&1)for s in active for ii in range(6)if s>>ii&1):return False
 if typ41:
  ii,ss=spec['high']
  if not(hi[ii]>>ss&1):return False
 return True
def excludes(key,active,record):
 if not eligible(key,active,record):return False
 verify();return True
if __name__=='__main__':
 result=verify();result['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
 Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n');print('PASS',result['exact_identities'],'identities;',len(result['bindings']),'bindings')

