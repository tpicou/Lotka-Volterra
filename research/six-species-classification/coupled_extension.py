"""Exact identities and strict binding for a three-input coupled-source extension.

The accompanying COUPLED-EXTENSION.md supplies the sign proof. This module
reconstructs actual faces and checks polynomial identities, not dynamics.
"""
from pathlib import Path
from functools import lru_cache
from itertools import permutations, product
import hashlib, json, sys
HERE=Path(__file__).resolve().parent
PUBLIC=Path(__file__).resolve().parent
sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks

FAMILIES=((22,41,51,60),(22,23,41,51,60),(22,41,45,51,60),
          (22,23,41,45,51,60),(41,51,54,60),(41,45,51,54,60))

def require(test,label):
    if not test: raise ValueError(label)

def mapmask(s,p):return sum(1<<p[i] for i in range(6) if s>>i&1)

@lru_cache(maxsize=1)
def bindings():
    result={}
    for m,n,o in product((False,True),repeat=3):
        rows=['-0'+('+' if m else '0')+'00-','0-00++','00-+0-',
              '00--+'+('-' if n else '0'),'0-'+('-' if o else '0')+'---','+0+00-']
        key=canonical_masks(rows);target=pattern_from_masks(*key).split('/')
        p=next((p for p in permutations(range(6)) if
             all(rows[i][j]==target[p[i]][p[j]] for i in range(6) for j in range(6))),None)
        require(p is not None,'Literal matrix binding')
        result[key]={'m':m,'n':n,'o':o,'profile_to_canonical':p,
            'families':tuple(tuple(sorted(mapmask(s,p) for s in fam)) for fam in FAMILIES),
            'high':(p[2],mapmask(41,p)), 'pattern':'/'.join(target)}
    return result

@lru_cache(maxsize=1)
def verify():
    checks=[]
    def eq(x,y,label):
        require(not(x-y).terms,label);checks.append(label)
    ring=Ring(('a','b','c','d','e','f','g','h','i','j','k','p','m','n','o'))
    a,b,c,d,e,f,g,h,i,j,k,p,m,n,o=[ring.variable(v) for v in ring.names]
    P=1+a*k;Q=1+b*h;l=P*p-k*m;F=f+n*p
    rows=[[-1,0,m,0,0,-a],[0,-1,0,0,b,c],[0,0,-1,d,0,-e],
          [0,0,-f,-1,g,-n],[0,-h,-o,-i,-1,-j],[k,0,l,0,0,-1]]
    rows=[[ring(x) if type(x)is int else x for x in row] for row in rows]
    r=[-sum(row,ring(0)) for row in rows]
    def det(mat):
        ans=ring(0)
        for perm in permutations(range(len(mat))):
            term=ring((-1)**sum(perm[ii]>perm[jj] for ii in range(len(mat)) for jj in range(ii+1,len(mat))))
            for ii,jj in enumerate(perm):term*=mat[ii][jj]
            ans+=term
        return ans
    S=e-d;E=d-1-e*p;D=1+d*F+e*p;U=D-d*g;C=b-1+c*p
    L=i*(F-g)-1-h-j*p-o;AA=i*F-j*p-o;BB=1+h+i*g;HN=D*BB-AA*d*g
    GQ=(1+F)*Q+g*(i+p*(c*h+j)+o)
    WQ=(f*S-n-1)*Q-g*(i+c*h+j-o*S)
    Vden=1+e*l;qn=k+l*d;sn=e*k-d
    last=1+d*f+e*l+d*n*l+g*i+e*g*i*l+d*g*j*l+d*g*o
    expected={22:Q,23:Q,41:P,45:P*D,51:P*Q,54:Q*Vden,60:last};faces={}
    for support in expected:
        live=[ii for ii in range(6) if support>>ii&1]
        mat=[[-rows[ii][jj] for jj in live] for ii in live];den=det(mat);X=[ring(0) for _ in range(6)]
        eq(den,expected[support],f'determinant{support}')
        for col,idx in enumerate(live):
            X[idx]=det([[r[row] if jj==col else mat[ii][jj] for jj in range(len(live))] for ii,row in enumerate(live)])
        growth=[r[ii]*den+sum((rows[ii][jj]*X[jj] for jj in range(6)),ring(0)) for ii in range(6)]
        for ii in live:eq(growth[ii],ring(0),f'resident{support}/{ii}')
        faces[support]=(den,X,growth)
    def population(support,ii,num,label):eq(faces[support][1][ii],num,label)
    def growth(support,ii,num,label):eq(faces[support][2][ii],num,label)
    for ss in [22,23]:
        population(ss,2,Q*(1+S),f'source{ss}_x2')
        population(ss,4,Q+i+j+c*h-o*S,f'source{ss}_x4')
        growth(ss,3,-WQ,f'source{ss}_row3')
    growth(22,0,(1+a+m*S)*Q,'source22_row0')
    growth(22,5,(1-k+l*S)*Q,'source22_row5')
    growth(23,5,P*(1+p*S)*Q,'source23_row5')
    population(41,0,P*(1-m+a*p),'face41_x0')
    population(41,3,P*(1+F-g),'face41_x3');population(41,5,P*(1-p),'face41_x5')
    growth(41,1,-P*C,'face41_row1');growth(41,2,P*U,'face41_row2');growth(41,4,-P*L,'face41_row4')
    population(45,2,P*U,'face45_x2');population(45,3,P*(D*(1+F-g)-F*U),'face45_x3')
    population(45,5,P*(D-p*(D-U)),'face45_x5')
    growth(45,1,-P*(D*C-c*p*U),'face45_row1');growth(45,4,P*HN,'face45_row4')
    population(51,5,P*Q*(1-p),'face51_x5')
    population(51,4,P*(Q+i+p*(c*h+j)+o),'face51_x4')
    growth(51,2,-P*Q*E,'face51_row2');growth(51,3,P*GQ,'face51_row3')
    population(54,5,Q*(Vden-qn),'face54_x5');population(54,2,Q*(Vden+sn),'face54_x2')
    population(54,4,Q*Vden+i*Vden+(c*h+j)*qn-o*sn,'face54_x4')
    growth(54,0,Q*(Vden+a*qn+m*sn),'face54_row0')
    growth(54,3,-((f*sn-n*qn-Vden)*Q-g*(i*Vden+(c*h+j)*qn-o*sn)),'face54_row3')
    eq(sn,e*qn-d*Vden,'face54_source_s');eq(qn,k*Vden-l*sn,'face54_source_q')
    den,X,gg=faces[60];un=X[2]-den;yn=X[3]-den;zn=X[5]-den;vn=X[4]-den
    eq(l*un,k*den+zn,'terminal_row5');eq(d*yn,un+e*zn,'terminal_row2')
    eq(g*vn,yn+f*un+n*zn,'terminal_row3');eq(h*den,vn+o*un+i*yn+j*zn,'terminal_row4')
    growth(60,0,den+m*un-a*zn,'terminal_growth0');growth(60,1,den+b*vn+c*zn,'terminal_growth1')
    eq(k*(a*zn-m*un-den),P*(zn-p*un),'source_terminal_common_factor')
    eq((a*l-m)*un-P*den,a*zn-m*un-den,'terminal_loss_rewrite')
    eq(P*(1-m+a*p),P+a*l-m,'physical_middle_identity')
    for support in [22,23]:
        eq(faces[support][2][5]+k*faces[support][2][0],P*(1+p*S)*faces[support][0],f'combined_source{support}')
    eq(faces[54][2][5]+k*faces[54][2][0],P*Q*(qn+p*sn),'combined_source54')
    eq(HN,D*(1+h)+i*g*(1+e*p)+(j*p+o)*d*g,'positive_face45_gain')
    eq(AA-BB,L,'loss_decomposition')
    eq(C*HN+(D*C-c*p*U)*L,U*(C*AA-c*p*L),'nested_endpoint_ratio')
    # Independent population-coordinate identities, without Cramer formulas.
    ring=Ring(('b','c','d','e','F','g','i','j','p','q','s','u','v','y','z','n','o'))
    b,c,d,e,F,g,i,j,p,q,s,u,v,y,z,n,o=[ring.variable(vv) for vv in ring.names]
    h=v+o*u+i*y+j*z;Q=1+b*h;E=d-1-e*p;D=1+d*F+e*p
    AA=i*F-j*p-o;BB=1+h+i*g;HN=D*BB-AA*d*g
    R=1+b*v+c*z;C=b-1+c*p
    GQ=(1+F)*Q+g*(i+p*(c*h+j)+o)
    WQ=(F*s-1-n*(q+p*s))*Q-g*(i+q*(c*h+j)-o*s)
    eq(HN-AA*d*y,D*(1+v)+i*(1+e*p)*(y+g)+j*(D*z+d*p*(g+y))+o*(D*u+d*(g+y)),
       'strict_nested_compensation')
    eq(R*GQ-C*WQ,Q*((1+F)*R-(F*s-1)*C)+g*i*(R+C)+g*(c*h+j)*(p*R+q*C)+g*o*(R-C*s)+C*n*(q+p*s)*Q,
       'source_terminal_gap')
    eq((1+F)*R-(F*s-1)*C,F*(1+s)+b*(F*(v-s)+v+1)+c*(F*(z-p*s)+z+p),
       'positive_source_terminal_bracket')
    eq(R+C,b*(1+v)+c*(z+p),'positive_R_plus_C')
    eq(R-C*s,1+s+b*(v-s)+c*(z-p*s),'positive_R_minus_Cs')
    lhs=d*y*(q+p*s)-(z-p*u)*E
    rhs=u*q+z*s+z*(1+e*p)+p*s*d*y+p*u*E
    eq(lhs-rhs,q*(d*y-u-e*z)+z*(e*q-d-s),'strict_population_comparison')
    eq(g*v-(y+F*u+n*(z-p*u)),g*v-y-(F-n*p)*u-n*z,'effective_terminal_gain')
    return {'status':'PASS','exact_identities':len(checks),'labels':checks,
        'bindings':{f'{a:x}:{b:x}':v for (a,b),v in bindings().items()}}

def eligible(key,active,record):
    if not isinstance(key,tuple) or len(key)!=2 or any(type(v)is not int for v in key) or key not in bindings():return False
    spec=bindings()[key]
    if not isinstance(active,(tuple,list)) or any(type(v)is not int for v in active) or tuple(active) not in spec['families']:return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:return False
    scope,hi,lo=record
    if type(scope)is not int or not 0<=scope<1<<64:return False
    if any(not isinstance(z,(tuple,list)) or len(z)!=6 for z in [hi,lo]):return False
    if any(type(v)is not int or not 0<=v<1<<64 for z in [hi,lo] for v in z):return False
    if any(a&b for a,b in zip(hi,lo)):return False
    if any(not(scope>>s&1) for s in active):return False
    if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
    ii,ss=spec['high']
    if not(hi[ii]>>ss&1):return False
    return True

def excludes(key,active,record):
    if not eligible(key,active,record):return False
    verify();return True

if __name__=='__main__':
    result=verify();result['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print('PASS',result['exact_identities'],'identities;',len(result['bindings']),'literal bindings')
