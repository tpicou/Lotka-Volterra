"""Independent symbolic review of averaged4e optional-input comparison.

This file does not import the theorem author's verifier or algebra helpers.
It builds the matrix and comparison expressions directly from the manuscript.
"""
from pathlib import Path
from hashlib import sha256
import json,time,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[6]/'output/lv-tools'))
import sympy as s

HERE=Path(__file__).resolve().parent
TARGET=HERE.parents[1]/'averaged4e'

def main():
    start=time.monotonic();checks=[]
    def eq(label,left,right):
        residue=s.cancel(left-right)
        if residue != 0:raise AssertionError((label,str(residue)))
        checks.append(label)
        print(label,round(time.monotonic()-start,3),flush=True)
    a,b,c,d,e,f,g,h,i,j,k,l,u,v,t=s.symbols('a b c d e f g h i j k l u v t')
    B=s.Matrix([[-1,0,a,0,u,-b],[0,-1,v,0,0,c],[0,0,-1,-d,e,0],
                [0,f,g,-1,0,0],[0,-h,0,-i,-1,-j],[k,0,t,0,l,-1]])
    rho=-B*s.ones(6,1)
    D=1+b*k;q=(k*a+t)/D;p=(k*u+l)/D;alpha=j/c
    rr=v+c*q;z=c*p;T=h+alpha;N=T+i*f;J=c*N;C=i*g+(h+i*f)*v
    R=q+p
    x43=s.Matrix([1-a-u+b*R,1-v-c*R,0,1-g-f*(v+c*R),0,1-R])
    growth43=rho+B*x43
    B0=1+C+J*R;E=e-1-d*(g+f*(rr+z))
    for idx in (0,1,3,5):eq(f'face43 resident row{idx}',growth43[idx],0)
    eq('face43 missing row4',growth43[4],B0)
    eq('face43 missing row2',growth43[2],-E)
    s58=(l*C-k-t)/(1+l*J);V58=(C+J*(k+t))/(1+l*J)
    x58=s.Matrix([0,1-v+c*s58,0,1-g-f*v+c*f*s58,1+V58,1+s58])
    growth58=rho+B*x58
    K=1+d*(g+f*v)-d*c*f*s58+e*V58
    I=q+s58-p*V58
    for idx in (1,3,4,5):eq(f'face58 resident row{idx}',growth58[idx],0)
    eq('face58 missing row2',growth58[2],K)
    eq('face58 missing row0 scaled',-k*growth58[0]/D,I)

    # Use terminal row2/3/4 equations directly; no virtual physical point.
    w,Z0=s.symbols('w Z0')
    Q=1+d*g+e*i*g
    V=((1+d*g)*(h+j*w)+i*f)/Q
    X=(d*f+e*V)/(1+d*g);y=g*X-f
    xt=s.Matrix([Z0,0,1+X,1+y,1+V,1-w]);gt=rho+B*xt
    for idx in (2,3,4):eq(f'terminal resident row{idx}',gt[idx],0)
    M=c*w-v*X-1;Delta=k-(t*X+l*V+w);L0=q*X+p*V+w
    eq('terminal row1 actual negative',-gt[1],M)
    eq('terminal retained delta',Delta,-gt[5]+k*Z0)
    eq('terminal actual row0 lower identity',k*gt[0]/D,L0-gt[5]/D)
    x=1+X;k0=t*x+l*V+w
    s0=(l*C-k0)/(1+l*J);V0=(C+J*k0)/(1+l*J)
    K0=1+d*(g+f*v)-d*c*f*s0+e*V0;I0=q+s0-p*V0
    eq('retained K delta comparison',K-K0,(d*c*f+e*J)*Delta/(1+l*J))
    eq('retained I delta comparison',I-I0,-(1+p*J)*Delta/(1+l*J))
    Kconst=1+d*(g+f*v)+e*C+(d*c*f+e*J)*(w+t*x)
    Khat=x*(N+d*(h+alpha)*g+d*alpha*f*v)+d*alpha*f*M
    Iconst=q-w-p*C-p*J*w-t*x*(1+p*J)
    Ihat=N*(rr-z*V)+i*g-alpha*v-V
    Lhat=rr*X+z*V+1+M
    eq('K affine comparison',(1+l*J)*K0,Kconst+l*c*Khat)
    # The I decomposition is a polynomial identity for arbitrary q,p,V,X,w;
    # checking this stronger identity avoids expanding irrelevant rational
    # substitutions and does not assume q,p independent of l in the proof.
    qq,pp,VV,XX,ww=s.symbols('qq pp VV XX ww')
    rrr=v+c*qq;zzz=c*pp;xx=1+XX
    kk0=t*xx+l*VV+ww
    ii0=qq+(l*C-kk0)/(1+l*J)-pp*(C+J*kk0)/(1+l*J)
    iiconst=qq-ww-pp*C-pp*J*ww-t*xx*(1+pp*J)
    iihat=N*(rrr-zzz*VV)+i*g-alpha*v-VV
    eq('I affine comparison',(1+l*J)*ii0,iiconst+l*iihat)
    bb0=1+i*g-alpha*v+N*(rrr+zzz)
    eq('positive fixed43 remainder',bb0-iihat,(1+VV)*(1+N*zzz))
    eq('terminal Lhat',c*(qq*XX+pp*VV+ww),rrr*XX+zzz*VV+1+(c*ww-v*XX-1))
    Vbar=(N+d*g*T)/Q;ybar=(e*g*T-f)/Q
    eq('barred row4 relation',Vbar,T-i*ybar)
    eq('barred V gap',V-Vbar,alpha*(1+d*g)*(c*w-1)/Q)

    # Reconstruct source53 endpoint in independent (R0,z,alpha) variables.
    R0,zz,aa=s.symbols('R0 zz aa')
    r=R0+v;TT=h+aa;ss=d-e;P0=1+g*ss;F=f-P0
    U=aa*(R0*ss-zz)-1-h-i;Ds=1+aa*(R0*e+zz);beta=-U/Ds
    C0=1+i+TT*P0/f+aa*v*ss;C1=TT*g*e/f-1+aa*v*e
    rhs=(aa*f*(R0*(d+e*i)+zz*i)+aa*TT*(R0*e+zz*(1+d*g))
         +aa*P0-h*F+TT*g*e*(1+i+h)+aa*v*f*(d*(1+aa*zz)+e*(h+i)))
    eq('source53 full endpoint including v',f*Ds*(C0+C1*beta),rhs)
    eq('source53 QF relation',(1+d*g+e*i*g)*(1+(e*g*TT-f)/(1+d*g+e*i*g)),
       e*g*(1+i+TT)-F)
    eq('source53 positive hF remainder',TT*(1+i+h)-h*(1+i+TT),aa*(1+i))
    # Deliberately deleting the new v term must be detectable.
    missing=s.cancel(f*Ds*(C0+C1*beta)-(rhs-aa*v*f*(d*(1+aa*zz)+e*(h+i))))
    assert missing != 0
    eq('detected omitted optional v endpoint',missing,aa*v*f*(d*(1+aa*zz)+e*(h+i)))
    result=dict(status='PASS',scope=__doc__,class_verdict=None,identities=len(checks),checks=checks,
                omitted_optional_endpoint_term_detected=True,seconds=round(time.monotonic()-start,3),
                source_sha256={str(p):sha256(p.read_bytes()).hexdigest() for p in (Path(__file__),TARGET/'PROOF.md')})
    (HERE/'averaged4e-independent-symbolic.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k not in ('checks','source_sha256','scope')}))

if __name__=='__main__':main()
