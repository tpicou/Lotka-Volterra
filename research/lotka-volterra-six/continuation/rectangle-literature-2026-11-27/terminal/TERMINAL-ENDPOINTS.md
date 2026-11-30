# Physical terminal endpoints for the joint rectangle family

This is a local exclusion proof, conditional on the independently checked virtual-source gap described below. A full sign-class verdict additionally requires literal matrix/guard binding and complete fresh root coverage. No virtual equilibrium is assumed physical.

Use positive a,b,c,d,e,f,g,h,i,j,l and nonnegative k,m in the displayed interaction matrix, with r=-B*1:

```
[-1, 0, a, 0, b, 0]
[ 0,-1, 0, c,-d, 0]
[-e, 0,-1, 0, 0, 0]
[-m,-f, g,-1, 0,-h]
[-i, j, 0, 0,-1, 0]
[ k, 0, 0, l, 0,-1]
```

All listed selected equilibria must be physical. The four mandatory supports are A7,B27,C45,D56; Y23 and E60 may independently be selected or absent. Require strict gains g4(A),g5(B),g1(C),g2(D)>0, weak rates g3(A)<=0,g0(D)<=0, and g0(E)>0 if E is selected. Every selected community has strictly positive mixture mass. We prove its growth mean cannot be componentwise nonpositive.

Set A=1+ae,L=1+bi,M=A+bi,B0=be,H=1+hl,Q=bk,z=bm. Let t=x1(B)-1 and Z=x3(B)-1. Write EB=-g2(B),VC=-g4(C). The growth rows imply EB,VC>0. The actual face equations give

```
EB=(B0*j*t-M)/L, VC=j-M/A,
Z=t/c+d*(j*t+a*i)/(L*c),
h=Z+g+f*t+z*(j*t-a/b)/L.
```

Thus t,Z>0, j>M/A>1, jt>a/b and h>g. The weak g3(A) together with the last identity gives delta=d-c-t>0. In particular d+1-c>0. These implications retain the weak equality case g3(A)=0.

## Source compression

Put

```
GA=M/A+j*(d-c), UA=l+Q/A-1,
Dtheta=M/A+j*d, theta=GA/Dtheta,
V=f*d-(g*B0+z)/A,
w=f*(d-c)-1-h-(g*B0+z)/A >= 0,
PE=c*f*M/A+j*c*(g*B0+z)/A+Dtheta*(1+h)>0,
UE=(l-1)*V+(Q/A)*(f*c+1+h).
```

The Y23 equations give x4(Y)=theta, g3(Y)=PE/Dtheta and g5(Y)=-UA+(Q/A)*theta. In particular 0<theta<1 and theta*V=w+PE/Dtheta>w, so V>0. For the Y fraction lambda of the total A/Y mass, row3 gives 0<=lambda<=w/(theta*V)<1. If Y is absent take lambda=0. If w=0 and Y is present, its positive mass already contradicts row3.

Effective source gain and loss are GAs=GA*(1-lambda)>0 and UAs=UA-(Q/A)*theta*lambda. Row5, g5(B)>0 and positive B mass force UAs>0, hence UA>0. At lambda=w/(theta*V), these expressions equal PE/V and UE/V.

Write GB=g5(B)>0 and GC=H*g1(C)>0. Define the algebraic virtual57 quantities

```
GDv=(M+B0*j)/L > 0,
IDv=[d*(a*i-j)/L-1]*H-c*(f-g)-c*(m+h*k)*(a+b*j)/L.
```

The separate source certificate proves both

```
GA*GDv*GB*GC-UA*EB*VC*IDv > 0,
PE*GDv*GB*GC-UE*EB*VC*IDv > 0.
```

Because the virtual gap is affine in lambda and V>0, these two inequalities imply

```
GAs*GDv*GB*GC-UAs*EB*VC*IDv > 0.                 (S)
```

The proof below fixes this actual lambda. It uses UAs>0 from saturation. It does not assume that losses at artificial endpoints of both fractions have the same sign.

## D56: an interval in the physical coefficient b

Hold u=a/b,B0=be,q=bi,Q=bk,z=bm and the other coefficients fixed. Let

```
b0=L/(u+j), b1=q/(j-1), S5=H+l*(f-g)>0.
```

The weak g0(D)=-Delta<=0 gives Delta=b*(u+j)-L>=0, hence b>=b0. Physical x4(D)=1+q/b-j>0 gives b<b1. Since j>M/A=1+q/A, b1<A. Thus 0<b0<=b<b1<A. Physical x5(D)>0 is exactly

```
N5(b)=b*S5+l*z-Q > 0.
```

S5=1+l*(h+f-g)>0, so N5(b1)>0. The terminal gain and cleared loss are

```
GD=1+B0/b,
ID=[d*(q/b-j)-1]*H-c*(z/b+f-g)-c*h*Q/b,
IDb(b)=b*ID=[d*q-b*(d*j+1)]*H-b*c*(f-g)-c*z-c*h*Q.
```

For fixed actual source fraction, the cleared gap

```
F(b)=GAs*(b+B0)*GB*GC-UAs*EB*VC*IDb(b)
```

is affine in b. At b0, GD=GDv and ID=IDv exactly, so (S) gives F(b0)>0.

At b1, using q=b1*(j-1), direct clearing gives

```
l*IDb(b1)+c*N5(b1)
  = -H*[c*(Q+b1*l-b1)+b1*l*(d+1-c)].             (U)
Q+b1*l-b1 = b1*UA+Q*(1-b1/A)>0.
```

The right side of (U) is strictly negative, whereas c*N5(b1)>0. Therefore IDb(b1)<0. Since GAs,UAs,GB,GC,EB,VC>0, F(b1)>0. Affine interpolation on [b0,b1] proves F(b)>0 and hence the strict D56 gap. No physicality is asserted at b0; the source certificate is an algebraic inequality in the retained positive parameters.

## E60: terminal mixture endpoint

Put I=1+e, Delta=a+b*j-L. The E60 equations give

```
g0(D)=-Delta, g0(E)=-Delta+a*I,
-H*g1(D)=ID, -H*g1(E)=ID-c*g*I.
```

For the E fraction mu of total D/E mass, row0 gives 0<=mu<=Delta/(a*I)<1. If E is absent take mu=0. The stipulated positive g0(E) supplies the strict upper bound when E is selected. In fact M-bj=(A-b)+b*x4(D)>0 also follows from the already established physical bounds. Effective terminal gain and loss are

```
GDe=I*(1-mu), IDe=ID-c*g*I*mu.
```

At mu_max=Delta/(a*I), let GE=a*I-Delta=M-bj>0 and IE=a*ID-c*g*Delta. The exact identity

```
L*(GE*IDv-GDv*IE)
 =Delta*[(d*j*A+M)*H+c*(M*f+g*B0*j)+c*j*(z+Q*h)] >= 0
```

and (S) imply GAs*GE*GB*GC-UAs*EB*VC*IE>0 by cross multiplication. This step requires GDv,GE>0 and UAs>0, but no sign assumption on IDv or IE. With the D56 endpoint already positive, affine interpolation in mu proves

```
GAs*GDe*GB*GC-UAs*EB*VC*IDe > 0.                 (G)
```

The four nonpositive growth-mean rows, for positive merged masses alpha,beta,gamma,omega, are

```
alpha*GAs <= gamma*VC,
beta*GB <= alpha*UAs,
gamma*GC <= omega*IDe,
omega*GDe <= beta*EB.
```

All four gain factors and masses are positive, so these inequalities force IDe>0 and contradict (G) after multiplication and cancellation.

## Verification boundaries

`rectangle_endpoint_identities.py` independently checks 69 integer polynomial identities, including all seven relevant face determinants and resident equations, source reduction, the b endpoints, (U), and the terminal comparison. The separate SymPy reconstructions agree. `RectangleEndpoints.lean` proves the generic affine/bilinear interpolation, upper-loss sign argument, and cross-multiplied gap transfer. The large source coefficient certificate and guarded full-class replay remain separate obligations; these local results alone are not a six-species classification.
