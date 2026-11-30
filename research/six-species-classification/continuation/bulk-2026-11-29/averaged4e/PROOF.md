# Three optional positive inputs in the averaged 4e theorem

This is a local saturation-exclusion theorem, not a class verdict. All
indices and face masks below refer to the literal displayed order. Let
`a,b,c,d,e,f,g,h,i,j,k,l>0`, `u,v,t>=0`, and put `rho=-B*1`, where

```
B = [-1,0,a,0,u,-b;
      0,-1,v,0,0,c;
      0,0,-1,-d,e,0;
      0,f,g,-1,0,0;
      0,-h,0,-i,-1,-j;
      k,0,t,0,l,-1].
```

The three optional entries are B04=u, B12=v, and B52=t. Write
`g(x)=rho+B*x`. Select the fixed faces 43 and 58, a nonempty terminal
subset of {28,29,60}, and either a nonempty source subset of {37,39,45}
or a nonempty source subset of {37,39,53}. These are 11 distinct source
subsets and 77 source/terminal families. Every selected face must be an
actual physical resident equilibrium, and every selected mass must be
strictly positive. Then the weighted sum of their six growth vectors
cannot be componentwise nonpositive.

Only selected faces need to be physical. Source45 and source53 are not
mixed. All optional-zero specializations and all weak saturation
boundaries are included. No unselected equilibrium is asserted physical.

## Fixed faces and common notation

Set

```
D=1+bk, q=(ka+t)/D, p=(ku+l)/D, alpha=j/c,
r=v+cq, z=cp, T=h+alpha, N=T+if, J=cN,
C=ig+(h+if)v, R=q+p.
```

All these quantities except the optional coefficients are strictly
positive. At fixed face43,

```
x5(43)=1-R,
x1(43)=1-v-cR=1-r-z,
x3(43)=1-g-f(v+cR)=1-g-f(r+z),
B0=g4(43)=1+C+JR=1+ig-alpha*v+N(r+z)>0,
E=-g2(43)=e-1-d[g+f(r+z)].
```

The first form of B0 makes its positivity immediate. Physicality gives
`r+z<1`, `g+f(r+z)<1`, hence `0<=v<1`, `g<1`, and `q<1/c`.

At fixed face58 write `x5=1+s58`, `x4=1+V58`. Its resident equations give

```
s58=(l*C-k-t)/(1+l*J), V58=(C+J*(k+t))/(1+l*J),
K=g2(58)=1+d*(g+f*v)-d*c*f*s58+e*V58,
I=-(k/D)*g0(58)=q+s58-p*V58.
```

The relation for I uses the actual row5 equation, including t.

## Ordinary source pools

First take sources from {37,39,45}. Average their actual populations
within their block, preserving their total original mass. Call the mean A.
Every source has resident species0,2,5 and species4 absent. Put
`H=1-A3`, `gamma=A1`, `s=A2-1`, and `A5shift=A5-1`. The literal equations give

```
s=d*H-e, A5shift=q*s-p,
GA=g1(A)=1+v*s+c*A5shift-gamma,
UA=-g4(A)=j*A5shift-1-h-i*H+h*gamma,
g3(A)=H-f+f*gamma+g*s.
```

At sources37/39, H=1 and s=d-e>-1 by physicality, so H+g*s>1-g>0.
At source45, H=(f+eg)/(1+dg)>0 and H+g*s=f>0. Affinity proves both
strict inequalities for A. Every other selected block has species3
resident, so a saturated mixture forces `g3(A)<=0`; hence gamma<1 and
`f>=H+g*s`. Row4 saturation, because B0>0, forces UA>0. Therefore

```
UA<j*A5shift-1-i*H,
A5shift>0, s>0, GA>0,
alpha*GA-UA
 =alpha+1+h+i*H-(alpha+h)*gamma+alpha*v*s
 >1+i*H>0,
d*f>=e+(1+dg)*s>e.
```

No sign of an individual source's row3 growth is substituted for its
actual mean. The strict source bound is `alpha*GA>UA`.

## Actual terminal averages and the retained row5 inequality

Average the selected terminal populations within their original block.
Write this actual mean as

```
x0=Z0>=0, x1=0, x2=1+X>0, x3=1+y>0,
x4=1+V>0, x5=1-w>=0.
```

The resident rows2/3/4 imply

```
y=g*X-f, X=-d*y+e*V, V=h-i*y+j*w.
```

All nonterminal blocks except the source have species1 resident. Once
GA>0, row1 saturation forces
`M=-g1(terminal)=c*w-v*X-1>0`. Because X>-1 and v<1, this gives
`c*w>1+v*X>=1-v>0`. The terminal equations now give

```
(1+dg+eig)*V=(1+dg)*(h+j*w)+i*f>0,
(1+dg)*X=d*f+e*V>0.
```

Thus V,X>0, and M>0 further implies `w>1/c>q`.
All nonterminal faces have species5 resident, so row5 saturation gives
`g5(terminal)<=0`. The exact retained identities are

```
g5(terminal)=k*Z0+t*X+l*V+w-k,
Delta=k-(t*X+l*V+w)=-g5(terminal)+k*Z0>=0,
(k/D)*g0(terminal)=L0-g5(terminal)/D>=L0,
L0=q*X+p*V+w>0.
```

These identities retain both terminal29's positive species0 and the
absent species5 of terminals28/29. Define `x=1+X>0` and

```
k0=t*x+l*V+w,
s0=(l*C-k0)/(1+l*J), V0=(C+J*k0)/(1+l*J),
K0=1+d*(g+f*v)-d*c*f*s0+e*V0,
I0=q+s0-p*V0.
```

Since `(k+t)-k0=Delta`, the actual fixed58 rates satisfy

```
K=K0+(d*c*f+e*J)*Delta/(1+l*J)>=K0,
I=I0-(1+p*J)*Delta/(1+l*J)<=I0.
```

The terminal row0 gain is strictly positive; every other selected face
except58 has species0 resident. Row0 saturation therefore forces I>0,
so I0>0. The quantities with subscript0 are algebraic comparison
expressions only; no virtual equilibrium or new mixture mass is used.

## The strictly positive affine comparison

The exact identities, using the terminal resident equations, are

```
(1+l*J)*K0=Kconst+l*c*Khat,
Kconst=1+d*(g+f*v)+e*C+(d*c*f+e*J)*(w+t*x)>0,
Khat=x*[N+d*(h+alpha)*g+d*alpha*f*v]+d*alpha*f*M
     >d*alpha*f*M,

(1+l*J)*I0=Iconst+l*Ihat,
Iconst=q-w-p*C-p*J*w-t*x*(1+p*J)<0,
Ihat=N*(r-z*V)+ig-alpha*v-V,
B0-Ihat=(1+V)*(1+N*z)>0,

Lhat=c*L0=r*X+z*V+1+M>1.
```

In particular K0>0. Row2 saturation then forces E>0. I0>0 and
Iconst<0 imply Ihat>0. If the source estimates `df>e` and
`alpha*GA>UA` hold, then

```
E<e<d*f,
Khat*Lhat>alpha*E*M,
GA*B0*Khat*Lhat>UA*E*Ihat*M.
```

The last inequality also uses B0>Ihat>0. The difference
`GA*B0*K0*L0-UA*E*I0*M`, multiplied by `1+l*J`, has a strictly
positive constant expression and a strictly positive coefficient of l:

```
constant = GA*B0*Kconst*L0-UA*E*Iconst*M >0,
coefficient = GA*B0*Khat*Lhat-UA*E*Ihat*M >0.
```

This is an algebraic decomposition at the actual parameter values, not
an assertion that q and p are independent of l. Consequently
`GA*B0*K0*L0>UA*E*I0*M`. Replacing K0 and L0 by their actual larger
positive growth rates and I0 by I strengthens the inequality.

But if the original positive source/fixed43/fixed58/terminal block
masses are A_mass,B_mass,D_mass,C_mass, respectively, their saturated
rows4,2,0,1 give

```
B_mass*B0<=A_mass*UA,
D_mass*K<=B_mass*E,
C_mass*((k/D)*g0(terminal))<=D_mass*I,
A_mass*GA<=C_mass*M.
```

Their product gives the reverse weak inequality after cancellation of
strictly positive original masses. This contradiction proves the
ordinary-source cases, including every optional-zero choice.

## Source pools containing53

Now select sources from {37,39,53}, including53. Use `s=d-e`,
`P0=1+g*s`, `F=f-P0`, and define

```
R0=r-v=c*q>0, Ahat=r*s-z,
G=1+Ahat, U=alpha*(R0*s-z)-1-h-i,
Hsrc=r*e+z, Dsrc=1+alpha*(R0*e+z)>0.
```

Physical source53 has species4 population
`beta53=-U/Dsrc>0`, so U<0. Its row4 rate is zero. Source37's row4
rate is -U>0. Row4 saturation with B0>0 therefore forces source39
to be selected with strictly positive row4 loss

```
V39=(T*r-alpha*v)*s-T*z-1-i>0.
```

Since `T*r-alpha*v=h*v+T*c*q>0`, this proves s>0. It also gives
Ahat>0, hence G>1. The source39 row3 rate `1+f*Ahat+g*s` is positive.
At37 it is -F and at53 it is `-F+g*e*beta53`. Thus the actual mean
row3 inequality forces F>0 and f>1. In particular df>e.

For the actual source mean put `gamma=x1(A)>=0`, `beta=x4(A)>=0`.
All these sources have species3 absent and residents0,2,5. Exactly,

```
GA=G+Hsrc*beta-gamma,
UA=U+h*gamma+Dsrc*beta>0,
g3(A)=-F+f*gamma+g*e*beta<=0,
0<=beta<=beta53.
```

Each source row1 rate is nonnegative: it is zero at39 and strictly
positive at37 and53. Since53 has positive mass, GA>0. All terminal
deductions above, including V,X>0, I0>0, Ihat>0, now follow before
using the source-ratio bound.

To obtain that bound, set `Q=1+dg+eig` and use the algebraic expressions

```
Vbar=(N+dg*T)/Q>0,
ybar=(e*g*T-f)/Q,
Vbar=T-i*ybar,
V=Vbar+alpha*(1+dg)*(c*w-1)/Q>Vbar.
```

Here `c*w-1=M+v*X>0`; barred expressions are not claimed physical.
From Ihat>0,

```
Ibar=N*r+ig-alpha*v-(1+N*z)*Vbar>Ihat>0.
```

If ybar<=-1, then Vbar>=T+i and

```
Ibar<=N*r+ig-Vbar
     <=-(1-r)*T+i*(f*r+g-1)<0,
```

contradicting physical43's `r<1` and `f*r+g<1`. Hence ybar>-1.
Expanding Q*(1+ybar)>0 gives

```
F<e*g*(1+i+T).                                      (*)
```

The mean row3 bound gives `gamma<=(F-g*e*beta)/f`. Therefore

```
alpha*GA-UA>=C0+C1*beta,
C0=1+i+T*P0/f+alpha*v*s>0,
C1=T*g*e/f-1+alpha*v*e.
```

If C1>=0, the required strict positivity is immediate. If C1<0,
use beta<=beta53. The exact endpoint identity is

```
f*Dsrc*(C0+C1*beta53)
 =alpha*f*[R0*(d+e*i)+z*i]
  +alpha*T*[R0*e+z*(1+dg)]
  +alpha*P0-h*F+T*g*e*(1+i+h)
  +alpha*v*f*[d*(1+alpha*z)+e*(h+i)].
```

The last term is nonnegative and the other manifestly positive terms
are strict. In addition, (*) gives

```
-h*F+T*g*e*(1+i+h)
 >g*e*[T*(1+i+h)-h*(1+i+T)]
 =alpha*g*e*(1+i)>0.
```

Thus alpha*GA>UA also in this branch, including C1=0 in the first
branch. The affine comparison and product contradiction already proved
finish every source53 family without any extra invasion-sign guard.

## Audit and application boundary

`verify.py` constructs the literal matrix independently, reconstructs
all nine selected face systems, checks their positive determinant
polynomials and every displayed population/growth/endpoint identity,
and rejects deliberately omitted optional terms. It checks the eight
optional-zero chambers. The identities use actual averages and retain
the original block masses. For original coefficients normalized at a
positive equilibrium, positive row speeds are retained; divide each
entire saturated growth row by its speed. This is not an identification
of independent row scaling with one common time change.

Class use additionally requires authenticated canonical bindings, exact
selected-support matching, complete fresh root coverage, independent
mathematical review, and replay of every obligation outside these 77
local families. This local theorem does not change a public verdict.
