# Positive input from species 1 to species 3: guarded five-support exclusion

For `7298a2210:601020200`, the previously unresolved positive extension
admits the same guarded five-support exclusion as its eleven-interaction
base. This note proves the local analytic lemma. Complete class coverage
and the arithmetic receipts for other selectors are separate obligations.

All species indices in this proof are one-based. Supports are binary masks
in the old coordinates of `66a908420:602008020`. The old-to-canonical
permutation is `(2,0,1,3,4,5)` in zero-based coordinates.

Assume a positive full equilibrium and positive resident equilibria on

```
12={3,4}, 28={3,4,5}, 41={1,4,6}, 49={1,5,6}, 50={2,5,6}.
```

Assume also

```
lambda1(50)>0, lambda3(41)>0, lambda4(49)>0, lambda6(28)>0,
lambda2(49)<=0.
```

Then no strictly positive weights on these supports have coordinatewise
nonpositive mean growth. The conclusion remains valid after replacing 12
by 14, or including both 12 and 14. The equality in the last growth guard
is allowed. Neither `c>1` nor a sign for `lambda3(49)` is assumed.

## Exact normalized equations

As in `FIVE-SUPPORTS.md`, use the positive full equilibrium to normalize
the full equilibrium to one and divide each growth row by a positive
number. This preserves resident supports, growth signs and saturation.
The normalized interaction matrix is

```
B = [-1  0  0  0  0  a]
    [ 0 -1  0  0 -b  0]
    [ell 0 -1  c  0  0]
    [ 0  0 -d -1  e -f]
    [ 0  g  0  0 -1 -h]
    [-i  0  0  j  k -1],       r=-B*1,
```

where all twelve coefficients are strictly positive. Define

```
P=1+ai, Q=1+bg, T=1+cd, D=P+jf, DA=P+kh, DB=Q+kh,
r5=1-g+h, C=j(d-e)-k, W=j+kg, L=kT+je,
U=T(1+i-k)+j(f-e+d*ell), V=U+L*r5,
F=D(1-g)-hC,
G=D+c[(d-e)P+fk]+a*ell*C,
H=(1+d)DA+e(hj-gP)+fW,
J=DB+a(i-j)Q,
K=(1+d)DB-(eh+fQ)(i-j).
```

The principal determinants on 12,14,28,41,49,50 are respectively
`T,T,T,D,DA,DB`, all strictly positive. The required nonzero growth entries
are as follows; divide each row of the table by its denominator.

| Face | Denominator | Species 1 | Species 3 | Species 4 | Species 5 | Species 6 |
|---|---|---|---|---|---|---|
| 12 | T | (1-a)T | 0 | 0 | r5*T | U |
| 28 | T | (1-a)T | 0 | 0 | 0 | V |
| 41 | D | 0 | G | 0 | F | 0 |
| 49 | DA | 0 | (1-c)DA-a*ell*W | H | 0 | 0 |
| 50 | DB | J | (1-c-ell)DB | K | 0 | 0 |

The unused species-2 growth on 49 is `(DA-bM)/DA`, where `M=hj-gP`.
The positive resident coordinates on face12 are

```
v=x3(12)=[1+c(d-e+f)-ell]/T,
t=x4(12)=[T-e+f+d*ell]/T.
```

The species-1 resident numerator on 49 is `R=DA-aW>0`.
The exact checker verifies all six determinants and all 36 resident/growth
equations, including the entries not used in the proof.

## Necessary inequalities, split by the actual growth sign

Suppose the forbidden mixture exists, with weights on 12,28,41,49,50
scaled to `(1,tau,nu,sigma,zeta)`. Feasibility on 28 gives `r5>0`.
The four strict growth guards give `J,G,H,V>0`. The mean inequalities in
rows 1,4,5,6 force `a>1`, `K<0`, `F<0`, `U<0` respectively. Consequently

```
I=i-j>0, u=-U/T>0, w=-F>0.
```

The weak growth guard gives `DA-bM<=0`, so

```
M>0, b>=b0=DA/M.
```

Put `z=c-1+ell` and `A49=(c-1)DA+a*ell*W`. The two loss magnitudes in
row3 are `C49=A49/DA` and `C50=z`. Their difference is

```
z-C49=ell*R/DA>0.
```

Since row3 also receives strictly positive growth at 41, saturation forces
`z>0`. It does not force `c>1`.

The four other mean inequalities give

```
tau<=-U/V, nu>=r5*D/w,
zeta<=(a-1)DB(1+tau)/J, sigma<=(-K)DA*zeta/(H*DB).
```

If `C49<=0`, discard its nonnegative row3 contribution. Substitution of
the valid bounds into row3, followed by `V-U=L*r5`, gives

```
Nminus=G*J*V+z(a-1)DB*L*F<=0.                     (1)
```

If `C49>=0`, its upper weight bound can instead be used. This gives

```
Nplus=G*H*J*V+(a-1)L*F[z*H*DB-A49*K]<=0.          (2)
```

All cleared denominators are positive. The equality case `C49=0` belongs
to either argument. We prove both gaps strictly positive.

## Positive resident coordinates and common comparison identities

The definitions of `v,t,u` imply exactly

```
ell=1+c(t-1)-v,
f=e+t-1+d(v-1),
k=1+I+jt+u.
```

All of `I,u,v,t` are positive. Define

```
A=cP+a*j*ell,
Z=h(j+ck)+(1-g)A,
Jb=1+aI, E=eM+fW, B0=W+kM.
```

Here `A>0`. The following identity proves `Z>0`:

```
jZ=M(j+ck)+jA+gS,
S=j(1+aI)+a*j^2*v
  +c[1+(a-1)j+(a+1)I+aI^2+P*u+jt(1+aI)]>0.       (3)
```

Also

```
hjG+A*F=DZ,
j(h-ag)=M+g(1+aI)>0.
```

In particular `h>ag>g`. The following positive differences will make the
gap decompositions explicit:

```
DeltaV=V-L(h-g)=T(1+I+jt)+je>0,
DeltaA=A(h-g)-h(a-1)(ci+ell*j)
      =c[h(1+I)+M]+j*ell*(h-ag)>0,
DeltaJ=(h-g)Jb-h(a-1)I
      =(h-ag)(1+I)+g(a-1)>0.                      (4)
```

These identities, and every gap decomposition below, are independently
expanded as integer polynomials by `positive_certificate.verify()`.

## The branch C49<=0

Using (3)–(4), the exact decomposition is

```
hj*Nminus = hj*G*J*DeltaV
  +L{DZ*J(h-g)
      +w[DeltaA*J+h(a-1)((cI+j)J+jz(J-DB))]}.
```

Every term is positive: in particular `J-DB=aI*Q>0` and `z>0`.
This contradicts (1).

## The branch C49>=0: the threshold in b

Only `Q,DB,J,K` depend on `b`, and they are affine. Thus `Nplus` is affine
in `b`. At the lower bound `b0=DA/M`, direct identities give

```
J(b0)=hjR/M, DB(b0)=hB0/M,
B0=jDA-aiW,
M*Nplus(b0)=hR*N0,
N0=j*G*H*V+(a-1)L*F*B1,
B1=[(c-1)i+ell*j]E+ell(1+d)B0.
```

The threshold remainder is strictly positive:

```
P0=(ci+ell*j)H-B1
  =iE+(1+d)(ciDA+a*i*ell*W)>0.
```

Consequently

```
h*N0 = hj*G*H*DeltaV
       +L[DZ*H(h-g)+w*DeltaA*H+w*h(a-1)P0]>0.     (5)
```

Hence `Nplus(b0)>0`. No assertion is made that the threshold itself
realizes all the originally selected face signs.

## Three exact positive-polynomial certificates

The slope proof uses the three margins

```
Dmargin=Z*DA-c*k*M*h,
Fmargin=Z*W+c*k*M*(1-g),
Cmargin=j*Z*DA+c*k*M[h*k+P(1-g)].                 (6)
```

They are strictly positive under the hypotheses already established. Here
is a finite, reproducible certificate of this assertion. Put `a=1+A0`,
`r=c/ell`, and keep `z=c+ell-1`. Then all nine variables

```
A0,I,j,g,M,u,v,z,r
```

are strictly positive, and the following change of coordinates is exact:

```
c=(1+z)r/(1+r), ell=(1+z)/(1+r),
t=(v+z)/c, k=1+I+jt+u, h=(M+gP)/j,
P=1+(1+A0)(j+I).
```

Define the polynomial numerators

```
cn=r(1+z), rd=1+r,
kn=cn(1+I+u)+j(v+z)rd, hn=M+gP,
an=cn*P+(1+A0)j(1+z),
zn=hn(j*rd+kn)+j(1-g)an,
dan=P*j*cn+kn*hn, wn=j*cn+kn*g.
```

Clearing positive denominators in (6) gives exactly

| Margin | Positive denominator | Numerator | Positive monomials |
|---|---|---|---:|
| Dmargin | `j^2*cn*rd` | `zn*dan-j*cn*kn*M*hn` | 1306 |
| Fmargin | `j*cn*rd` | `zn*wn+j*cn*kn*M*(1-g)` | 411 |
| Cmargin | `j*cn*rd` | `zn*dan+kn*M[hn*kn+P(1-g)j*cn]` | 1314 |

After expansion each of the 3031 nonzero integer coefficients is strictly
positive; the minimum coefficient in each polynomial is 1. The small sparse
integer implementation reconstructs these coefficients. An independent
SymPy calculation substitutes directly into (6), clears the displayed
denominators, and compares every coefficient against the sparse expansion.
Both computations pass under Python `-O`; the complete coefficient hashes
are recorded in `positive-exact-certificate.json` and
`independent-coefficient-comparison.json`.

These are positivity certificates on a domain containing the relevant
physical points. No independent-sign assumption on the effective parameters
is used: every actual point satisfying the established hypotheses maps to
the strictly positive coordinates above.

## Positive slope and contradiction

The three margins imply a further strictly positive remainder:

```
Rstar=j*Z*H+c*k*M*F
     =jd*Dmargin+jeM(Z+ckh)+jf*Fmargin+Cmargin>0.   (7)
```

Write `dNplus/db=g*Slope`. With

```
Y=zH-A49(1+d-fI),
Slope=G*H*V*Jb+(a-1)L*F*Y,
D1=ciDA*Jb+a*ell*j(I*DA+W),
Y1=cI*P+j+a*ell*jI,
Xplus=(1+d)D1+eM*Y1+f(jW+jI*DA)>0,
```

the cancellation identity is

```
(ci+ell*j)H*Jb-jY=Xplus-cI*kM*f.
```

The complete slope has the positive decomposition

```
hj*Slope = hj*G*H*Jb*DeltaV
  +L{DZ*H*DeltaJ
      +h(a-1)I[PZ*H+f*Rstar]
      +w*h(a-1)Xplus+w*DeltaA*H*Jb}>0.             (8)
```

All factors have been proved positive; in particular the potentially
negative cancellation term is absorbed by (7). Thus `Nplus` has positive
slope. Since `b>=b0`, (5) implies `Nplus(b)>=Nplus(b0)>0`, contradicting
(2). Both possible signs of `C49` are now excluded.

## Replacing or supplementing face12 by face14

On face14, species2 has population `1+b>0` and does not enter the resident
equations for species3 or4. Removing it leaves the same positive face12
equilibrium. Growth in rows1,3,4,6 is unchanged, while growth in row5
decreases by `g(1+b)>0`. Replace the weight on14 by the same weight on12;
if both are present, combine them. This preserves the nonpositive mean
inequalities used above and leaves positive weights on all five supports.
The five growth guards concern only the other four supports. Thus the
same contradiction applies to all three stated variants.

## Verification boundary

`positive_certificate.py` provides the exact identity/positivity replay and
an applicability guard for only this signed pattern, the three selectors,
positive resident Cramer facts, and the four strict/one weak growth signs.
The caller must provide the established positive full equilibrium, active
record, and strictly positive selected weights. Malformed records and
conflicting high/low flags are rejected.

The focused guard audit accepts all three valid variants and rejects 177
malformed or omitted-guard fixtures. Independently solving the actual
resident matrices with SymPy verifies all six determinants, 17 resident
coordinates, and 36 growth equations; `independent-matrix-audit.json`
records these 59 checks. The coefficient comparison and matrix audit bind
the exact certificate source hash, as does the guard audit.

The argument is a written inequality proof supported by independent exact
polynomial arithmetic, not an end-to-end Lean formalization. No numerical
sample, solver timeout or unverified sign inference is used. A complete
class certificate still requires fresh root enumeration, full selector
coverage, and strict replay of every remaining arithmetic obligation.
