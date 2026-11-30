# A completed w-only extension for all 49 original support families

All indices are displayed species 0–5. Consider

```
M = [-1,a,0,0,-b,c; -d,-1,e,0,0,0; 0,0,-1,-f,0,g;
     0,0,h,-1,i,0; j,0,0,0,-1,0; -k,0,0,-l,-w,-1],
r = -M*1,
```

with all thirteen magnitudes strictly positive. Select a nonempty subset
of sources7,15,23, both fixed faces27,57, and a nonempty subset of terminals
44,45,46. Every selected face is a physical resident equilibrium, and every
selected face has strictly positive mass. Then the weighted growth vector
cannot be componentwise nonpositive. These choices give49 local families.

This is a local theorem for the w-only matrix. It excludes seven of the ten
currently surviving w-only selections; the three selections containing39
are outside its scope. It is not a full class certificate, an ODE permanence
proof, or a result for nonzero optional u/v entries.

## Aggregation without changing any mass

Normalize the actual selected source masses to obtain population S and
the actual selected terminal masses to obtain population C. Let their
positive total masses be alpha and gamma. Let B,D be the actual equilibria
on27,57, with positive masses beta,eta. All common resident equations are
preserved by affinity. We have

```
S0,S1,S2>0, S3,S4>=0, S5=0, g0(S)=g1(S)=g2(S)=0;
C2,C3,C5>0, C0,C1>=0, C4=0, g2(C)=g3(C)=g5(C)=0.
```

Define

```
GA=g4(S), UA=-g5(S), EB=-g2(B), GB=g5(B),
GC=g1(C), VC=-g4(C), GD=g2(D), ID=-g1(D), Ec=g0(C).
```

The saturated rows would give

```
g3(S)<=0, Ec<=0,
alpha GA<=gamma VC, eta GD<=beta EB,
gamma GC<=eta ID, beta GB<=alpha UA.
```

These are consequences of the hypothetical mixture. No individual
missing-species sign is supplied as an applicability assumption.

Set

```
P=1+ad, Q=P+bj, K=1+ck, H=1+fh+ghl,
L=K(1+fh)+ghl, Jw=k+ijl+jw,
N=bjH+cfhk+cijl+ck+fh+ghl+1, Nw=N+jcw(1+fh).
```

The principal determinants on7,15,23,27,44,45,46,57 are, respectively,
P, P(1+fh), Q, Q, H, L, H, 1+bj+cJw; all are positive.

## The first signs and two strict source bounds

With p=(ae+c)/Q>0, the fixed-face formulas are

```
B0=1-p, B4=1-jp, B3=1-h-ijp,
GB=1+(k+jw)p+l(1-B3)>0,
(1+bj+cJw)GD=Nw+a(fij+gJw)>0.
```

Thus saturated rows5 and2 force UA>0 and EB>0. The actual source-to-B
resident differences give

```
EB=f(B3-S3)-S2,
f*g3(S)=(1+fh)S2+EB+fi(S4-B4).
```

Because S2>0, EB>0 and g3(S)<=0, these imply

```
S3<B3<1, S4<B4<1.
```

These bounds, rather than an assumed sign of a coefficient polynomial,
control the new w term. The exact first comparison is unchanged:

```
Pfi GA-Q EB=[fij ae+Q(1+fh)]S2-Qf*g3(S)>0.
```

Consequently GA>0 and GA/EB>Q/(Pfi). Saturated row4 forces VC>0. Since
C4=0, VC=j(1-C0)-1>0, and therefore C0<1.

## The repaired cross comparison

Write T=S0-C0, X=C2-S2, R=C3-S3, Z=C5>0, V=S4>=0.
The common resident rows give

```
X=-fR+gZ, R=hX-iV+g3(S),
(1+fh)X=fiV+gZ-f*g3(S)>0.
```

Thus X>0. The row5 difference is

```
UA=kT-lR+wV-Z.
```

It would be invalid to simply discard +wV. Instead the terminal resident
row5 gives the exact compensating identity

```
lR+Z-wV
 = 1+k(1-C0)+l(1-S3)+w(1-S4) > 0.
```

Every displayed summand is strictly positive, using C0<1 and the two
derived source bounds. Hence UA<kT and T>0. No assumption R>0 and no
source-separation argument is needed.

The actual rows0/1, retaining the terminal residual, give

```
aGC=PT+bV+cZ-Ec+aeX>PT.
```

Therefore GC>0 and GC/UA>P/(ak). Saturated row1 forces ID>0.

## The other two comparisons

For the terminal-to-D comparison put t=D0-C0, x=C2>0, W=D4>0,
Y=C1>=0. Literal rows give

```
Ec=Kt+aY-clh x+[b+c(li+w)]W,
GD=Hx-[i(f+gl)+gw]W-gkt, VC=jt-W.
```

Elimination gives

```
K(jclh GD-L VC)=K Nw W+jaKH Y-jKH Ec>0.
```

The first term is strictly positive and the others are nonnegative. This
retains Y and so includes terminal mixtures containing46. We obtain
GD/VC>L/(jclh).

For the fixed faces put t=D0-B0, z=D5>0. The exact identities

```
GB=Jw t+z, ID=dt-B1, aID=Qt-cz,
QGB-aJw ID=(Q+cJw)z>0
```

give GB/ID>aJw/Q.

## Contradiction

All eight rates are now strictly positive. Multiplication of the four
saturated inequalities and cancellation of the positive masses gives

```
GA GD GC GB/(EB VC UA ID) <= 1.
```

But the four strict comparisons give

```
GA GD GC GB/(EB VC UA ID)
 > [Q/(Pfi)] [L/(jclh)] [P/(ak)] [aJw/Q]
 = L Jw/(fijclhk) > 1,
```

where the last inequality is the positive polynomial identity

```
L Jw-fijclhk=kL+ijl(1+fh+ck+ghl)+Ljw>0.
```

This is the desired contradiction, including equality in either unused
saturated row.

## Audit and scope

`verify.py` freshly constructs all eight literal face systems. It checks
the determinants, inverse/Cramer population agreement, resident equations,
all source-to-B identities, all nine source-to-terminal pairs, every
terminal-to-D residual identity, fixed-face identities and final positive
gap. The relevant expressions are affine separately in S and C, so the
endpoint checks authenticate the same equations at the original normalized
averages. Four deliberately incorrect identities are rejected, including
discarding the w term at source23.

The executable imports no scanner or coverage gate. Its `verification.json`
records the exact algebra; this note supplies the implication and strict
inequality argument. A separate gate must bind the literal canonical
matrix, all selected resident assumptions and all selected masks. Positive
original row speeds preserve componentwise mean-growth signs after the
normalization by a positive full equilibrium. No virtual physical state or
weight replacement is used. All public class counts remain unchanged.
