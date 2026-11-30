# A completed w-only exclusion for the source pair 23 and 39

All indices are displayed species0–5. The literal normalized matrix is

```
M = [-1,a,0,0,-b,c; -d,-1,e,0,0,0; 0,0,-1,-f,0,g;
     0,0,h,-1,i,0; j,0,0,0,-1,0; -k,0,0,-l,-w,-1],
r = -M*1,
```

and all thirteen magnitudes are strictly positive. Select both source
faces23 and39, fixed faces27 and57, and a nonempty subset of terminal
faces44,45,46. Every selected face is a physical resident equilibrium:
the selected coordinates are strictly positive, absent coordinates vanish,
and every resident growth rate is zero. Every selected face has strictly
positive mixture mass. The conclusion is that the weighted mean growth
vector cannot be componentwise nonpositive.

The three intended surviving applications are {23,27,39,44,57},
{23,27,39,44,46,57}, and {23,27,39,45,57}. The theorem also permits other
nonempty terminal subsets, but no class verdict follows from this local
proof alone. Nonzero optional u/v entries are outside its scope.

## Actual aggregation and the first signs

Let A,E,B,D be the actual equilibria on23,39,27,57. Normalize the original
positive source masses to form S, and normalize the original positive
terminal masses to form C. Denote the source, B, terminal and D total masses
by alpha,beta,gamma,eta>0. Affinity preserves all growth rows. In particular

```
S0,S1,S2>0, S3=0, S4,S5>=0, g0(S)=g1(S)=g2(S)=0;
C2,C3,C5>0, C0,C1>=0, C4=0, g2(C)=g3(C)=g5(C)=0.
```

Write q2=1+f-g. It is strictly positive because the actually selected
physical face23 has A2=q2>0. Resident row2 gives E2=q2+gE5 and therefore
S2=q2+gS5. Positivity of q2 is not inferred merely from S2>0; the selected
face23 is essential to this step.

Define

```
GA=g4(S), US=-g5(S), EB=-g2(B), GB=g5(B),
GC=g1(C), VC=-g4(C), GD=g2(D), ID=-g1(D), Ec=g0(C).
```

A hypothetical componentwise nonpositive mean growth vector gives

```
g3(S)<=0, Ec<=0,
alpha GA<=gamma VC, eta GD<=beta EB,
gamma GC<=eta ID, beta GB<=alpha US.
```

These are actual mean-row consequences. No individual missing-growth sign,
threshold involving w, source-population upper bound, or cycle-product
condition is an additional premise.

Use the positive constants

```
P=1+ad, Q=P+bj, K=1+ck, H=1+fh+ghl,
L=K(1+fh)+ghl, Jw=k+ijl+jw, DE=P+k(aeg+c),
N=bjH+cfhk+cijl+ck+fh+ghl+1, Nw=N+jcw(1+fh).
```

The principal determinants for23,39,27,44,45,46,57 are Q,DE,Q,H,L,H,
1+bj+cJw respectively. They are all strictly positive. For p=(ae+c)/Q>0,
the actual fixed-face formulas give

```
B0=1-p, B4=1-jp, B3=1-h-ijp,
GB=1+(k+jw)p+l(1-B3)>0,
(1+bj+cJw)GD=Nw+a(fij+gJw)>0.
```

The saturated rows involving GB and GD force US>0 and EB>0.

## The source comparison and a population bound

Literal source-to-B equations, evaluated at the actual average S, give

```
Pfi GA-Q EB
 = [fij ae+Q(1+fh)]q2
   +[fij(aeg+c)+Qfhg]S5-Qf*g3(S) > 0.
```

The first term is strictly positive, the second nonnegative and the last
nonnegative. Hence GA>0 and GA/EB>Q/(Pfi). Saturated row4 now forces VC>0.
Since C4=0, VC=j(1-C0)-1>0, so C0<1.

The common row3 comparison to physical B is particularly useful:

```
g3(S)=hS2+B3+i(S4-B4)<=0.
```

Because S2,B3>0, it follows that S4<B4=1-jp<1. Together with physical
nonnegativity, V=S4 satisfies 0<=V<1. No bound on S5 or E5 is used.

## A positive decomposition for the source-to-terminal remainder

Set

```
T=S0-C0, X=C2-S2, R=C3>0, Z=C5-S5, V=S4.
```

Actual common resident equations give

```
hX=R+iV-g3(S)>0, gZ=X+fR>0.
```

Thus X,Z are strictly positive, even though the source contains species5.
The row5 difference is

```
US=kT-lR+wV-Z.
```

The required strict inequality is lR+Z-wV>0. Multiplying by hg>0 and
using the preceding two resident differences gives

```
hg(lR+Z-wV)=H R+(i-hgw)V-g3(S).
```

The terminal resident rows2,3,5 also imply

```
H R=H+hg[k(1-C0)+w]-i.
```

Substitution produces the exact positive decomposition

```
hg(lR+Z-wV)
 = (1-V)H R + V[H+hgk(1-C0)] - g3(S) > 0.
```

The first term is strictly positive because V<1 and R>0. The second is
nonnegative because V>=0 and C0<1. The last term is nonnegative by
saturation. This establishes US<kT and therefore T>0.

In particular, no E5<1 assumption is hidden here. That proposed shortcut
has exact counterexamples under the physical/sign guards in the separate
`../e5-order/diagnostic.json`; the positive decomposition works without it.

Actual row0/row1 differences, retaining both possible terminal residents,
give

```
aGC=PT+bV+cZ-Ec+aeX>PT.
```

Hence GC>0 and GC/US>P/(ak). Saturated row1 forces ID>0. The terminal
population C1 may be positive: it is eliminated through the actual row0
equation rather than set to zero.

## Terminal and fixed-face comparisons

For terminal-to-D differences set t=D0-C0, x=C2>0, W=D4>0, Y=C1>=0.
The literal equations give

```
Ec=Kt+aY-clh x+[b+c(li+w)]W,
GD=Hx-[i(f+gl)+gw]W-gkt, VC=jt-W,
K(jclh GD-L VC)=K Nw W+jaKH Y-jKH Ec>0.
```

The last inequality uses the strict first term and the two nonnegative
terms. Therefore GD/VC>L/(jclh), including an actual terminal44/46 mixture.

For the fixed faces put t=D0-B0, z=D5>0. Then

```
GB=Jw t+z, ID=dt-B1, aID=Qt-cz,
QGB-aJw ID=(Q+cJw)z>0.
```

Thus GB/ID>aJw/Q.

## Strict product contradiction

All eight aggregate rates are now strictly positive. Multiplying the four
saturated inequalities and cancelling only positive masses and rates gives

```
GA GD GC GB/(EB VC US ID) <= 1.
```

The four strict comparisons give instead

```
GA GD GC GB/(EB VC US ID)
 > [Q/(Pfi)] [L/(jclh)] [P/(ak)] [aJw/Q]
 = L Jw/(fijclhk) > 1,
```

where

```
L Jw-fijclhk=kL+ijl(1+fh+ck+ghl)+Ljw>0.
```

This contradiction proves the theorem, including equality in either unused
saturated row.

## Verification and precise scope

`verify.py` constructs the seven principal face systems independently of
the scanner or gate. It compares inverse and Cramer solutions, checks all
resident equations, all six source/terminal endpoint pairs, the crucial
positive-decomposition identity, both fixed comparisons, and the strictly
positive final coefficient gap. The identities extend to the original
normalized averages because they are affine separately in S and C.
Four deliberately false identities are rejected. `verification.json`
records these exact checks; this note supplies the strict-inequality and
mass argument.

A separate certificate must authenticate canonical matrix entries, masks,
resident physicality and full root coverage before any class promotion.
Positive original row speeds preserve componentwise mean-growth signs
after normalization by a positive full equilibrium. This local exclusion
is not an end-to-end Lean or ODE permanence claim, and it does not change
any public census or prior checkpoint.
