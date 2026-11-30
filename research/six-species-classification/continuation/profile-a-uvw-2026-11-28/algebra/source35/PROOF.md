# Source35 with common resident species5

This is a local saturation exclusion, not a class verdict. Use the literal normalized matrix

```
M = [-1,a,u,0,-b,c; -d,-1,e,0,0,v; 0,0,-1,-f,0,g;
     0,0,h,-1,i,0; j,0,0,0,-1,0; -k,0,0,-l,-w,-1],
r=-M*1,
```

with a through l strictly positive and u,v,w nonnegative. Let A be the actual physical equilibrium on face35, D the actual physical equilibrium on57, and C the normalized average of a nonempty selection of physical terminals44/46. Face53 may additionally be selected; call its actual physical equilibrium E. Keep every original selected mass. Write their masses as alpha,beta,gamma>0 and eta>=0, where eta=0 means E is absent. If eta>0, E is required to be physical. The theorem excludes componentwise nonpositive mean growth for all six such support families. No additional unselected face49 or root-specific invasion guard is assumed.

All these communities contain species5. A has coordinates2,3,4 zero and positive coordinates0,1,5, with resident rows0,1,5 zero. C has C0=C4=0, C1>=0 and C2,C3,C5>0, with resident rows2,3,5 zero. D has D1=D2=0 and positive coordinates0,3,4,5, with resident rows0,3,4,5 zero. When selected, E has E1=E3=0 and positive coordinates0,2,4,5, with resident rows0,2,4,5 zero.

## The mandatory fixed face has strictly positive row2 growth

Put

```
H=1+fh+ghl, Jw=k+ijl+jw,
N=bjH+cfhk+cijl+ck+fh+ghl+1,
Nuw=N+u[gk+ji(f+gl)]+jw[c(1+fh)+gu].
```

Direct elimination of D's literal resident rows gives

```
(1+bj+cJw)*g2(D)=Nuw+a(fij+gJw)>0.
```

The denominator and numerator are strictly positive even when optional coefficients vanish. Thus g2(D)>0. In the hypothetical saturated mean, only A and D contribute to row2, because C and E have that row resident. Therefore

```
alpha*g2(A)+beta*g2(D)<=0,
```

forces g2(A)<0. Row0 has only the terminal contribution, so saturation also gives g0(C)<=0. Both signs are derived from the actual mean; they are not additional gate assumptions.

## Both fixed communities have positive row1 growth

The following calculation applies to F=D and, when selected, F=E. In either case F1=0; F2,F3,F4>=0; row5 is resident; and g2(F)>=0 (strict for D and zero for E). Subtracting the actual row2 equations gives

```
g*(F5-A5)=g2(F)-g2(A)+F2+fF3>0.
```

Hence F5>A5. Subtracting the two resident row5 equations gives

```
k*(A0-F0)=F5-A5+lF3+wF4>0,
```

so A0>F0. Finally resident row1 at A yields

```
g1(F)=d*(A0-F0)+A1+eF2+v*(F5-A5)>0.
```

This proves g1(D)>0 and, if present, g1(E)>0. It uses no upper or lower comparison of E5 with1. In particular, the optional face53 introduces a positive row1 contribution rather than a new loss.

## The actual terminal average also has positive row1 growth

Resident row2 at C gives

```
g*(C5-A5)=C2+fC3-g2(A)>0.
```

Thus Z=C5-A5>0. Let P=1+ad and q=ae+u, both strictly positive. Subtracting the combined rows0+a*row1 at A and C gives

```
a*g1(C)=P*A0+q*C2+(c+av)*Z-g0(C)>0.
```

Here A0>0, C2>0, Z>0 and g0(C)<=0. The identity retains the actual C1 contribution inside g0(C) and g1(C), so it applies to the original terminal average, including a mixture containing46. No virtual terminal point is substituted.

## Contradiction with saturated row1

Since g1(A)=0, the hypothetical saturated row1 is

```
beta*g1(D)+gamma*g1(C)+eta*g1(E)<=0.
```

Its first two terms are strictly positive, and its optional final term is nonnegative. This is impossible. If E is absent, simply omit its coordinate and its term; no equilibrium on53 is required to exist. All original masses are preserved. Equality in any unused saturated row is allowed.

The proof uses only rows0,1,2 of the hypothetical mean, physical selected populations and the literal resident equations, including resident row5. It works when any optional parameter is zero. For original unnormalized systems, the usual positive equilibrium abundance normalization retains positive row speeds; division of each entire mean-growth row by its positive speed preserves the inequalities. This does not identify independent row scaling with a common time change.

## Exact audit and application scope

`verify.py` independently constructs the literal matrix, checks generic population/growth difference identities with explicit resident-equation residuals, solves all five selected-face systems by linear elimination, checks their determinants by Berkowitz and confirms the strict positive fixed57 numerator. The generic identities and exact terminal averages are checked directly. Optional-zero boundary cases are covered by positive-polynomial checks in all eight patterns. False controls omit genuine terms and must fail.

The six allowed displayed families are35/57 together with any nonempty subset of44/46, with53 either absent or selected. Canonical permutation, full selected-resident guards, original positive row speeds, complete finite root coverage, independent review and any Lean integration remain separate requirements. No existing certificate or public class verdict is broadened by this note.
