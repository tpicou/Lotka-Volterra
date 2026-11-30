# Positive-source transfer of the two-gap exclusion

This proves the same 17 displayed support-family exclusions for
`7aa462408:582400008`. Its profile-to-canonical permutation is
`(5,2,1,4,3,0)`. The matrix in the two-gap theorem gains one coefficient:
`B[2,1]=m>0`. All twelve original magnitudes remain strictly positive.
Full positive equilibrium and diagonal normalizations are unchanged.
The proof uses the literal changed matrix, not containment of the 12-edge graph.

Use the notation in `../two-gap/TWO-GAP-PROOF.md` and the full source reduction
in `../../../proofs/two-gap-cone.typ`. The denominators
`D0,D1,D2,D3,D11` and all seven principal determinants stay unchanged.
The changed formulas are

```
X=(i-h*m+a*q)/D1,
x=1-a+b*X=1+delta, y=1-m-d*delta-f*X,
Y=(q-h*m-i*k+i*t)/D2,
n=1+d-m-f*Y, w=1+k-t+j*Y,
M=f*z-(1+d-m), N=1+d-m-f*X=y+d*x,
A_s=1+f+(d+m*c)*theta,
E=h*A_s-Bv=h*f+i+1+(q+h*m*c)*theta,
A11=1+f*s+(d+m*c)*theta*s.
```

Here `q=g+h*d`, and `z,w56,v56`, `Bv`, `s`, `F,G,H,J,K,C` retain their
old formulas. The complete growth vectors are those of the previous theorem,
using these changed `A_s,E,A11,M`, with one additional change: row2 at
terminal58 is `-M+m*I0` rather than `-M`. No other growth row changes.

Physical11 still forces `Bv<0`, excluding mixtures with3 or7. In the other
source branch, `E+Bv=h*A_s`, so the same compression gives source gain
`alpha=E/h`; for11, `alpha=A11`. All previously used resident positivity
conditions are retained. Row1 forces `F>0` and `delta>0`, whence
`X=(a+delta)/b>0`. The actual resident `y>0` implies `m<1`.
Row4 forces `C>0`, and physical source coordinates again give `s>0` and
`0<theta*s<1`.

Row2 still forces `M>0`: if `M<=0`, all terminal row2 entries are nonnegative
and the strictly positive compressed source gain makes saturation impossible.
The exact identities

```
f*K-b*M=f*x+b*(y+d*x)>0,
f*i*k*J=D3*M+n*(B3*L_b+i*j)>0
```

are unchanged in form, with the modified `M,n,y`. Thus `K,H,J,D>0`,
`Z=X-Y>0`, and `f*V-M=N>0` follow exactly as before. The terminal58
replacement additionally *decreases* row2 by `m*I0*omega58`; its row0,
row1 and row5 effects are unchanged. Hence the same five-inequality cone and
both necessary gaps `P1<=0,P5<=0` result.

## Both branches remain strict

The source gain identity is now

```
alpha=f*W+(q*R+W)/h+m*(1+c*theta*s).
```

Its new summand is positive. In particular `alpha>f*W`. The compensated
`b*W*G>C*H` proof depends only on the unchanged `G,C,x,H,w` formulas;
the four-positive-term `P1` identity still applies whenever `delta<=1`.

For `delta>=1`, set `p=g/h`, `e=1/h`, `r=i/h`, `u=theta*s`, `R=delta+u`.
The exact source identities become

```
y=p*R+e*(W+Btail),
r=m+(p+d)*delta+(e+f)*X=1-p*u-e*(s+Btail),
alpha=f*W+(p+d)*R+e*W+m*(1+c*u).
```

Thus `r>p*delta`, `N>p*R`, `alpha>f*W`, `alpha>p*R`, and `p<1`
are all retained. With `A=1-p+e*z`, `B=N+f*Z+e*Delta`, the actual middle
row reads

```
r*(w-1)=p+d-m-(e+f)*Y,
B=A+r*(w-1).
```

The terminal equation is unchanged. Consequently

```
L*k=r*j*Delta+B,
R0=p*(1-u)-e*(s+z+Btail),
R0-L=D*A,
R0*J-D*B=w*L
```

hold exactly, and the same proof yields
`0<L<R0<p*(1-u)`, `r*N>R0^2`, and `alpha*G>R0*(G+C)`.
All five summands of the previous `P5` decomposition are therefore positive.
This excludes the entire cone in both branches, including `Btail=0` and
`delta=1`. The argument would also permit `m=0`; the separate dispatcher
here binds only the displayed strict thirteen-interaction key.

## Exact verification and acceptance

`two_gap_positive_source.py` reconstructs the literal changed matrix, all
seven determinants, all 42 growth equations and 16 further reduction
identities (65 total). It then checks 17 normalized/positive-sum identities.
Its gate accepts only the exact key, one of its 17 mapped families, and the
complete physical-resident flags. The scalar Lean lemmas in `TwoGap.lean`
apply unchanged because all their strict hypotheses have been retained or
strengthened. Independent review and complete regenerated scanner coverage
remain separate acceptance layers.
