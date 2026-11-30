# A shared source-ratio and population-compensation exclusion

This is a universal local mixture theorem, not a full-class verdict. All
indices are zero-based and supports are binary masks. Canonical bindings
and the seventeen permitted support families are in nested_certificate.json.

Let a,b,c,f,g,h,i,j,k,l be strictly positive and d,e,ell,m be nonnegative.
Assume a positive full equilibrium and positive resident equilibria on all
occupied supports. Each family has mandatory supports 13 and 28, a nonempty
subset of {56,58}, and a nonempty subset of {3,7,11} containing 3 or 11.
We retain families of at most six supports. No additional rooted growth-sign
flags are needed. Only mean-growth rows 0,1,2,3,4 are used.

Normalize the full equilibrium to one and the diagonal to -1 by positive
coordinate and growth-row scalings. This preserves the algebraic mixture
problem; no common time reparametrization is claimed. Write

    B = [-1, a, 0, b, 0, ell]
        [-c,-1, 0, 0, 0, 0  ]
        [-d, e,-1,-f, 0, 0  ]
        [-g, 0, h,-1,-i,-m  ]
        [ 0, 0, 0, j,-1,-k  ]
        [ 0, 0, 0, 0, l,-1  ],       r=-B*1.

The four canonical cases specialize respectively (d,m)=(0,0), (e,m)=(0,0),
(ell,m)=(0,0), and (e,ell)=(0,0). Every remaining named coefficient in each
specialization is strictly positive. The algebra also allows simultaneous
zero values of d,e,ell,m. This is an algebraic support-mixture theorem;
cycle admissibility and dynamical permanence enter the separate full-class
coverage argument.

## Exact faces and growth

Define

    q=g+hd, L=1+hf, W=b+ell, I=1+c,
    D0=1+ac, D1=L+bq, D2=L+ij,
    D3=1+ij+kl+jml, D11=D0+bg, B3=1+kl,
    C=j-k-1, D=l-1,
    N1=i+m-he+q(a+ell), N2=q-he+m-ik, Z=B3(g-h),
    A0=(1+f)D0+(d+ce)W,
    B0=(h-1-i-m)D0-gW,
    E0=hA0-B0 = D0(1+i+m+hf)+(g+h(d+ce))W,
    S0=D0(h-i-m)-g ell,
    xnum=(1-a-ell)D1+bN1,
    unum=(1-e+d(a+ell))D1-(db+f)N1,
    Fnum=c*xnum-I*D1, Gnum=(1+k)D1+jN1,
    Hnum=(a+ell-1)D2-bN2,
    Jnum=(1+lk)D2+ljN2,
    Knum=(1-a)D3+(b B3+ell lj)(g-h),
    Mnum=(e-1-d)D3+fZ, V5num=D3+lj(g-h),
    A11num=D11+fS0+(d+ce)(b(h-i-m)+ell),
    C11num=jS0-(1+k)D11.

All denominators D0,D1,D2,D3,D11 are positive, including at optional-zero
boundaries. The resident numerator dictionaries are:

| support | denominator | resident numerators, indexed by species |
|---|---|---|
| 3 | D0 | 0:D0-W; 1:D0+cW |
| 7 | D0 | 0:D0-W; 1:D0+cW; 2:A0 |
| 11 | D11 | 0:D11-b(h-i-m)-ell; 1:D11+c(b(h-i-m)+ell); 3:D11-S0 |
| 13 | D1 | 0:xnum; 2:unum; 3:D1+N1 |
| 28 | D2 | 2:(1+d-e)D2-fN2; 3:D2+N2; 4:(1+k)D2+jN2 |
| 56 | D3 | 3:D3+Z; 4:D3+j(g-h); 5:V5num |
| 58 | D3 | 1:I D3; 3:D3+Z; 4:D3+j(g-h); 5:V5num |

Set A=A0/D0, Bv=B0/D0, E=E0/D0, F=Fnum/D1, G=Gnum/D1,
H=Hnum/D2, J=Jnum/D2, K=Knum/D3, M=Mnum/D3,
A11=A11num/D11, C11=C11num/D11. The complete growth table is

| support | row0 | row1 | row2 | row3 | row4 | row5 |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 0 | 0 | A | -Bv | -C | -D |
| 7 | 0 | 0 | 0 | E | -C | -D |
| 11 | 0 | 0 | A11 | 0 | -C11 | -D |
| 13 | 0 | -F | 0 | 0 | G | -D |
| 28 | -H | I | 0 | 0 | 0 | J |
| 56 | K | I | -M | 0 | 0 | 0 |
| 58 | K+aI | 0 | -M+eI | 0 | 0 | 0 |

In particular A>0, E>hf>0 and E+Bv=hA. If only 58 is occupied, the
56 block has the same positive residents on 3,4,5: species1 does not feed
those rows. We may therefore use its block coordinates without assuming
56 itself is an occupied support.

## Separate the possible source blocks

Suppose positive weights on every occupied support give nonpositive mean
growth in every species. At source11 the exact identity

    x3(11) = (D11-S0)/D11 = -B0/D11

implies Bv<0. The mean row3 inequality is -Bv*w3+E*w7<=0. Thus if 11 is
occupied, neither 3 nor 7 can be occupied. This immediately excludes all
mixed-source families containing 11 together with 3 or 7.

It remains to consider sources 3, optionally 7, or source11 alone. Normalize
the weight of 3 or 11 to one. Let beta>0 and gamma>0 be the weights at 13
and 28, and omega>0 the combined weight at 56 and 58. Let theta in [0,1]
be the fraction of this terminal weight at 58, and set

    Mtheta=M-eI theta, Ktheta=K+aI theta.

In the first source case, let eta>=0 be the weight at 7 (zero if absent).

## Forced signs from saturation

Mean row1 gives F beta >= I[gamma+(1-theta)omega]>0, hence F>0.
Write x=x0(13)>0, u=x2(13)>0, X=x3(13)-1=N1/D1. Then

    x=1-a-ell+bX, F=c(x-1)-1,
    Fnum=bc(i+m-he)-bq-(D0+c ell)L.

Thus X>0 and i+m>he. In particular G=1+k+jX>0.

For sources 3(+7), row3 gives E eta<=Bv, so Bv>=0 and h>i+m.
It follows that e<1; also row4 gives C>0. The source contribution to row2
is A>0.

For source11 alone, put sigma=S0/D11=1-x3(11). Row4 gives
C11>=G beta>0, so sigma>0 and h>i+m. Physical x3(11)>0 gives sigma<1.
Hence e<1 and C>0, since

    C11=j sigma-(1+k) < C sigma.

The row2 growth is exactly

    A11=1+f sigma+(d+ce)(b sigma+ell)/D0 > f sigma>0.

There is no -e term here: species1 is a resident of 11.

Let Asrc be A or A11 in the respective cases. Mean row2 gives
Asrc<=Mtheta omega, so Mtheta>0 and M>0. Set Apos=1+d-e>0 and
z=x3(56)-1=Z/D3. Since M=fz-Apos, we obtain z>0, g>h, and q>i+m.
The exact resident identity

    q(x-1)=i+m-he-LX

now implies x-1<(i+m)/q<1. Consequently 0<F<c-1<I. This also forces
c>1, rather than assuming it from face feasibility.

The exact row2 population identity is

    f(z-X)=M+u+dx>0.

Hence z>X>0. Put v=x5(56)>0. Then

    K=x+b(z-X)+ell v>0.

Thus Ktheta>0, and mean row0 implies H>0. These deductions use neither
mean row5 nor any assumption l>1.

## The shared source ratio

For sources 3(+7), row4 and E eta<=Bv give

    G beta <= C(1+eta) <= ChA/E < CA/f.

For source11, the formulas above give

    G beta <= C11 < C sigma < CA11/f.

Therefore both source blocks obey the same strict inequality

    fG beta < C Asrc.

## Population compensation

Put k1=1+k, Y=x3(28)-1, and w=x4(28)>0. We have

    H=b(X-Y)-x, G=k1+jX, C=j-k1, w=k1+jY,
    K+H=b(z-Y)+ell v.

Two exact identities give all the needed compensation:

    j(bG-CH)=b[k1^2+j k1 X+Cw]+jCx>0,

    Comp=G(K+H)-CHz
        =(z-X)(bG-CH)+Gx+H k1(1+X)+ell Gv>0.

Every strict sign in these lines has already been obtained. The optional
ell term is nonnegative and may vanish. In particular K+H>0. Thus

    Gap = IfG(K+H)-CFHM
        = f(I-F)G(K+H)+fF Comp+CFH Apos > 0.

This short compensation identity replaces a coefficient expansion or an
unsupported bound on x5(56). In fact x5(56)=1+lj(g-h)/D3>1 here; no
upper bound on that coordinate is used.

## Terminal insertion and final contradiction

Always

    aI-H=D0-ell+bY.

For sources 3(+7), physical source3 gives D0>b+ell and physical28 gives
1+Y>0, so aI-H=(D0-b-ell)+b(1+Y)>0.

For source11, physical x0(11)>0 gives D0>b sigma+ell. Further,
C11>0 gives sigma>k1/j, whereas w=k1+jY>0 gives Y>-k1/j>-sigma.
Therefore aI-H=(D0-b sigma-ell)+b(Y+sigma)>0 in this case too.

The remaining mean inequalities are

    Asrc <= Mtheta omega,
    H gamma >= Ktheta omega,
    F beta >= I[gamma+(1-theta)omega].

Combining them with fG beta<C Asrc gives

    IfG[K+H+theta(aI-H)] < CFH Mtheta.

But theta>=0, aI-H>0, e>=0, and Mtheta=M-eI theta<=M imply

    IfG(K+H) < CFHM,

contradicting Gap>0. This includes theta=0, theta=1 and interior mixtures,
as well as eta=0. Therefore all seventeen families are excluded.

## Exact verification and limits

nested_certificate.py verifies 67 exact integer-polynomial identities:
seven positive principal determinants, all 42 face equations, and eighteen
source, resident and compensation identities. It binds four canonical
patterns to explicit permutations and their exact optional-zero domains.
All checked identities continue to hold when optional parameters vanish.

The strict applicability wrapper accepts only those four exact keys,
one of the seventeen sorted support families, physical occupied supports,
positive resident Cramer facts, and consistent well-formed sign records.
No additional growth-sign flags are required. Positive full equilibrium
is a standing premise of the surrounding classification framework.

The universal positivity and inequality argument is the written proof;
the identity checker supplies exact algebraic verification. Full-class
closure additionally requires fresh enumeration of every root and complete
coverage of all selectors, followed by independent arithmetic replays.
The bounded fixed-matrix experiments in this directory are exploratory
only and supply no proof premise or class verdict.
