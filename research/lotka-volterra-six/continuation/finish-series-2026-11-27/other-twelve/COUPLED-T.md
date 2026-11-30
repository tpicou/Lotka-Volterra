# Positive row4<-0 with the complementary row0<-2 absent

Local theorem. Use the coupled matrix from ../COUPLED-EXTENSION.md,
set m=0, and add A[4,0]=t>0. The coefficients a,...,l remain positive,
and n,o>=0. Put P=1+ak, p=l/P, F=f+np, jbar=j+at, Q=1+bh.

The selected families are the six41/45 families of that note, requiring
physical residents and g2(41)>0, or the three57 families of COUPLED-57.md,
requiring only physical residents. The incompatible57+41/45 subsets in
COUPLED-57.md remain excluded. No strictly positive saturated mixture exists.
Whole-class root exhaustion is a separate check.

## Actual source and middle equations

The positive row combination row4+t*row0 removes the new x0 term and
has the old form with j replaced by jbar. On41,45,51,57, row0 is resident,
so all their formulas are the previous formulas with that substitution.
In particular51 has x5=1-p>0. Thus0<p<1. Write

    E=d-1-ep, D=1+dF+ep, U=D-dg, C=b-1+cp,
    L=i(F-g)-1-h-jbar*p-o,
    A0=iF-jbar*p-o, H=-L+A0*U/D,
    G=1+F+g[i+p(ch+jbar)+o]/Q.

For41 the guard gives U>0 and mean row2 gives E>0. For57 put
v0=x4(57)=-L/(1+ig)>0. The identity

    (1+ig)(F-g+gv0)=F+g(h+jbar*p+o)>0

gives U*=U+dgv0>0 before any terminal deduction, so mean row2 again
gives E>0. Therefore d>1.

For22/23 let q=1,s=e-d. For54 let q=1-x5(54),s=x2(54)-1=eq-d.
At54 physical x2 and d>1 imply q>0, while physical x5 implies q<1.
In both branches physical x2 gives s>-1. E>0 gives the useful identity

    e(q-p)=1+s+E>0,                              (1)

so q>p and J=q+ps>q-p>0. We do not assert s>0.
At22 the row3 loss is

    Wt=Fs-1-nJ-g[i+q(ch+j)-os-t]/Q.               (2)

At23 the loss is Wt-gt(1+a)/Q, which is smaller. At54 the actual loss
is exactly(2). Thus the source mean row3 gives

    G*epsilon<=Wt*sigma, Wt>0,                   (3)

using the total source mass sigma. This upper bound retains the larger
actual22 loss; it does not replace the two sources by an unrealizable face.

At22/23, row5 rates are1-k+ls and P(1+ps)>0. Hence mean row5 gives
k>=1+ls. At54 the resident equation is q=k-ls. The row0 source rate at22
or54 is1+aq>0, and it is zero at23. The row0 terminal loss D0=az-1
must therefore be positive. Consequently z>0, u=(k+z)/l>0,
y=(u+ez)/d>0, and v=(y+fu+nz)/g>0 for actual60 populations
x2=1+u,x3=1+y,x4=1+v,x5=1+z. In either source branch u>s.
The identity kD0=PZ, Z=z-pu>0, gives z>pu>ps. The row combination
row5+k*row0 yields J*sigma<=Z*zeta.

The actual terminal row4 equation is

    h=v+ou+iy+jz+t.                              (4)

## Both middle sectors keep their strict compensation

In the41/45 sector, mean row4 gives L>=0 and H*delta45<=L*gamma41.
Using(4),

    i(F-g-y)=1+v+o(1+u)+j(z+p)+t(1+ap)+L>0.

Thus F>g+y, v>u>s and U>dy. Also

    DH-A0dy
      =D(1+v)+i(1+ep)(y+g)+j[Dz+dp(g+y)]
       +o[Du+d(g+y)]+t[D+adp(g+y)]>0.             (5)

The previous affine45 compensation applies unchanged, with jbar in A0,H:
mean row1 forces C>0 and

    R*zeta<=C*gamma41+C'*delta45
            <C*U*gamma41/(dy),
    C'=C-cp*U/D, R=1+bv+cz.

This includes L=0 and either sign of C'. In this sector set C*=C,v0=0.

In the57 sector set C*=C-bv0. Mean row1 gives C*>0. For
Delta=F-g+gv0-y, equations(4) and terminal row3 give the exact identity

    (1+ig)Delta=(F+go)(1+u)+nZ+gj(z+p)+gt(1+ap)>0. (6)

Hence U*>dy and F>g(1-v0). As before,

    g[v-(1-v0)u]=y+nZ+u(F-g+gv0)>0.

If v0<=1, u>s gives v>(1-v0)s. If v0>1 and s>=0, this is immediate
from v>0. If v0>1 and s<0, we will not need that comparison: A below
is already larger than1 because C*>0 and R>1.

The strict population comparison now uses only physical s>-1:

    dyJ-ZE=u(J+pE)+z(1+s)(1+ep)>0.               (7)

This is why the proof remains valid when the new positive input permits
negative source displacement s. All quantities on the right are positive.

## Source comparison, including negative s

Let A=R-C*s. If s<0, A>R>1 directly. If s>=0, the preceding population
comparisons in either sector give

    A=1+s+b[v-(1-v0)s]+c(z-ps)>1.

Set h0=v+ou+iy+jz, so h=h0+t, and Q0=1+bh0>0. The exact gap is

    Q(RG-C*Wt)=Delta0+t*Delta1,

where

    Delta0=Q0[FA+R+C*]+gi(R+C*)
          +g(ch0+j)(pR+qC*)+goA+C*nJQ0,
    Delta1=b[FA+R+C*]+bC*nJ
          +g[pR(c+a)+C*(cq-1)].                 (8)

Delta0 is strictly positive. If cq>=1, every summand in Delta1 is
nonnegative and the first is positive. If cq<1, q>p gives cp<1,
and C*=b(1-v0)-1+cp<b(1-v0). Since C*>0, this also forces v0<1.
The strict middle comparison F>g(1-v0) gives bF>gC*. Since A>1,

    Delta1=(bFA-gC*)+b(R+C*)+bC*nJ
           +g[pR(c+a)+C*cq]>0.

Thus RG>C*Wt in both coefficient regions, including cq=1.

For57, combine U*J>dyJ>ZE, RG>C*Wt and the four actual mean-row
inequalities to contradict J U* R G<=Z E C* Wt.
For41/45, use its compensated row1 bound and the same source inequality
to obtain dy J R G<C E Wt Z, contradicted by(7) and RG>CWt.

## Incompatible middle supports and exact verification

Physical57 implies L<0, so g4(41)=-L>0, while
D*g4(45)=D(1+h)+ig(1+ep)+(jbar*p+o)dg>0. All other allowed faces
have resident4. Therefore the same precise57+41/45 subsets are excluded
by mean row4 without additional invasion signs.

coupled_t.py reconstructs all8 actual faces, checks95 integer-polynomial
identities, binds exactly the four m=0,t>0,n/o zero-or-positive matrices,
and applies the required physical flags and41 growth guard. Large
numerical probes or missing root replays do not supply classification verdicts.
