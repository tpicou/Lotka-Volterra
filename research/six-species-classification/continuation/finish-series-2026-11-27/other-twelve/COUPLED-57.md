# Actual face57 closes the complementary coupled-source sector

This is a local analytic theorem, not a whole-class verdict. The matrix,
coefficient domain, and notation P,Q,p,F are those of ../COUPLED-EXTENSION.md:
a,...,l>0, m,n,o>=0, P=1+ak, Q=1+bh, p=(l+km)/P,
F=f+np, and the full equilibrium is normalized to 1.

The selected supports in display coordinates are one of

* (22,51,57,60),
* (22,23,51,57,60),
* (51,54,57,60).

Every selected resident coordinate is strictly positive. No extra strict
invasion-rate guard is assumed. There is no mixture with strictly positive
weights on the selected supports and all six mean growth rates nonpositive.
All optional coefficients can vanish independently.

## Actual face57 and the noncircular sign deductions

Set E=d-1-ep, U=1+d(F-g)+ep, C=b-1+cp,
L=i(F-g)-1-h-jp-o and T=1+ig. Its actual determinant is PT>0.
The actual face57 populations and nonresident growth rates are

    x0=1-m+ap, x3=1+F-g+g*v0, x4=v0=-L/T, x5=1-p,
    g1=-C*, C*=C-b*v0,
    g2=U*, U*=U+dg*v0.

Thus v0>0 and p<1. The identity

    T*(F-g+g*v0)=F+g(h+jp+o)>0

implies U*>0 before any terminal sign or growth assumption is used.
Row2 of the mixture, where the only nonzero terms are U* at57 and -E
at51, therefore forces E>0 and d>1.

The source and terminal deductions from COUPLED-EXTENSION.md now apply
with their actual populations and with57 in place of41. They are recorded
here to make the dependency explicit. At22/23 put q=1, s=e-d; at54 put
q=1-x5(54), s=x2(54)-1=eq-d. The physical54 coordinates and d>1 give
0<q<1 in that branch. At either source the row3 loss is

    W=(f+go/Q)s-1-nq-g[i+q(ch+j)]/Q.

Since g3(51)=G=1+F+g[i+p(ch+j)+o]/Q>0, mean row3 forces W>0,
hence s>0. At22/23 mean row5 forces k>=1+ls, since the23 row5 rate
is P(1+ps)>0. At54 the resident equation gives q=k-ls.
The row0 source growth at22 or54 is 1+aq+ms>0; at23 it is zero.
Consequently the60 loss D0=az-mu-1 is strictly positive, where
x2(60)=1+u, x3(60)=1+y, x4(60)=1+v, x5(60)=1+z.

The actual57 x0>0 supplies P+al-m>0. Its proof uses no physical41.
Since lu=k+z, one has D0=(al-m)u-P. If al-m<=0, physical u>-1
would imply D0<0. Thus al-m>0 and u>0. The identity
kD0=P(z-pu) gives Z=z-pu>0, and therefore z>0.
The resident equations dy=u+ez and gv=y+fu+nz then give y,v>0.
In both source branches lu=k+z and the corresponding source relation
give u>s. Hence z>pu>ps. The mean row1 now forces C*>0 because
its only nonzero rates are -C* at57 and R=1+bv+cz>0 at60.

The positive combination row5+k*row0 gives

    J*sigma<=Z*zeta, J=q+ps>0,

where sigma is the source mass (the sum of22/23 masses if both occur)
and zeta is the60 mass. The other rows give

    U*gamma<=E*epsilon,
    G*epsilon<=W*sigma,
    R*zeta<=C*gamma.

Here gamma,epsilon are the57,51 masses. All quantities just used as
positive divisors have already been proved strictly positive.

## The missing compensation identity

Define delta=F-g+g*v0-y. From the actual57 relation and terminal row4,

    i*delta=1+v-v0+o(1+u)+j(z+p).

This equation alone does not prove positivity, since v-v0 may be negative.
Keeping the terminal row3 equation gv=y+Fu+nZ gives instead

    (1+ig)*delta=(F+go)(1+u)+nZ+gj(z+p)>0.        (1)

Thus delta>0 and

    U*=dy+1+ep+d*delta>dy.                       (2)

This is the required compensation across the two physical resident
blocks; no virtual positive equilibrium or sign of L is assumed.
The population comparison inherited from the actual source equations is

    dy*J-Z*E=uq+zs+z(1+ep)+psdy+puE>0.           (3)

In particular U*J>ZE.

## The source comparison with its actual effective loss

We need C*, not C. From delta>0 we have F-g+g*v0>0. The terminal row3
identity yields

    g[v-(1-v0)u]=y+nZ+u(F-g+g*v0)>0.

If v0<=1, u>s gives v>(1-v0)s. If v0>=1 this follows directly
from v>0 and s>0. The equality v0=1 is included. Therefore

    R-C*s=1+s+b[v-(1-v0)s]+c(z-ps)>0.             (4)

Put GQ=QG and WQ=QW. Direct expansion gives

    R*GQ-C*WQ
      =Q[(1+F)R-(Fs-1)C*]
       +gi(R+C*)+g(ch+j)(pR+qC*)
       +go(R-C*s)+C*nJQ.                         (5)

The bracket equals F(R-C*s)+R+C*>0. Every other summand is
nonnegative, and all denominators are positive. Thus RG>C*W.
Multiplying this strict comparison by U*J>ZE contradicts the product
of the four actual mixture-row inequalities,

    J*U*R*G<=Z*E*C*W.

This proves all three stated families, including m=0,n=0,o=0 and
weak/equality cases elsewhere in the growth-sign data.

## Immediate incompatible families

Physical57 has L<0, so g4(41)=-L>0. The independent exact identity

    D*g4(45)=D(1+h)+ig(1+ep)+(jp+o)dg>0

holds for D=1+dF+ep>0. Every other member of
{22,23,41,45,51,54,57,60} has resident species4 and hence zero row4.
Therefore any selected subset of this set containing57 and at least
one of41/45 is excluded directly by mean row4. This is a separate
finite sign argument and does not invoke the four-row product.

## Verification scope

coupled57.py independently reconstructs the four actual57 resident
numerators and two growth numerators from the displayed matrix. It
checks18 new exact polynomial identities and replays86 dependency
identities from coupled_extension.py. Its strict gate binds literal
matrices in all8 zero/positive choices of m,n,o; accepts only the three
listed mapped families or the precisely specified incompatible subsets;
and requires every selected resident Cramer flag. No invasion sign is
silently added. These algebra and guard checks do not by themselves
certify fresh root exhaustion or the separate boundary-dynamical bridge.
