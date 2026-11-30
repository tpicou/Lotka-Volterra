# A coupled-source proof for 5ca528420:540408400

Complete local argument; complete class coverage and independent replay are separate. All parameters a,b,c,d,e,f,g,h,i,j,k,l are positive. Normalize the full positive equilibrium to1 and all diagonal coefficients to-1. In canonical coordinates use

    A=[-1,0,0,0,0,-a;
       0,-1,0,0,b,c;
       0,0,-1,d,0,-e;
       0,0,-f,-1,g,0;
       0,-h,0,-i,-1,-j;
       k,0,l,0,0,-1], r=-A1.

The selected supports are mandatory41,51,60; optionally45; and either22 with optional23, or54. These are exactly six support families. All selected resident coordinates are strictly positive. The only additional strict growth guard needed is g2(41)>0. The conclusion is that no strictly positive mixture on any such family has all six mean growth rates nonpositive. All indices are zero based.

## 1. Actual face formulas and forced signs

Let P=1+ak,Q=1+bh,p=l/P. Face51 has x5=1-p, so0<p<1. Write

    E=d-1-ep, U=1+d(f-g)+ep, D=1+df+ep,
    C=b-1+cp, L=i(f-g)-1-h-jp,
    G=1+f+g[i+p(ch+j)]/Q.

At41, x3=1+f-g,x5=1-p, and the nonresident growths are (-C,U,-L) in rows1,2,4. At51 they are -E,G in rows2,3. The guard says U>0; G>0 follows from positive coefficients. Row2 of a saturated mixture therefore forces E>0, hence d>1.

If45 is present, put

    X=U/D=x2(45), A0=if-jp, B0=1+h+ig,
    H=-L+A0 X, C'=C-cpX.

The nonresident growths at45 are -C' in row1 and H in row4. Its actual determinant is PD. Direct expansion gives

    D H=D(1+h)+i g(1+ep)+j p d g>0.

This formula also defines a positive algebraic H when45 is absent; no virtual face is assumed physical. Thus row4 gives L>=0 and H*delta<=L*gamma, where gamma>0 is the41 mass and delta>=0 is the45 mass (zero if absent).

Use actual60 populations

    u=x2(60)-1, y=x3(60)-1, z=x5(60)-1, v=x4(60)-1.

Its two nonresident rates are -D0=1-az and R=1+bv+cz. We next prove D0>0 from the source, before using any signs of u,y,z,v.

For source22/23 set q=1,s=e-d and sigma=mass22+mass23. Both have x2=1+s and x4-1=(i+ch+j)/Q. Their row3 growth is -W, where

    W=f s-1-g[i+q(ch+j)]/Q.

Row3 forces W>0 because G>0 and the51 mass is positive. Hence s>0. Their row5 rates are -V=1-k+ls and T=P+ls>0, respectively. Row5 implies V>=0 (strict if23 is present). Therefore k>=1+ls. Source22 has strictly positive mass and row0 growth1+a; all other row0 growths vanish except that of60, so D0>0.

For source54 set q=1-x5(54), s=x2(54)-1=e q-d, sigma=mass54. Since d>1 and x2(54)=1-d+eq>0, q>0; its positive resident x5 implies q<1. Its x4-1=[i+q(ch+j)]/Q>0. Row3 again forces W>0, hence s>0. Its row0 rate is1+aq>0, so D0>0. Its resident row5 equation is q=k-ls.

In either source branch D0>0 gives z>1/a>0. The actual resident equations at60 give

    l u=k+z, d y=u+ez, g v=y+fu,
    h=v+i y+j z.

Consequently u,y,v>0. Since L>=0,

    i(f-g-y)=1+v+j(z+p)+L>0,

so f>g+y>g and v>u. In the22/23 branch k>=1+ls implies u>s. In the54 branch l(u-s)=z+q>0 implies u>s. Thus, in both branches,

    q>0, s>0, u>s, v>u, z>0.

Define Z=z-pu and J=q+ps. The identity kD0=PZ gives Z>0, and therefore z>pu>ps. The positive row combination growth5+k*growth0 is P J at every source and -kD0 at60; it vanishes at41,45,51. It follows that

    J*sigma<=Z*zeta,                              (1)

where zeta>0 is the60 mass. This combines the source pair without dropping either actual growth row.

## 2. A strict source/terminal comparison

At this point R=1+bv+cz>0. Row1 requires R*zeta<=C*gamma+C'*delta. Since X>0 and C'<C, this forces C>0.

Put GQ=QG and WQ=QW. The exact identity is

    Q(RG-CW)
      =Q[(1+f)R-(fs-1)C]
       +g i(R+C)+g(ch+j)(pR+qC).

Here R+C=b(1+v)+c(z+p)>0 and pR+qC>0. The remaining bracket is

    (1+f)R-(fs-1)C
      =f(1+s)+b[f(v-s)+v+1]+c[f(z-ps)+z+p]>0.

Every strict sign follows from the previous section. Hence

    R G>C W.                                     (2)

There is also a strict population comparison:

    d y J-Z E
      =u q+z s+z(1+ep)+p s d y+p u E>0.           (3)

This follows from dy=u+ez, s=eq-d, E=d-1-ep. In particular no assumption that a source loss is bounded independently of the other growth rows is used.

## 3. The nested41/45 block

Since L=A0-B0>=0 and B0>0, A0>0. Also f-g>y gives U>dy. The exact compensated identity is

    D H-A0 d y
      =D(1+v)+i(1+ep)(y+g)
        +j[D z+d p(g+y)]>0.                       (4)

It uses h=v+iy+jz. Define I=C A0-cpL. The row4 endpoint satisfies

    C H+C'L=X I,
    (C+C'L/H)/U=I/(D H)<C/(dy),                  (5)

because I<=C A0 and DH>A0dy>0. The other endpoint is C/U<C/(dy). As the expression (C+C't)/U is affine in t, both endpoint bounds imply, for0<=delta/gamma<=L/H,

    C*gamma+C'*delta < C U*gamma/(dy).            (6)

If L=0, row4 forces delta=0 and the first endpoint alone applies. The sign of C' is unrestricted. The argument does not divide by L or assume a nonzero invasion rate at41.

## 4. Weighted-row contradiction

The remaining row inequalities are

    U*gamma<=E*epsilon,
    G*epsilon<=W*sigma,
    R*zeta<=C*gamma+C'*delta.

Together with(1) and(6), these imply

    d y J R G < C E W Z.

But(2) and(3), with all factors positive, give

    d y J R G > E Z C W.

Contradiction. This covers all six families, including the weak L=0 boundary, either sign of C', and absent nested faces23 or45. The54 source has been proved from its own physical coordinates, not obtained by assuming a virtual full equilibrium is positive.

## Verification boundary

`coupled_sources.py` reconstructs all seven actual face determinants, resident equations and growth formulas from the labelled matrix; verifies the exact comparison identities; and dispatches only the exact key, six exact sorted support tuples, every selected resident Cramer flag, and high(2,41). Its cached verify() runs before an eligible returnTrue. The code checks algebra; the sign deductions above are the written proof. Complete root exhaustion, independent dual-solver arithmetic replay, independent formula reconstruction, and any generic Lean scalar lemma are distinct verification layers.
