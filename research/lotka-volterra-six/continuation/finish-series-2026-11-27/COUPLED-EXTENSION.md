# Three optional inputs in the coupled-source theorem

This is a local analytic theorem. Whole-class root exhaustion is separate.
The twelve original coefficients a,b,c,d,e,f,g,h,i,j,k,l are positive;
the three new coefficients m,n,o are nonnegative, independently.
Normalize the full positive equilibrium to 1 and the diagonal to -1:

```
A=[-1,0,m,0,0,-a;
   0,-1,0,0,b,c;
   0,0,-1,d,0,-e;
   0,0,-f,-1,g,-n;
   0,-h,-o,-i,-1,-j;
   k,0,l,0,0,-1], r=-A1.
```

Use mandatory supports 41,51,60, optional 45, and either 22 (optional 23)
or 54, in these displayed coordinates. Every selected resident is positive.
Assume the actual missing-species rate g2(41)>0. There is no strictly
positive mixture on any of these six families with all mean rates <=0.

## Actual reductions and strict signs

Put P=1+ak, Q=1+bh, p=(l+km)/P, F=f+np. In particular p>0 and F>0.
Support 51 has x5=1-p, so p<1. Set

```
E=d-1-ep, D=1+dF+ep, U=D-dg,
C=b-1+cp, L=i(F-g)-1-h-jp-o,
A0=iF-jp-o, B0=1+h+ig,
G=1+F+g[i+p(ch+j)+o]/Q.
```

The nonresident rates of 41 in rows 1,2,4 are -C,U,-L.
Those of 51 in rows 2,3 are -E,G. The guard gives U>0, and G>0.
The mean row 2 forces E>0, hence d>1.
For 45 put X=U/D, H=-L+A0 X, C'=C-cpX. Its rates in rows 1,4
are -C',H. The exact formula

`DH=D(1+h)+ig(1+ep)+(jp+o)dg>0`

holds whether 45 is selected or not. Thus mean row 4 gives L>=0 and
H*delta<=L*gamma, where gamma>0 is the 41 weight and delta>=0 the 45 weight.

For 22/23 put q=1, s=e-d, sigma=mass22+mass23. For 54 put
q=1-x5(54), s=x2(54)-1=eq-d, sigma=mass54.
Since d>1 and x2(54)>0, the latter q is positive; x5(54)>0 gives q<1.
In either case the source row 3 is -W, with

`W=fs-nq-1-g[i+q(ch+j)-os]/Q`.

The positive 51 row 3 forces W>0. Rewriting this as
`W=(f+go/Q)s-1-nq-g[i+q(ch+j)]/Q` forces s>0.
For 22/23, row 5 is 1-k+ls at 22 and P(1+ps)>0 at 23.
Thus k>=1+ls. For 54 its resident row 5 gives q=k-ls.
The source row 0 is 1+aq+ms>0 at 22 or 54, and zero at 23.
Mean row 0 forces the 60 loss D0>0.

Write actual 60 populations as x2=1+u, x3=1+y, x5=1+z, x4=1+v.
Then

```
D0=az-mu-1, R=1+bv+cz,
lu=k+z, dy=u+ez, gv=y+fu+nz, h=v+ou+iy+jz.
```

Here one cannot deduce z>0 from D0>0 alone. The actual resident x0 at 41
is 1-m+ap=(P+al-m)/P>0. Thus al-m>-P. Substitution gives
`D0=(al-m)u-P`. If al-m<=0, the physical u>-1 implies
`(al-m)u < -(al-m) < P` when al-m<0, and the zero case is immediate.
This contradicts D0>0. Therefore al-m>0 and u>0.
The identity kD0=P(z-pu) now gives Z=z-pu>0, so z>0, y>0, and v>0.

Using h's resident equation and L>=0 yields

`i(F-g-y)=1+v+o(1+u)+j(z+p)+L>0`.

Hence F>g+y. Also `gv=y+Fu+nZ`, so v>u. In the 22/23 branch
lu=k+z>=1+ls+z gives u>s. In the 54 branch l(u-s)=z+q>0 gives u>s.
We have proved q,s,u,y,z,v,Z>0, v>u>s, and z>pu>ps.

The positive growth-row combination row5+k*row0 is P*J at either source,
where J=q+ps>0, and -kD0=-PZ at 60. It is zero at 41,45,51.
Consequently J*sigma<=Z*zeta for the positive 60 weight zeta.
Now R>0. Mean row 1, R*zeta<=C*gamma+C'*delta, forces C>0 because C'<C.

## Two strict comparisons

The exact source/terminal identity, with GQ=QG and WQ=QW, is

```
R*GQ-C*WQ
 =Q[(1+F)R-(Fs-1)C]
  +gi(R+C)+g(ch+j)(pR+qC)
  +go(R-Cs)+Cn(q+ps)Q.
```

Every displayed summand is nonnegative, and the first three are strictly
positive, because

```
(1+F)R-(Fs-1)C
 =F(1+s)+b[F(v-s)+v+1]+c[F(z-ps)+z+p]>0,
R+C=b(1+v)+c(z+p)>0,
R-Cs=1+s+b(v-s)+c(z-ps)>0.
```

Thus RG>CW. The unchanged population comparison is

`dy*J-Z*E=uq+zs+z(1+ep)+psdy+puE>0`,

using dy=u+ez and s=eq-d.

## Nested block and contradiction

Since L=A0-B0>=0, A0>0. Also U=1+d(F-g)+ep>dy. The exact identity

```
DH-A0dy
 =D(1+v)+i(1+ep)(y+g)+j[Dz+dp(g+y)]
  +o[Du+d(g+y)]>0
```

gives the necessary strict nested compensation. Put I=CA0-cpL.
Then CH+C'L=XI and

`(C+C'L/H)/U=I/(DH)<C/(dy)`.

This uses I<=CA0 and DH>A0dy, and does not require I or C' positive.
The other endpoint is C/U<C/(dy). Affinity on 0<=delta/gamma<=L/H
therefore gives `Cgamma+C'delta < CUgamma/(dy)`.
If L=0 the first endpoint suffices; no division by L is used.

The remaining mean rows give Ugamma<=Eepsilon and Gepsilon<=Wsigma.
Together with J*sigma<=Z*zeta and the last strict nested inequality,
they imply `dy*J*R*G<C*E*W*Z`. But RG>CW and dyJ>ZE give the reverse
strict inequality. This contradiction proves the local theorem, including
all zero choices of m,n,o and weak L=0.

## Verification boundary

`coupled_extension.py` reconstructs seven actual face determinants and
resident equations and checks 86 polynomial identities using an integer
polynomial implementation. It binds all eight optional-input sign patterns
by literal permutations, and accepts only the six mapped families, every
selected resident Cramer flag, and the mapped high(2,41) guard.
The coefficient relation l=Pp-km is used only for exact algebra; the sign
proof retains the original l>0. Formal scalar implications, independent
identity review, and complete scanner/dual-solver replay are separate.
