# A persistent four-community core in 1c9528c10:180408010

This is a guarded core exclusion, not yet a complete class verdict. The earlier common-resident rectangle is already excluded by existing finite rules. This lemma concerns the actual surviving selector.

Normalize the positive full equilibrium to 1 and the diagonal entries to −1. In the following coordinates all twelve letters are strictly positive:

```
B = [-1, 0, a, 0, b, 0;
      0,-1, 0, c,-d, 0;
     -e, 0,-1, 0, 0, 0;
      0,-f, g,-1, 0,-h;
     -i, j, 0, 0,-1, 0;
      k, 0, 0, l, 0,-1],       r=-B*1.
```

All species indices and support masks here are zero based. Let Aface=7, Bface=27, Cface=45, Dface=57. Require positive resident equilibria at all four supports, and

```
g4(Aface)>0, g5(Bface)>0, g1(Cface)>0, g2(Dface)>0,
g3(Aface)<=0.
```

The conclusion is that no strictly positive mixture of these four growth vectors is nonpositive in every row. The coordinate map from the canonical published class to these coordinates is (5,2,4,1,3,0); the exact canonical selector is (42,51,53,60). Thus the strict guards in original coordinates are (2,42),(0,60),(3,51),(1,53), and the weak guard is (4,42).

## Actual face equations and necessary positive parameters

Use the abbreviations

```
A=1+ae, L=1+bi, M=1+ae+bi, B0=be, K=ai, Q=bk,
H=1+hl, DB=L(1+cf)+dj.
```

They satisfy AL−B0K=M>0. The principal determinants of the four faces are A, DB, AH, LH. Let x1(Bface)=1+t and x3(Bface)=z. The exact face equations give the following gains and losses, with no changes of mixture weights:

```
GA = g4(Aface) = M/A+j(d−c),
UA = −g5(Aface) = l+Q/A−1,
EB = −g2(Bface) = (B0*j*t−M)/L,
GB = g5(Bface) = 1+l(z−1)+Q(jt−a/b)/L,
GC = H*g1(Cface) = H(1+d)+c(f+g*B0/A)+chQ/A,
VC = −g4(Cface) = j−M/A,
GD = g2(Dface) = (M+B0*j)/L,
ID = −H*g1(Dface) = (d(K−j)/L−1)H−c(f−g)−chQ(a/b+j)/L.
```

The extra weak guard is

```
g3(Aface) = 1+h−f(d−c)+g*B0/A <=0.
```

Suppose a positive saturated mixture existed. The four strict gains and their four growth-row inequalities force UA, EB, VC, ID all strictly positive. Multiplying those inequalities and cancelling positive masses and H gives

```
GA*GD*GB*GC <= UA*EB*VC*ID.                         (1)
```

Since EB>0, t>M/(B0*j)>0 and jt>a/b. Also VC>0 gives j>M/A. At Bface, the resident row3 equation says h=z−1+g+ft. Consequently the weak guard becomes

```
z+g(1+B0/A)−f(d−c−t)<=0.
```

As z>0, this implies delta=d−c−t>0. The resident rows1 and4 at Bface give

```
z−1=t/c+d(K+jt)/(Lc)>0.                           (2)
```

Finally,

```
GA*GD/(EB*VC) > (d−c)/t = (t+delta)/t.            (3)
```

Indeed GA>j(d−c), GD>B0*j/L, EB<B0*j*t/L, and VC<j. All quantities in these comparisons are strictly positive.

## Universal positive gap

Put u=a/b>0, q=bi>0, v=jt−u>0. Then A=1+B0*u, L=1+q, K=uq, j=(u+v)/t, and d=c+t+delta. Equation (2) and the resident row3 equation become

```
Z=z−1=t/c+du/c+dv/(Lc)>0,    h=Z+g+ft.
```

Consider arbitrary positive c,t,delta,g,f,B0,u,q,v,Q,l with these definitions and UA=l+Q/A−1>0. The exact polynomial certificate proves

```
T=(t+delta)*GB*GC−t*UA*ID >0.                     (4)
```

It does not require ID>0, any additional virtual face feasibility, or the full quantitative weak-guard inequality; only the already deduced delta>0 is used.

Here is a complete reviewable construction of the two positive numerators. It avoids any numerical polynomial fitting. Set

```
D=cL, Znum=Lt+duL+dv, hnum=Znum+(g+ft)D,
I0=d(uqt−u−v)−Lt, W=u(t+1)+v.
```

For Q<A use kappa=Q/(A−Q)>0, l0=UA>0, and

```
E=1+kappa, ln=E*l0+1, Qn=A*kappa.
```

Then l=ln/E and Q=Qn/E. For Q>=A use kappa=Q/A−1>=0, l0=l>0, and

```
E=1, ln=l0, Qn=A(1+kappa).
```

In either branch define

```
HH=D*E+hnum*ln,
GBn=D*E+ln*Znum+c*Qn*v,
GCn=A*HH*(1+d)+c*A*f*D*E+c*g*B0*D*E+c*hnum*Qn,
IDn=I0*HH−c(f−g)*D*L*t*E−c*hnum*Qn*W,
UAn=A(ln−E)+Qn.
```

Direct clearing of positive denominators gives

```
D^2*A*E^2*T = (t+delta)*GBn*GCn − c*UAn*IDn.      (5)
```

Expanded in the ordered variables (c,t,delta,g,f,B0,u,q,v,kappa,l0), the right side has 7640 strictly positive integer coefficients in the first branch and 2916 in the second. There are no negative coefficients and no omitted remainder. The second branch has 1853 positive monomials independent of kappa, so Q=A is strictly covered. All other variables are strictly positive. Thus (4) holds throughout the complete parameter domain.

Combining (3) and (4), using GB,GC>0, contradicts (1). This proves the guarded core exclusion, including g3(Aface)=0. No continuity argument is used for a strict equality boundary.

## Verification boundary

`current_four_certificate.py` derives four principal determinants, resident equations, used face growth formulas and auxiliary identities from the actual matrix by integer Cramer arithmetic: 37 exact identities. It independently expands the two numerators using the small standard-library integer polynomial ring and matches all 10556 coefficients term-for-term to the independent SymPy construction in `positive_current.py`. Both coefficient dictionaries have pinned SHA-256 hashes. The ecological reduction and complete root/selector coverage are separate obligations; this note makes no complete class claim.
