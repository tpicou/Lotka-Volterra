# Literal four-face endpoint reduction for 4e4509620:440500400

This is a local theorem for the selected physical faces 37, 43, 58, 60.
It is not yet full-class coverage. All twelve coefficients are strictly
positive. Normalize the full equilibrium to one and take r=-B1, with

```
B=[-1,0,a,0,0,-b;
    0,-1,0,0,0,c;
    0,0,-1,-d,e,0;
    0,f,g,-1,0,0;
    0,-h,0,-i,-1,-j;
    k,0,0,0,l,-1].
```

Put D=1+bk, q=ka/D, p=l/D, s=d-e, A=qs-p, R=q+p.
At 37, x2=1+s and x5=1+A. Its relevant rates are
G=1+cA, -U=1+h+i-jA, and g3=1-f+gs.
At 43, x1=1-cR, x3=1-g-cfR, and its two nonresident
rates are -E=1+d(g+cfR)-e and B0=1+ig+(ch+icf+j)R.
At 60 write x2=1+X, x3=1+u, x4=1+v, x5=1-w.
Actual resident rows imply

```
u=gX-f, X=-du+ev, v=h-iu+jw, k=lv+w.
```

At 58 put x5=1+t and x4=1+V. Then
J=ch+icf+j, t=(lig-k)/(1+lJ), V=(ig+Jk)/(1+lJ).
The relevant rates, after multiplying row 0 by k/D>0, are

```
37: (row1,row4)=(G,-U),
43: (row2,row4)=(-E,B0),
58: (row2,row0)=(K,-I),
60: (row0,row1)=(L,-M),
K=1+dg-dcft+eV, I=q+t-pV,
L=qX+pv+w, M=cw-1.
```

Assume the guarded rates G,B0,K,L are positive and g3(37)<=0.
A positive saturated mixture would force U,E,I,M>0 and
G B0 K L <= U E I M.

## Signs from actual populations and rows

U>0 implies A>0, hence s>0. Thus f>=1+gs>1.
Physical 43 gives cR<1 and g+cfR<1. M>0 and physical 60
give 1/c<w<1. Therefore q<R<1/c<w.
The terminal equations give

```
(1+dg+eig)v=(1+dg)(h+jw)+if>0,
(1+dg)X=df+ev>0.
```

In particular v,X>0. Also 0<p<l because D>1.
These are literal population deductions, not assumed signs of a virtual face.

## The affine endpoint

Use normalized r=cq, z=cp, alpha=j/c, N=h+if+alpha, x=1+X.
Then J=cN and

```
G=1+rs-z, U=alpha(rs-z)-1-h-i,
B0=1+ig+N(r+z), E=e-1-d[g+f(r+z)],
cL=Lhat=rX+zv+1+M.
```

On multiplying K and I by 1+lJ, their numerators are affine in l:

```
(1+lJ)K=Kconst+l*c*Khat,
Kconst=1+dg+dcfw+eig+eJw>0,
Khat=Nx+d[(h+alpha)gx+alpha f M],
(1+lJ)I=Iconst+l*Ihat,
Iconst=q-w-pig-pJw<0,
Ihat=N(r-zv)+ig-v.
```

The Khat simplification uses u=gX-f and v=h-iu+jw exactly.
Since I>0, necessarily Ihat>0. Now

```
B0-Ihat=(1+v)(1+Nz)>0,
alpha*G-U=alpha+1+h+i>0,
Khat>d*alpha*f*M, Lhat>1, E<e<d, f>1.
```

It follows that Khat*Lhat>alpha*E*M and hence
G B0 Khat Lhat > U E Ihat M. The constant coefficient in
the full difference G B0 K L-U E I M is strictly positive too,
because Kconst,L,G,B0>0 and Iconst<0. Thus the difference is
positive for every l>0, contradicting saturation. No actual infinite
parameter choice is asserted: the displayed affine coefficients are
strictly positive on the physical finite parameter domain.

## Extensions being checked separately

The same endpoint estimate appears to accommodate 37 with optional 39
and terminal 28 with optional 29, by retaining their row3 and row5
inequalities. Source53 and source45 are still under investigation.
No unproved extension is part of this local theorem.
