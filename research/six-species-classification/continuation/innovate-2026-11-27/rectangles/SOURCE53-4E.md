# The remaining physical source53 branch

Use the matrix, terminal blocks, and fixed faces43/58 of EXTENDED-4E.md.
This note permits any nonempty source subset of {37,39,53} containing53.
Together with that note, the source choices are exactly the nonempty
subsets of {37,39,45} or {37,39,53}, giving11 source choices and77 local
families after the7 terminal choices. Source45 and53 are not mixed.

Keep D=1+bk, q=ka/D, p=l/D, r=cq, z=cp, alpha=j/c and J=c(h+if+alpha).
For the original source37 quantities put

```
s=d-e, A=qs-p, Ahat=cA=rs-z,
G=1+Ahat, U=alpha*Ahat-1-h-i,
F=f-1-gs, P0=1+gs, Hsrc=re+z, Dsrc=1+alpha*Hsrc.
```

At source53, its population beta53=x4(53) satisfies
beta53=-U/Dsrc>0. Its row4 rate is zero and its row1 rate is
G53=G+Hsrc*beta53, which is strictly positive by the actual Cramer
numerator (all coefficients are positive). At39, row1 is zero and
its row4 loss is

```
V39=(alpha+h)*Ahat-1-i.
```

Since U<0, source37 has positive row4 growth. Thus row4 saturation,
which must offset the positive growth at43, forces39 to be selected
and V39>0. Consequently Ahat>0 and s>0. Source39's row3 rate is
1+f*Ahat+gs>0. The averaged source row3 is nonpositive, so some
source has negative row3; the following actual average identity
therefore also implies F>0 and f>1.

Let gamma=x1(A)>=0 and beta=x4(A)>=0 be actual source averages.
Since every source has x3=0 and residents0,2,5,

```
GA=g1(A)=G+Hsrc*beta-gamma,
UA=-g4(A)=U+h*gamma+Dsrc*beta>0,
g3(A)=-F+f*gamma+ge*beta<=0,
0<=beta<=beta53.
```

In particular GA>0: each source row1 rate is nonnegative, and the
selected physical53 has strictly positive rate. Thus all of the terminal
and sign deductions of EXTENDED-4E.md go through before the source-ratio
bound: M>0, X,v>0, Delta>=0, L0>0, I>=0 with in fact I>0,
I0>0, K0>0, E>0, and Ihat>0. We also have df>e because s>0 and f>1.
The only remaining step is alpha*GA>UA.

## A necessary endpoint bound on f

Write T=h+alpha, N=T+if and Q=1+dg+eig. The actual terminal equations
give

```
v=vbar+alpha*(1+dg)*M/Q,
vbar=(N+dg*T)/Q,
ubar=(eg*T-f)/Q,
vbar=T-i*ubar.
```

These barred quantities are algebraic expressions, not asserted to be
physical equilibria. Since M>0, v>vbar. Also

```
Ihat=Nr+ig-(1+Nz)v>0,
Ibar=Nr+ig-(1+Nz)vbar>Ihat>0.
```

Physical43 gives r<1 and fr+g<1. If ubar<=-1, then vbar>=T+i and

```
Ibar<=Nr+ig-vbar
     <=-(1-r)T+i(fr+g-1)<0,
```

a contradiction. In the first inequality vbar>=T+i>0 is being used;
its positivity is also evident from its displayed numerator. Thus
ubar>-1. Expanding Q(1+ubar)>0 yields the strict bound

```
F=f-1-gs<eg(1+i+T).                  (1)
```

## Compensating the source mixture

The mean row3 bound gives gamma<=(F-ge*beta)/f. Hence

```
alpha*GA-UA
 =alpha+1+h+i-(alpha+h)*gamma-beta
 >= C0+C1*beta,
C0=1+i+T*P0/f>0, C1=T*ge/f-1.
```

If C1>=0 this is strictly positive. If C1<0, use beta<=beta53.
The exact endpoint identity is

```
f*Dsrc*(C0+C1*beta53)
 =alpha*f*[r*(d+ei)+zi]
  +alpha*T*[re+z*(1+dg)]
  +alpha*P0-h*F+T*ge*(1+i+h).
```

By (1), the final two potentially competing terms satisfy

```
-h*F+T*ge*(1+i+h)
 >ge*[T*(1+i+h)-h*(1+i+T)]
 =alpha*ge*(1+i)>0.
```

All remaining terms are positive. Therefore alpha*GA>UA in both
branches, including C1=0. The strictly positive affine endpoint
comparison in EXTENDED-4E.md now excludes the actual mixture exactly
as before. No individual source row3 sign was substituted for its mean.

## Verification scope

This adds the physical source53 sector to the local theorem. Source53
without39 is directly excluded by row4, as above. The exact identity
checker separately binds the literal53 formulas and every endpoint
identity. This is not by itself a class verdict: every fresh scanner
root and every selector still requires a complete certified replay.
