Independent mathematical review of the H50 coefficient argument, 2026-11-29. Result: PASS for the local scalar argument described below. Whole-class coverage and the application gate require their own replay and review.

The actual-matrix/source audit in `source-identities.json` independently verifies five positive determinants, thirty full growth equations, and twelve additional identities. `SOURCE-REDUCTION.md` explains why a hypothetical positive saturated mixture on faces 26,28,37,44,50 forces the strict losses A2,F3,C4,B5,D0 and c>1, and why H50>0 contradicts it. That reduction does not require any sign hypothesis on F0, including at F0=0.

For the scalar proof set a0=a+n+t, d0=d+m, K=k+p, P=1+bk, V_D=1+ell(ef+g), T=a0*k+ell+p and S0=d0*P+e*T. All displayed C and D quantities in this paragraph are their positive-denominator-cleared numerators. Replace actual D0 by the larger formal value D0old=D0+t*x3_n(D)>0. Then

    Hformal = (e+b)C3 D4-g(e-1)C4 D0old
            = U(1+h)+Vq+Rj,

where U and V are strictly positive and R=V+W is exactly the expression reconstructed by `coefficient_certificates.py`. The actual H50 numerator exceeds Hformal by `g(e-1)C4*t*x3_n(D)>=0`. This is a coefficient comparison, not a claim that an unselected equilibrium is physical.

Actual D2 physicality gives

    e[1-K+ell(f+g)]
      = x2_n(D)+(e-1+d0)(1+ell*g)>0.

Thus v0=1-K+ell(g+ef)>0. Actual B5 has the cone identity

    R_B B5=-v0+d[zeta*q+omega*j+ell*f*h]-ell*f*m,
    zeta=K-1-ell*g,
    omega=(1+f)(K-1)-ell*g.

When omega<0, `(1+f)zeta=omega-ell*g*f<0`. Since q>0 and B5>0, the cone identity forces h>tau*j with tau=-omega/(ell*f)>0. Meanwhile C4>0 and i=j+q>j imply

    h < j-1-i*S0/P < j(1-S0/P).

Consequently `d0+tau+e*T/P<1`. This stronger budget is essential: it justifies the new low-region b substitution and is proved from the actual selected faces.

The three parameterizations cover the entire domain. In each one E=e-1>0, a=a0>0, and s=p/k>=0.

* If omega>=0, put u=(1-d0)/d0>0, z=(1-d0)P-eT>0 and w=K-1-ell*g/(1+f)>=0. Then d0=1/(1+u), `b=[(1+u)(eT+z)-u]/(uk)`, k=K/(1+s), p=Ks/(1+s), and K=1+ell*g/(1+f)+w. The high-region polynomial certifies R>0.
* If omega<0 and K>=1, set D=1/(1-d0-tau), x=d0*D>0, y=tau*D>0, z=(1-d0-tau)P-eT>0, and v=g-f*tau=(1+f)(K-1)/ell>=0. Then D=1+x+y, d0=x/D, tau=y/D, `b=[D(eT+z)-1]/k`, g=f*tau+v and K=1+ell*v/(1+f). The polynomial certifies R+U*tau>0, including K=1.
* If omega<0 and K<1, retain D,x,y,z,s, and set w=1/K-1>0 and v=f*tau/g-1>0. Then `g=fy/[D(1+v)]`, `k=1/[(1+w)(1+s)]`, `p=s/[(1+w)(1+s)]`, and `ell=(1+f)w(1+v)D/[fyv(1+w)]`. The third polynomial certifies R+U*tau>0.

Every denominator is strictly positive. The substitutions are invertible for the actual domain; parameter combinations outside that domain need not reconstruct positive b and do not affect the proof. The low-region budget cannot be replaced by merely d0+tau<1 when deriving b.

`review_h50_coefficients.py` independently rebuilds all three polynomials using generic rational-factor substitution and denominator clearing, without importing the primary substitution helpers. It checks exact equality of the complete coefficient dictionaries to the primary recipes. There are 52,610, 86,127 and 116,840 strictly positive coefficients, respectively, totaling 255,577. It also checks strict positivity after simultaneously setting every weak parameter to zero: (s,w) in the high region, (s,v) in low K>=1, and s in low K<1. This covers p=0, omega=0 and K=1 where applicable. Receipt: `h50-coefficients-independent.json`.

In the high region Hformal>0 follows from U,V,R>0. In either low region, h>tau*j yields

    Hformal > U+Vq+(R+U*tau)j >0.

Positive denominators then give the actual-rate H50>0. Together with the compensated-source inequality, this proves the seven-gain five-face exclusion with no F0 sign guard. It remains distinct from complete scanner-root coverage, any six-face extension gate, and end-to-end ODE formalization.
