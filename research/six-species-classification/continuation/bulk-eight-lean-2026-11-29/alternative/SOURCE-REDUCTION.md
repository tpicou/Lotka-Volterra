Independent source reduction for face 50, 2026-11-29. This is a local mathematical reduction; it does not certify any class or change the census. The separate H50 coefficient certificate remains the essential final inequality.

Use the frozen four-input literal matrix and actual physical faces A=26, B=28, C=37, D=44, F=50. Assume the six shared strict gains A0,A5,B0,B1,C3,D4 and F2>0. No sign assumption on F0 is needed. Let positive weights be alpha,beta,gamma,delta,phi, and suppose all six mean-growth rows are nonpositive.

Rows 2,3,4,5 force A2,F3,C4,B5>0; row 1 forces c>1. The exact actual formulas give e>1, q=i-j>0, and

    g F2-e F3 = g+g(d+cm)q/Q+e(1+f)>e,
    A2<e-1,
    (f+g)F2>A2.

Write S=i+j(f+g), Q=1+ch and H=e(ac+n)+b(d+cm). The compensated-source identity, in actual rates, is

    e(A0 F2+A2 F0)
      = (e+b)(F2+A2) + H(F2 S+A2 q)/Q
        + e t((f+g)F2-A2).

Every remainder on the right is nonnegative and the H term is strictly positive. Therefore

    A0 F2+A2 F0 > (e+b)F2/e > (e+b)F3/g > 0.

This handles all optional-zero cases and includes t>0 without dropping its contribution.

Rows 2 and 5 give alpha>=F2 phi/A2 and beta>=A5 alpha/B5. Substituting these lower bounds into row 0 yields

    D0 delta >= phi[(A0 F2+A2 F0)/A2
                         + B0 A5 F2/(B5 A2)] > 0.

Consequently D0>0 regardless of the sign of F0. Rows 3 and 4 then give gamma<=F3 phi/C3 and delta<=C4 F3 phi/(D4 C3). Combining these upper bounds with row 0 forces

    G50 = C3 D4[B5(A0 F2+A2 F0)+B0 A5 F2]
            - A2 F3 C4 D0 B5 <= 0.

The coefficient inequality

    H50 = (e+b)C3 D4-g(e-1)C4 D0 > 0

contradicts this. Indeed the source bound makes the first summand of G50 strictly larger than `(e+b)F3 C3 D4 B5/g`, while A2<e-1 makes its subtracted term smaller than `(e-1)F3 C4 D0 B5`; all factors used here are strictly positive. The remaining B0 A5 F2 term is positive. Thus H50 proves the five-face exclusion without an F0 guard.

For a selected six-face set also containing E=51, physicality of E forces F0=P*x0(E)>0 by the exact insertion identity, where P=1+bk. Accordingly the frozen positive-insertion proof can apply without demanding a separately stored F0-high bit, provided the new application gate explicitly requires physicality of both F and E and all its other hypotheses. This observation alone is not a whole-class coverage argument.

An independent row-1 elimination gives the additional necessary inequality

    G1 = F2 C3 D4 B1 A5
           - A2 F3(c-1)B5(D4+C4) <= 0.

Two useful supporting identities are `g A5-F3=(1+f+g)(1+g ell)+gpc(1+f+g)j/Q>0` and `B5=-A5prime+ell f*x2(B)`, where actual D2 physicality gives A5prime=1-(k+p)+ell(f+g)>0. These may support a smaller certificate later; no universal positivity proof of G1 is claimed here.

The numerical files are diagnostic only. A run minimizing the affine H50 expression over (i,j,h), while retaining all actual resident, strict-gain and forced-loss constraints and F0<=0, examined 20,000 base-parameter draws and found 891 feasible points. None violated H50, G50 or G1; the smallest normalized H50 value was about 0.853. All sampled growth formulas were checked against the literal matrix. These samples do not replace the exact coefficient proof.
