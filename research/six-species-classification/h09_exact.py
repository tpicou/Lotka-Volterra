"""Check the H09 w>0 population identities in an integer polynomial ring."""

from functools import lru_cache
from exact_polynomials import Ring


def verify():
    ring = Ring((*"abcdefghijlmnpw", "R", "T"))
    a, b, c, d, e, f, g, h, i, j, l, m, n, p, w, R, T = map(ring.variable, ring.names)
    P, D0, K = 1+b*e, 1+b*e+a*c*e, 1+i*l
    v, dp = n+f*l, d+p*l
    H = c*v+dp
    matrix = [[-1,-a,-b,0,0,0], [0,-1,c,d,0,p], [e,0,-1,n,w,f],
              [0,-g,0,-1,h,-i], [j,-m,0,0,-1,0], [0,0,0,l,0,-1]]
    mat = [[-ring(value) for value in row] for row in matrix]
    rate = [sum(row, ring(0)) for row in mat]
    labels = set()

    def equal(label, left, right):
        if label in labels or (left-right).terms:
            raise ValueError(label)
        labels.add(label)

    def positive(label, polynomial):
        # A surviving positive term even with all optional coefficients zero.
        optional = [ring.names.index(name) for name in ("m", "n", "p", "w")]
        terms = polynomial.terms
        if (any(value <= 0 for value in terms.values()) or
                not any(all(exponents[col] == 0 for col in optional) for exponents in terms)):
            raise ValueError(label)
        labels.add(label)

    # The last virtual column is r. A Cramer column replacement is independent
    # of the bordering formula used to interpret the gate's high sign bit.
    @lru_cache(None)
    def determinant(rows, cols):
        if not rows:
            return ring(1)
        row = rows[0]
        return sum(((-1)**idx * (rate[row] if col == 6 else mat[row][col])
                    * determinant(rows[1:], cols[:idx]+cols[idx+1:])
                    for idx, col in enumerate(cols)), ring(0))

    @lru_cache(None)
    def face(mask):
        live = tuple(idx for idx in range(6) if mask >> idx & 1)
        den = determinant(live, live)
        x = [ring(0) for _ in range(6)]
        for col, idx in enumerate(live):
            x[idx] = determinant(live, live[:col]+(6,)+live[col+1:])
        growth = [value*den-sum((term*pop for term, pop in zip(row, x)), ring(0))
                  for value, row in zip(rate, mat)]
        return den, x, growth

    faces = (7,15,23,27,44,45,46,57,60)
    for mask in faces:
        den, x, growth = face(mask)
        positive(f"determinant {mask}", den)
        for idx in range(6):
            if mask >> idx & 1:
                equal(f"resident {mask}/{idx}", growth[idx], ring(0))
                _, _, deleted_growth = face(mask ^ (1 << idx))
                equal(f"bordered resident {mask}/{idx}", x[idx], deleted_growth[idx])

    denB, B, growthB = face(27)
    denD, D, growthD = face(57)
    Y, z = B[3]-denB, D[3]-denD
    EB, GD = -growthB[2], growthD[2]
    positive("Y", Y)
    positive("z", z)
    positive("GD-ae", GD-a*e*denD)
    equal("GB", growthB[5], denB+l*Y)
    equal("ID", -growthD[1], (c-1)*denD-dp*z)
    equal("physical 27 row1", B[1], (1-c-p)*denB+d*Y)
    equal("physical 27 loss", EB, (f-1)*denB-e*(B[0]-denB)-n*Y-w*(B[4]-denB))
    for mask in (7,15,23):
        denA, A, growthA = face(mask)
        t, r = denA-A[3], denA-A[1]
        u = B[1]*denA-A[1]*denB
        delta = B[3]*denA-A[3]*denB
        equal(f"source rate5 {mask}", -growthA[5], l*t-denA)
        equal(f"source deficit {mask}", D0*r, (d*P+c*n)*t+(c*f+P*p)*denA+c*w*(denA-A[4]))
        equal(f"source row3 {mask}", h*(denA-A[4])-g*r, i*denA+t-growthA[3])
        equal(f"source loss {mask}", EB*denA, e*a*u-P*A[2]*denB-n*delta+w*(A[4]*denB-B[4]*denA))
        equal(f"source compensation {mask}",
              (a*e*h*growthA[4]+(a*e+w*(a*j+m))*growthA[3])*denB-h*(a*j+m)*EB*denA,
              h*(a*j+m*P)*A[2]*denB+(a*e+w*(a*j+m)+(a*j+m)*h*n)*delta+(a*e+w*(a*j+m))*g*u)
        equal(f"adjusted source loss {mask}", (EB*denA+w*growthA[4]*denB),
              (a*e+w*(a*j+m))*u-(P+w*j*b)*A[2]*denB-n*delta)
        if mask in (7,23):
            positive(f"positive absolute source deficit {mask}",r)
    for mask in (44,45,46,60):
        denC, C, growthC = face(mask)
        delta = D[3]*denC-C[3]*denD
        wdiff = D[4]*denC-C[4]*denD
        equal(f"terminal row3 {mask}", K*delta, g*C[1]*denD+h*wdiff)
        equal(f"terminal compensation {mask}", (a*j+m)*GD*denC+a*e*growthC[4]*denD,
              a*(j*C[2]*denD+j*v*delta+(e+j*w)*wdiff)+m*(GD*denC-a*e*C[1]*denD))
        if mask == 60:
            equal("actual face60 population difference", wdiff, j*(1+a+b)*denC*denD)
        else:
            equal(f"terminal population difference {mask}", wdiff, D[4]*denC)
        if mask != 45:
            q, y = denC-C[1], C[3]-denC
            equal(f"terminal y {mask}", K*y, g*q+h*(C[4]-denC))
            equal(f"terminal row0 {mask}", growthC[0], P*denC+a*q-b*v*y+b*w*(denC-C[4]))
            equal(f"terminal row1 {mask}", b*growthC[1]+c*growthC[0],
                  (b+a*c)*q+c*denC+b*dp*y)

    den44, _, growth44 = face(44)
    den45, x45, growth45 = face(45)
    den46, x46, growth46 = face(46)
    y45 = x45[3]-den45
    equal("face45 forces positive growth at 44", growth44[0]*den45, P*x45[0]*den44)
    positive("positive growth at 46", growth46[0])
    equal("face45 coordinate 0", P*(x45[0]-den45), (a+b*w)*den45-b*v*y45)
    equal("face45 row4", growth45[4], (1+m)*den45+j*(x45[0]-den45))
    equal("face45 row1", P*growth45[1], (D0-c*w)*den45+(c*v+P*dp)*y45)
    q46 = den46-x46[1]
    equal("face46 denominator", den46, K+g*H)
    equal("face46 deficit", q46, h*H+K*c*(e+w))
    excess = c*(e+w+f)+p-R
    equal("positive remainder for deficit minus R", q46-den46*R,
          (h-g*R-i-T)*H+i*(c*n+d+l*excess)+T*(c*n+d)+(l*T-1)*(c*f+p)+excess)
    equal("terminal coefficient gap", (b+a*c)*P-b*D0, a*c)
    equal("second product cross-weight gap", T*(denB+l*Y)-(l*T-1)*Y, T*denB+Y)
    return {"status": "PASS", "checks": len(labels), "faces": list(faces),
            "bordered_residents": sum(mask.bit_count() for mask in faces)}


if __name__ == "__main__":
    print(verify())
