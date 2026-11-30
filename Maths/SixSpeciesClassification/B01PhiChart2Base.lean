import Maths.SixSpeciesClassification.BulkDistinctDefinitions

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

def n0 (a E f x c s g r m : ℝ) : ℝ := a


def c0_0 (f x s r m : ℝ) : ℝ := (1)


def p0 (a E f x c s g r m : ℝ) : ℝ := (c0_0 f x s r m)*(a)


def n1 (a E f x c s g r m : ℝ) : ℝ := E


def c1_0 (f x s r m : ℝ) : ℝ := (1)


def p1 (a E f x c s g r m : ℝ) : ℝ := (c1_0 f x s r m)*(E)


def b2 (f x s r m : ℝ) : ℝ := f


def b3 (f x s r m : ℝ) : ℝ := x


def n4 (a E f x c s g r m : ℝ) : ℝ := c


def c4_0 (f x s r m : ℝ) : ℝ := (1)


def p4 (a E f x c s g r m : ℝ) : ℝ := (c4_0 f x s r m)*(c)


def b5 (f x s r m : ℝ) : ℝ := s


def n6 (a E f x c s g r m : ℝ) : ℝ := g


def c6_0 (f x s r m : ℝ) : ℝ := (1)


def p6 (a E f x c s g r m : ℝ) : ℝ := (c6_0 f x s r m)*(g)


def b7 (f x s r m : ℝ) : ℝ := r


def b8 (f x s r m : ℝ) : ℝ := m


def b9 (f x s r m : ℝ) : ℝ := 1


def n10 (a E f x c s g r m : ℝ) : ℝ := (b9 f x s r m) + (n1 a E f x c s g r m)


def c10_0 (f x s r m : ℝ) : ℝ := (b9 f x s r m)


def c10_1 (f x s r m : ℝ) : ℝ := (c1_0 f x s r m)


def p10 (a E f x c s g r m : ℝ) : ℝ := (c10_0 f x s r m)*(1) + (c10_1 f x s r m)*(E)


def b11 (f x s r m : ℝ) : ℝ := (b9 f x s r m) + (b2 f x s r m)


def b12 (f x s r m : ℝ) : ℝ := (b9 f x s r m) + (b5 f x s r m)


def b13 (f x s r m : ℝ) : ℝ := (b9 f x s r m) + (b3 f x s r m)


def b14 (f x s r m : ℝ) : ℝ := (b9 f x s r m) + (b7 f x s r m)


def b15 (f x s r m : ℝ) : ℝ := (b8 f x s r m) * (b14 f x s r m)


def b16 (f x s r m : ℝ) : ℝ := (b7 f x s r m) + (b15 f x s r m)


def n17 (a E f x c s g r m : ℝ) : ℝ := (n0 a E f x c s g r m) + (b5 f x s r m)


def c17_0 (f x s r m : ℝ) : ℝ := (b5 f x s r m)


def c17_1 (f x s r m : ℝ) : ℝ := (c0_0 f x s r m)


def p17 (a E f x c s g r m : ℝ) : ℝ := (c17_0 f x s r m)*(1) + (c17_1 f x s r m)*(a)


def b18 (f x s r m : ℝ) : ℝ := (b16 f x s r m) * (b12 f x s r m)


def n19 (a E f x c s g r m : ℝ) : ℝ := (n17 a E f x c s g r m) + (b18 f x s r m)


def c19_0 (f x s r m : ℝ) : ℝ := (c17_0 f x s r m) + (b18 f x s r m)


def c19_1 (f x s r m : ℝ) : ℝ := (c17_1 f x s r m)


def p19 (a E f x c s g r m : ℝ) : ℝ := (c19_0 f x s r m)*(1) + (c19_1 f x s r m)*(a)


def n20 (a E f x c s g r m : ℝ) : ℝ := (n10 a E f x c s g r m) * (n19 a E f x c s g r m)


def c20_0 (f x s r m : ℝ) : ℝ := ((c10_0 f x s r m)*(c19_0 f x s r m))


def c20_1 (f x s r m : ℝ) : ℝ := ((c10_1 f x s r m)*(c19_0 f x s r m))


def c20_2 (f x s r m : ℝ) : ℝ := ((c10_0 f x s r m)*(c19_1 f x s r m))


def c20_3 (f x s r m : ℝ) : ℝ := ((c10_1 f x s r m)*(c19_1 f x s r m))


def p20 (a E f x c s g r m : ℝ) : ℝ := (c20_0 f x s r m)*(1) + (c20_1 f x s r m)*(E) + (c20_2 f x s r m)*(a) + (c20_3 f x s r m)*(a*E)


def n21 (a E f x c s g r m : ℝ) : ℝ := (n4 a E f x c s g r m) * (b14 f x s r m)


def c21_0 (f x s r m : ℝ) : ℝ := ((c4_0 f x s r m)*(b14 f x s r m))


def p21 (a E f x c s g r m : ℝ) : ℝ := (c21_0 f x s r m)*(c)


def n22 (a E f x c s g r m : ℝ) : ℝ := (n21 a E f x c s g r m) * (b12 f x s r m)


def c22_0 (f x s r m : ℝ) : ℝ := ((c21_0 f x s r m)*(b12 f x s r m))


def p22 (a E f x c s g r m : ℝ) : ℝ := (c22_0 f x s r m)*(c)


def n23 (a E f x c s g r m : ℝ) : ℝ := (n20 a E f x c s g r m) + (n22 a E f x c s g r m)


def c23_0 (f x s r m : ℝ) : ℝ := (c20_0 f x s r m)


def c23_1 (f x s r m : ℝ) : ℝ := (c20_1 f x s r m)


def c23_2 (f x s r m : ℝ) : ℝ := (c22_0 f x s r m)


def c23_3 (f x s r m : ℝ) : ℝ := (c20_2 f x s r m)


def c23_4 (f x s r m : ℝ) : ℝ := (c20_3 f x s r m)


def p23 (a E f x c s g r m : ℝ) : ℝ := (c23_0 f x s r m)*(1) + (c23_1 f x s r m)*(E) + (c23_2 f x s r m)*(c) + (c23_3 f x s r m)*(a) + (c23_4 f x s r m)*(a*E)


def n24 (a E f x c s g r m : ℝ) : ℝ := (b13 f x s r m) * (n23 a E f x c s g r m)


def c24_0 (f x s r m : ℝ) : ℝ := ((b13 f x s r m)*(c23_0 f x s r m))


def c24_1 (f x s r m : ℝ) : ℝ := ((b13 f x s r m)*(c23_1 f x s r m))


def c24_2 (f x s r m : ℝ) : ℝ := ((b13 f x s r m)*(c23_2 f x s r m))


def c24_3 (f x s r m : ℝ) : ℝ := ((b13 f x s r m)*(c23_3 f x s r m))


def c24_4 (f x s r m : ℝ) : ℝ := ((b13 f x s r m)*(c23_4 f x s r m))


def p24 (a E f x c s g r m : ℝ) : ℝ := (c24_0 f x s r m)*(1) + (c24_1 f x s r m)*(E) + (c24_2 f x s r m)*(c) + (c24_3 f x s r m)*(a) + (c24_4 f x s r m)*(a*E)


def b25 (f x s r m : ℝ) : ℝ := (b14 f x s r m) * (b12 f x s r m)


def b26 (f x s r m : ℝ) : ℝ := (-(b25 f x s r m))


def n27 (a E f x c s g r m : ℝ) : ℝ := (n24 a E f x c s g r m) + (b26 f x s r m)


def c27_0 (f x s r m : ℝ) : ℝ := (c24_0 f x s r m) + (b26 f x s r m)


def c27_1 (f x s r m : ℝ) : ℝ := (c24_1 f x s r m)


def c27_2 (f x s r m : ℝ) : ℝ := (c24_2 f x s r m)


def c27_3 (f x s r m : ℝ) : ℝ := (c24_3 f x s r m)


def c27_4 (f x s r m : ℝ) : ℝ := (c24_4 f x s r m)


def p27 (a E f x c s g r m : ℝ) : ℝ := (c27_0 f x s r m)*(1) + (c27_1 f x s r m)*(E) + (c27_2 f x s r m)*(c) + (c27_3 f x s r m)*(a) + (c27_4 f x s r m)*(a*E)


def n28 (a E f x c s g r m : ℝ) : ℝ := (b13 f x s r m) * (n10 a E f x c s g r m)


def c28_0 (f x s r m : ℝ) : ℝ := ((b13 f x s r m)*(c10_0 f x s r m))


def c28_1 (f x s r m : ℝ) : ℝ := ((b13 f x s r m)*(c10_1 f x s r m))


def p28 (a E f x c s g r m : ℝ) : ℝ := (c28_0 f x s r m)*(1) + (c28_1 f x s r m)*(E)


def n29 (a E f x c s g r m : ℝ) : ℝ := (n28 a E f x c s g r m) * (n19 a E f x c s g r m)


def c29_0 (f x s r m : ℝ) : ℝ := ((c28_0 f x s r m)*(c19_0 f x s r m))


def c29_1 (f x s r m : ℝ) : ℝ := ((c28_1 f x s r m)*(c19_0 f x s r m))


def c29_2 (f x s r m : ℝ) : ℝ := ((c28_0 f x s r m)*(c19_1 f x s r m))


def c29_3 (f x s r m : ℝ) : ℝ := ((c28_1 f x s r m)*(c19_1 f x s r m))


def p29 (a E f x c s g r m : ℝ) : ℝ := (c29_0 f x s r m)*(1) + (c29_1 f x s r m)*(E) + (c29_2 f x s r m)*(a) + (c29_3 f x s r m)*(a*E)


def n30 (a E f x c s g r m : ℝ) : ℝ := (b3 f x s r m) * (n4 a E f x c s g r m)


def c30_0 (f x s r m : ℝ) : ℝ := ((b3 f x s r m)*(c4_0 f x s r m))


def p30 (a E f x c s g r m : ℝ) : ℝ := (c30_0 f x s r m)*(c)


def n31 (a E f x c s g r m : ℝ) : ℝ := (n30 a E f x c s g r m) * (b14 f x s r m)


def c31_0 (f x s r m : ℝ) : ℝ := ((c30_0 f x s r m)*(b14 f x s r m))


def p31 (a E f x c s g r m : ℝ) : ℝ := (c31_0 f x s r m)*(c)


def n32 (a E f x c s g r m : ℝ) : ℝ := (n31 a E f x c s g r m) * (b12 f x s r m)


def c32_0 (f x s r m : ℝ) : ℝ := ((c31_0 f x s r m)*(b12 f x s r m))


def p32 (a E f x c s g r m : ℝ) : ℝ := (c32_0 f x s r m)*(c)


def n33 (a E f x c s g r m : ℝ) : ℝ := (n29 a E f x c s g r m) + (n32 a E f x c s g r m)


def c33_0 (f x s r m : ℝ) : ℝ := (c29_0 f x s r m)


def c33_1 (f x s r m : ℝ) : ℝ := (c29_1 f x s r m)


def c33_2 (f x s r m : ℝ) : ℝ := (c32_0 f x s r m)


def c33_3 (f x s r m : ℝ) : ℝ := (c29_2 f x s r m)


def c33_4 (f x s r m : ℝ) : ℝ := (c29_3 f x s r m)


def p33 (a E f x c s g r m : ℝ) : ℝ := (c33_0 f x s r m)*(1) + (c33_1 f x s r m)*(E) + (c33_2 f x s r m)*(c) + (c33_3 f x s r m)*(a) + (c33_4 f x s r m)*(a*E)


def n34 (a E f x c s g r m : ℝ) : ℝ := (b2 f x s r m) * (n33 a E f x c s g r m)


def c34_0 (f x s r m : ℝ) : ℝ := ((b2 f x s r m)*(c33_0 f x s r m))


def c34_1 (f x s r m : ℝ) : ℝ := ((b2 f x s r m)*(c33_1 f x s r m))


def c34_2 (f x s r m : ℝ) : ℝ := ((b2 f x s r m)*(c33_2 f x s r m))


def c34_3 (f x s r m : ℝ) : ℝ := ((b2 f x s r m)*(c33_3 f x s r m))


def c34_4 (f x s r m : ℝ) : ℝ := ((b2 f x s r m)*(c33_4 f x s r m))


def p34 (a E f x c s g r m : ℝ) : ℝ := (c34_0 f x s r m)*(1) + (c34_1 f x s r m)*(E) + (c34_2 f x s r m)*(c) + (c34_3 f x s r m)*(a) + (c34_4 f x s r m)*(a*E)


def n35 (a E f x c s g r m : ℝ) : ℝ := (n24 a E f x c s g r m) + (n34 a E f x c s g r m)


def c35_0 (f x s r m : ℝ) : ℝ := (c24_0 f x s r m) + (c34_0 f x s r m)


def c35_1 (f x s r m : ℝ) : ℝ := (c24_1 f x s r m) + (c34_1 f x s r m)


def c35_2 (f x s r m : ℝ) : ℝ := (c24_2 f x s r m) + (c34_2 f x s r m)


def c35_3 (f x s r m : ℝ) : ℝ := (c24_3 f x s r m) + (c34_3 f x s r m)


def c35_4 (f x s r m : ℝ) : ℝ := (c24_4 f x s r m) + (c34_4 f x s r m)


def p35 (a E f x c s g r m : ℝ) : ℝ := (c35_0 f x s r m)*(1) + (c35_1 f x s r m)*(E) + (c35_2 f x s r m)*(c) + (c35_3 f x s r m)*(a) + (c35_4 f x s r m)*(a*E)


def n36 (a E f x c s g r m : ℝ) : ℝ := (n6 a E f x c s g r m) * (n19 a E f x c s g r m)


def c36_0 (f x s r m : ℝ) : ℝ := ((c6_0 f x s r m)*(c19_0 f x s r m))


def c36_1 (f x s r m : ℝ) : ℝ := ((c6_0 f x s r m)*(c19_1 f x s r m))


def p36 (a E f x c s g r m : ℝ) : ℝ := (c36_0 f x s r m)*(g) + (c36_1 f x s r m)*(a*g)


def n37 (a E f x c s g r m : ℝ) : ℝ := (n35 a E f x c s g r m) + (n36 a E f x c s g r m)


def c37_0 (f x s r m : ℝ) : ℝ := (c35_0 f x s r m)


def c37_1 (f x s r m : ℝ) : ℝ := (c36_0 f x s r m)


def c37_2 (f x s r m : ℝ) : ℝ := (c35_1 f x s r m)


def c37_3 (f x s r m : ℝ) : ℝ := (c35_2 f x s r m)


def c37_4 (f x s r m : ℝ) : ℝ := (c35_3 f x s r m)


def c37_5 (f x s r m : ℝ) : ℝ := (c36_1 f x s r m)


def c37_6 (f x s r m : ℝ) : ℝ := (c35_4 f x s r m)


def p37 (a E f x c s g r m : ℝ) : ℝ := (c37_0 f x s r m)*(1) + (c37_1 f x s r m)*(g) + (c37_2 f x s r m)*(E) + (c37_3 f x s r m)*(c) + (c37_4 f x s r m)*(a) + (c37_5 f x s r m)*(a*g) + (c37_6 f x s r m)*(a*E)


def n38 (a E f x c s g r m : ℝ) : ℝ := (n10 a E f x c s g r m) * (b2 f x s r m)


def c38_0 (f x s r m : ℝ) : ℝ := ((c10_0 f x s r m)*(b2 f x s r m))


def c38_1 (f x s r m : ℝ) : ℝ := ((c10_1 f x s r m)*(b2 f x s r m))


def p38 (a E f x c s g r m : ℝ) : ℝ := (c38_0 f x s r m)*(1) + (c38_1 f x s r m)*(E)


def n39 (a E f x c s g r m : ℝ) : ℝ := (n38 a E f x c s g r m) + (n6 a E f x c s g r m)


def c39_0 (f x s r m : ℝ) : ℝ := (c38_0 f x s r m)


def c39_1 (f x s r m : ℝ) : ℝ := (c6_0 f x s r m)


def c39_2 (f x s r m : ℝ) : ℝ := (c38_1 f x s r m)


def p39 (a E f x c s g r m : ℝ) : ℝ := (c39_0 f x s r m)*(1) + (c39_1 f x s r m)*(g) + (c39_2 f x s r m)*(E)


def n40 (a E f x c s g r m : ℝ) : ℝ := (b16 f x s r m) * (n39 a E f x c s g r m)


def c40_0 (f x s r m : ℝ) : ℝ := ((b16 f x s r m)*(c39_0 f x s r m))


def c40_1 (f x s r m : ℝ) : ℝ := ((b16 f x s r m)*(c39_1 f x s r m))


def c40_2 (f x s r m : ℝ) : ℝ := ((b16 f x s r m)*(c39_2 f x s r m))


def p40 (a E f x c s g r m : ℝ) : ℝ := (c40_0 f x s r m)*(1) + (c40_1 f x s r m)*(g) + (c40_2 f x s r m)*(E)


def n41 (a E f x c s g r m : ℝ) : ℝ := (b14 f x s r m) + (n40 a E f x c s g r m)


def c41_0 (f x s r m : ℝ) : ℝ := (b14 f x s r m) + (c40_0 f x s r m)


def c41_1 (f x s r m : ℝ) : ℝ := (c40_1 f x s r m)


def c41_2 (f x s r m : ℝ) : ℝ := (c40_2 f x s r m)


def p41 (a E f x c s g r m : ℝ) : ℝ := (c41_0 f x s r m)*(1) + (c41_1 f x s r m)*(g) + (c41_2 f x s r m)*(E)


def b42 (f x s r m : ℝ) : ℝ := (-(b9 f x s r m))


def n43 (a E f x c s g r m : ℝ) : ℝ := (n0 a E f x c s g r m) + (b42 f x s r m)


def c43_0 (f x s r m : ℝ) : ℝ := (b42 f x s r m)


def c43_1 (f x s r m : ℝ) : ℝ := (c0_0 f x s r m)


def p43 (a E f x c s g r m : ℝ) : ℝ := (c43_0 f x s r m)*(1) + (c43_1 f x s r m)*(a)


def n44 (a E f x c s g r m : ℝ) : ℝ := (n43 a E f x c s g r m) * (n41 a E f x c s g r m)


def c44_0 (f x s r m : ℝ) : ℝ := ((c43_0 f x s r m)*(c41_0 f x s r m))


def c44_1 (f x s r m : ℝ) : ℝ := ((c43_0 f x s r m)*(c41_1 f x s r m))


def c44_2 (f x s r m : ℝ) : ℝ := ((c43_0 f x s r m)*(c41_2 f x s r m))


def c44_3 (f x s r m : ℝ) : ℝ := ((c43_1 f x s r m)*(c41_0 f x s r m))


def c44_4 (f x s r m : ℝ) : ℝ := ((c43_1 f x s r m)*(c41_1 f x s r m))


def c44_5 (f x s r m : ℝ) : ℝ := ((c43_1 f x s r m)*(c41_2 f x s r m))


def p44 (a E f x c s g r m : ℝ) : ℝ := (c44_0 f x s r m)*(1) + (c44_1 f x s r m)*(g) + (c44_2 f x s r m)*(E) + (c44_3 f x s r m)*(a) + (c44_4 f x s r m)*(a*g) + (c44_5 f x s r m)*(a*E)


def n45 (a E f x c s g r m : ℝ) : ℝ := (n44 a E f x c s g r m) * (b13 f x s r m)


def c45_0 (f x s r m : ℝ) : ℝ := ((c44_0 f x s r m)*(b13 f x s r m))


def c45_1 (f x s r m : ℝ) : ℝ := ((c44_1 f x s r m)*(b13 f x s r m))


def c45_2 (f x s r m : ℝ) : ℝ := ((c44_2 f x s r m)*(b13 f x s r m))


def c45_3 (f x s r m : ℝ) : ℝ := ((c44_3 f x s r m)*(b13 f x s r m))


def c45_4 (f x s r m : ℝ) : ℝ := ((c44_4 f x s r m)*(b13 f x s r m))


def c45_5 (f x s r m : ℝ) : ℝ := ((c44_5 f x s r m)*(b13 f x s r m))


def p45 (a E f x c s g r m : ℝ) : ℝ := (c45_0 f x s r m)*(1) + (c45_1 f x s r m)*(g) + (c45_2 f x s r m)*(E) + (c45_3 f x s r m)*(a) + (c45_4 f x s r m)*(a*g) + (c45_5 f x s r m)*(a*E)


def b46 (f x s r m : ℝ) : ℝ := (b3 f x s r m) * (b16 f x s r m)


def b47 (f x s r m : ℝ) : ℝ := (b46 f x s r m) * (b2 f x s r m)


def b48 (f x s r m : ℝ) : ℝ := (-(b13 f x s r m))


def b49 (f x s r m : ℝ) : ℝ := (b47 f x s r m) + (b48 f x s r m)


def n50 (a E f x c s g r m : ℝ) : ℝ := (n27 a E f x c s g r m) * (b49 f x s r m)


def c50_0 (f x s r m : ℝ) : ℝ := ((c27_0 f x s r m)*(b49 f x s r m))


def c50_1 (f x s r m : ℝ) : ℝ := ((c27_1 f x s r m)*(b49 f x s r m))


def c50_2 (f x s r m : ℝ) : ℝ := ((c27_2 f x s r m)*(b49 f x s r m))


def c50_3 (f x s r m : ℝ) : ℝ := ((c27_3 f x s r m)*(b49 f x s r m))


def c50_4 (f x s r m : ℝ) : ℝ := ((c27_4 f x s r m)*(b49 f x s r m))


def p50 (a E f x c s g r m : ℝ) : ℝ := (c50_0 f x s r m)*(1) + (c50_1 f x s r m)*(E) + (c50_2 f x s r m)*(c) + (c50_3 f x s r m)*(a) + (c50_4 f x s r m)*(a*E)


def n51 (a E f x c s g r m : ℝ) : ℝ := (n45 a E f x c s g r m) + (n50 a E f x c s g r m)


def c51_0 (f x s r m : ℝ) : ℝ := (c45_0 f x s r m) + (c50_0 f x s r m)


def c51_1 (f x s r m : ℝ) : ℝ := (c45_1 f x s r m)


def c51_2 (f x s r m : ℝ) : ℝ := (c45_2 f x s r m) + (c50_1 f x s r m)


def c51_3 (f x s r m : ℝ) : ℝ := (c50_2 f x s r m)


def c51_4 (f x s r m : ℝ) : ℝ := (c45_3 f x s r m) + (c50_3 f x s r m)


def c51_5 (f x s r m : ℝ) : ℝ := (c45_4 f x s r m)


def c51_6 (f x s r m : ℝ) : ℝ := (c45_5 f x s r m) + (c50_4 f x s r m)


def p51 (a E f x c s g r m : ℝ) : ℝ := (c51_0 f x s r m)*(1) + (c51_1 f x s r m)*(g) + (c51_2 f x s r m)*(E) + (c51_3 f x s r m)*(c) + (c51_4 f x s r m)*(a) + (c51_5 f x s r m)*(a*g) + (c51_6 f x s r m)*(a*E)


def n52 (a E f x c s g r m : ℝ) : ℝ := (b16 f x s r m) * (n6 a E f x c s g r m)


def c52_0 (f x s r m : ℝ) : ℝ := ((b16 f x s r m)*(c6_0 f x s r m))


def p52 (a E f x c s g r m : ℝ) : ℝ := (c52_0 f x s r m)*(g)


def n53 (a E f x c s g r m : ℝ) : ℝ := (b14 f x s r m) + (n52 a E f x c s g r m)


def c53_0 (f x s r m : ℝ) : ℝ := (b14 f x s r m)


def c53_1 (f x s r m : ℝ) : ℝ := (c52_0 f x s r m)


def p53 (a E f x c s g r m : ℝ) : ℝ := (c53_0 f x s r m)*(1) + (c53_1 f x s r m)*(g)


def n54 (a E f x c s g r m : ℝ) : ℝ := (b3 f x s r m) * (n53 a E f x c s g r m)


def c54_0 (f x s r m : ℝ) : ℝ := ((b3 f x s r m)*(c53_0 f x s r m))


def c54_1 (f x s r m : ℝ) : ℝ := ((b3 f x s r m)*(c53_1 f x s r m))


def p54 (a E f x c s g r m : ℝ) : ℝ := (c54_0 f x s r m)*(1) + (c54_1 f x s r m)*(g)


def n55 (a E f x c s g r m : ℝ) : ℝ := (n10 a E f x c s g r m) * (b13 f x s r m)


def c55_0 (f x s r m : ℝ) : ℝ := ((c10_0 f x s r m)*(b13 f x s r m))


def c55_1 (f x s r m : ℝ) : ℝ := ((c10_1 f x s r m)*(b13 f x s r m))


def p55 (a E f x c s g r m : ℝ) : ℝ := (c55_0 f x s r m)*(1) + (c55_1 f x s r m)*(E)


def n56 (a E f x c s g r m : ℝ) : ℝ := (n54 a E f x c s g r m) + (n55 a E f x c s g r m)


def c56_0 (f x s r m : ℝ) : ℝ := (c54_0 f x s r m) + (c55_0 f x s r m)


def c56_1 (f x s r m : ℝ) : ℝ := (c54_1 f x s r m)


def c56_2 (f x s r m : ℝ) : ℝ := (c55_1 f x s r m)


def p56 (a E f x c s g r m : ℝ) : ℝ := (c56_0 f x s r m)*(1) + (c56_1 f x s r m)*(g) + (c56_2 f x s r m)*(E)


def b57 (f x s r m : ℝ) : ℝ := (b2 f x s r m) * (b3 f x s r m)


def b58 (f x s r m : ℝ) : ℝ := (b57 f x s r m) * (b14 f x s r m)


def n59 (a E f x c s g r m : ℝ) : ℝ := (b2 f x s r m) * (n10 a E f x c s g r m)


def c59_0 (f x s r m : ℝ) : ℝ := ((b2 f x s r m)*(c10_0 f x s r m))


def c59_1 (f x s r m : ℝ) : ℝ := ((b2 f x s r m)*(c10_1 f x s r m))


def p59 (a E f x c s g r m : ℝ) : ℝ := (c59_0 f x s r m)*(1) + (c59_1 f x s r m)*(E)


def n60 (a E f x c s g r m : ℝ) : ℝ := (n59 a E f x c s g r m) * (b13 f x s r m)


def c60_0 (f x s r m : ℝ) : ℝ := ((c59_0 f x s r m)*(b13 f x s r m))


def c60_1 (f x s r m : ℝ) : ℝ := ((c59_1 f x s r m)*(b13 f x s r m))


def p60 (a E f x c s g r m : ℝ) : ℝ := (c60_0 f x s r m)*(1) + (c60_1 f x s r m)*(E)


def n61 (a E f x c s g r m : ℝ) : ℝ := (b58 f x s r m) + (n60 a E f x c s g r m)


def c61_0 (f x s r m : ℝ) : ℝ := (b58 f x s r m) + (c60_0 f x s r m)


def c61_1 (f x s r m : ℝ) : ℝ := (c60_1 f x s r m)


def p61 (a E f x c s g r m : ℝ) : ℝ := (c61_0 f x s r m)*(1) + (c61_1 f x s r m)*(E)


def n62 (a E f x c s g r m : ℝ) : ℝ := (n6 a E f x c s g r m) * (b13 f x s r m)


def c62_0 (f x s r m : ℝ) : ℝ := ((c6_0 f x s r m)*(b13 f x s r m))


def p62 (a E f x c s g r m : ℝ) : ℝ := (c62_0 f x s r m)*(g)


def n63 (a E f x c s g r m : ℝ) : ℝ := (n61 a E f x c s g r m) + (n62 a E f x c s g r m)


def c63_0 (f x s r m : ℝ) : ℝ := (c61_0 f x s r m)


def c63_1 (f x s r m : ℝ) : ℝ := (c62_0 f x s r m)


def c63_2 (f x s r m : ℝ) : ℝ := (c61_1 f x s r m)


def p63 (a E f x c s g r m : ℝ) : ℝ := (c63_0 f x s r m)*(1) + (c63_1 f x s r m)*(g) + (c63_2 f x s r m)*(E)


def n64 (a E f x c s g r m : ℝ) : ℝ := (n10 a E f x c s g r m) + (n27 a E f x c s g r m)


def c64_0 (f x s r m : ℝ) : ℝ := (c10_0 f x s r m) + (c27_0 f x s r m)


def c64_1 (f x s r m : ℝ) : ℝ := (c10_1 f x s r m) + (c27_1 f x s r m)


def c64_2 (f x s r m : ℝ) : ℝ := (c27_2 f x s r m)


def c64_3 (f x s r m : ℝ) : ℝ := (c27_3 f x s r m)


def c64_4 (f x s r m : ℝ) : ℝ := (c27_4 f x s r m)


def p64 (a E f x c s g r m : ℝ) : ℝ := (c64_0 f x s r m)*(1) + (c64_1 f x s r m)*(E) + (c64_2 f x s r m)*(c) + (c64_3 f x s r m)*(a) + (c64_4 f x s r m)*(a*E)


def n65 (a E f x c s g r m : ℝ) : ℝ := (n64 a E f x c s g r m) * (n37 a E f x c s g r m)


def c65_0 (f x s r m : ℝ) : ℝ := ((c64_0 f x s r m)*(c37_0 f x s r m))


def c65_1 (f x s r m : ℝ) : ℝ := ((c64_0 f x s r m)*(c37_1 f x s r m))


def c65_2 (f x s r m : ℝ) : ℝ := ((c64_0 f x s r m)*(c37_2 f x s r m)) + ((c64_1 f x s r m)*(c37_0 f x s r m))


def c65_3 (f x s r m : ℝ) : ℝ := ((c64_1 f x s r m)*(c37_1 f x s r m))


def c65_4 (f x s r m : ℝ) : ℝ := ((c64_1 f x s r m)*(c37_2 f x s r m))


def c65_5 (f x s r m : ℝ) : ℝ := ((c64_0 f x s r m)*(c37_3 f x s r m)) + ((c64_2 f x s r m)*(c37_0 f x s r m))


def c65_6 (f x s r m : ℝ) : ℝ := ((c64_2 f x s r m)*(c37_1 f x s r m))


def c65_7 (f x s r m : ℝ) : ℝ := ((c64_1 f x s r m)*(c37_3 f x s r m)) + ((c64_2 f x s r m)*(c37_2 f x s r m))


def c65_8 (f x s r m : ℝ) : ℝ := ((c64_2 f x s r m)*(c37_3 f x s r m))


def c65_9 (f x s r m : ℝ) : ℝ := ((c64_0 f x s r m)*(c37_4 f x s r m)) + ((c64_3 f x s r m)*(c37_0 f x s r m))


def c65_10 (f x s r m : ℝ) : ℝ := ((c64_0 f x s r m)*(c37_5 f x s r m)) + ((c64_3 f x s r m)*(c37_1 f x s r m))


def c65_11 (f x s r m : ℝ) : ℝ := ((c64_0 f x s r m)*(c37_6 f x s r m)) + ((c64_1 f x s r m)*(c37_4 f x s r m)) + ((c64_3 f x s r m)*(c37_2 f x s r m)) + ((c64_4 f x s r m)*(c37_0 f x s r m))


def c65_12 (f x s r m : ℝ) : ℝ := ((c64_1 f x s r m)*(c37_5 f x s r m)) + ((c64_4 f x s r m)*(c37_1 f x s r m))


def c65_13 (f x s r m : ℝ) : ℝ := ((c64_1 f x s r m)*(c37_6 f x s r m)) + ((c64_4 f x s r m)*(c37_2 f x s r m))


def c65_14 (f x s r m : ℝ) : ℝ := ((c64_3 f x s r m)*(c37_3 f x s r m)) + ((c64_2 f x s r m)*(c37_4 f x s r m))


def c65_15 (f x s r m : ℝ) : ℝ := ((c64_2 f x s r m)*(c37_5 f x s r m))


def c65_16 (f x s r m : ℝ) : ℝ := ((c64_4 f x s r m)*(c37_3 f x s r m)) + ((c64_2 f x s r m)*(c37_6 f x s r m))


def c65_17 (f x s r m : ℝ) : ℝ := ((c64_3 f x s r m)*(c37_4 f x s r m))


def c65_18 (f x s r m : ℝ) : ℝ := ((c64_3 f x s r m)*(c37_5 f x s r m))


def c65_19 (f x s r m : ℝ) : ℝ := ((c64_3 f x s r m)*(c37_6 f x s r m)) + ((c64_4 f x s r m)*(c37_4 f x s r m))


def c65_20 (f x s r m : ℝ) : ℝ := ((c64_4 f x s r m)*(c37_5 f x s r m))


def c65_21 (f x s r m : ℝ) : ℝ := ((c64_4 f x s r m)*(c37_6 f x s r m))


def p65 (a E f x c s g r m : ℝ) : ℝ := (c65_0 f x s r m)*(1) + (c65_1 f x s r m)*(g) + (c65_2 f x s r m)*(E) + (c65_3 f x s r m)*(E*g) + (c65_4 f x s r m)*(E^2) + (c65_5 f x s r m)*(c) + (c65_6 f x s r m)*(c*g) + (c65_7 f x s r m)*(c*E) + (c65_8 f x s r m)*(c^2) + (c65_9 f x s r m)*(a) + (c65_10 f x s r m)*(a*g) + (c65_11 f x s r m)*(a*E) + (c65_12 f x s r m)*(a*E*g) + (c65_13 f x s r m)*(a*E^2) + (c65_14 f x s r m)*(a*c) + (c65_15 f x s r m)*(a*c*g) + (c65_16 f x s r m)*(a*c*E) + (c65_17 f x s r m)*(a^2) + (c65_18 f x s r m)*(a^2*g) + (c65_19 f x s r m)*(a^2*E) + (c65_20 f x s r m)*(a^2*E*g) + (c65_21 f x s r m)*(a^2*E^2)


def n66 (a E f x c s g r m : ℝ) : ℝ := (n41 a E f x c s g r m) * (b13 f x s r m)


def c66_0 (f x s r m : ℝ) : ℝ := ((c41_0 f x s r m)*(b13 f x s r m))


def c66_1 (f x s r m : ℝ) : ℝ := ((c41_1 f x s r m)*(b13 f x s r m))


def c66_2 (f x s r m : ℝ) : ℝ := ((c41_2 f x s r m)*(b13 f x s r m))


def p66 (a E f x c s g r m : ℝ) : ℝ := (c66_0 f x s r m)*(1) + (c66_1 f x s r m)*(g) + (c66_2 f x s r m)*(E)


def n67 (a E f x c s g r m : ℝ) : ℝ := (n66 a E f x c s g r m) + (n63 a E f x c s g r m)


def c67_0 (f x s r m : ℝ) : ℝ := (c66_0 f x s r m) + (c63_0 f x s r m)


def c67_1 (f x s r m : ℝ) : ℝ := (c66_1 f x s r m) + (c63_1 f x s r m)


def c67_2 (f x s r m : ℝ) : ℝ := (c66_2 f x s r m) + (c63_2 f x s r m)


def p67 (a E f x c s g r m : ℝ) : ℝ := (c67_0 f x s r m)*(1) + (c67_1 f x s r m)*(g) + (c67_2 f x s r m)*(E)


def n68 (a E f x c s g r m : ℝ) : ℝ := (n65 a E f x c s g r m) * (n67 a E f x c s g r m)


def c68_0 (f x s r m : ℝ) : ℝ := ((c65_0 f x s r m)*(c67_0 f x s r m))


def c68_1 (f x s r m : ℝ) : ℝ := ((c65_0 f x s r m)*(c67_1 f x s r m)) + ((c65_1 f x s r m)*(c67_0 f x s r m))


def c68_2 (f x s r m : ℝ) : ℝ := ((c65_1 f x s r m)*(c67_1 f x s r m))


def c68_3 (f x s r m : ℝ) : ℝ := ((c65_0 f x s r m)*(c67_2 f x s r m)) + ((c65_2 f x s r m)*(c67_0 f x s r m))


def c68_4 (f x s r m : ℝ) : ℝ := ((c65_2 f x s r m)*(c67_1 f x s r m)) + ((c65_1 f x s r m)*(c67_2 f x s r m)) + ((c65_3 f x s r m)*(c67_0 f x s r m))


def c68_5 (f x s r m : ℝ) : ℝ := ((c65_3 f x s r m)*(c67_1 f x s r m))


def c68_6 (f x s r m : ℝ) : ℝ := ((c65_2 f x s r m)*(c67_2 f x s r m)) + ((c65_4 f x s r m)*(c67_0 f x s r m))


def c68_7 (f x s r m : ℝ) : ℝ := ((c65_4 f x s r m)*(c67_1 f x s r m)) + ((c65_3 f x s r m)*(c67_2 f x s r m))


def c68_8 (f x s r m : ℝ) : ℝ := ((c65_4 f x s r m)*(c67_2 f x s r m))


def c68_9 (f x s r m : ℝ) : ℝ := ((c65_5 f x s r m)*(c67_0 f x s r m))


def c68_10 (f x s r m : ℝ) : ℝ := ((c65_5 f x s r m)*(c67_1 f x s r m)) + ((c65_6 f x s r m)*(c67_0 f x s r m))


def c68_11 (f x s r m : ℝ) : ℝ := ((c65_6 f x s r m)*(c67_1 f x s r m))


def c68_12 (f x s r m : ℝ) : ℝ := ((c65_5 f x s r m)*(c67_2 f x s r m)) + ((c65_7 f x s r m)*(c67_0 f x s r m))


def c68_13 (f x s r m : ℝ) : ℝ := ((c65_7 f x s r m)*(c67_1 f x s r m)) + ((c65_6 f x s r m)*(c67_2 f x s r m))


def c68_14 (f x s r m : ℝ) : ℝ := ((c65_7 f x s r m)*(c67_2 f x s r m))


def c68_15 (f x s r m : ℝ) : ℝ := ((c65_8 f x s r m)*(c67_0 f x s r m))


def c68_16 (f x s r m : ℝ) : ℝ := ((c65_8 f x s r m)*(c67_1 f x s r m))


def c68_17 (f x s r m : ℝ) : ℝ := ((c65_8 f x s r m)*(c67_2 f x s r m))


def c68_18 (f x s r m : ℝ) : ℝ := ((c65_9 f x s r m)*(c67_0 f x s r m))


def c68_19 (f x s r m : ℝ) : ℝ := ((c65_9 f x s r m)*(c67_1 f x s r m)) + ((c65_10 f x s r m)*(c67_0 f x s r m))


def c68_20 (f x s r m : ℝ) : ℝ := ((c65_10 f x s r m)*(c67_1 f x s r m))


def c68_21 (f x s r m : ℝ) : ℝ := ((c65_9 f x s r m)*(c67_2 f x s r m)) + ((c65_11 f x s r m)*(c67_0 f x s r m))


def c68_22 (f x s r m : ℝ) : ℝ := ((c65_11 f x s r m)*(c67_1 f x s r m)) + ((c65_10 f x s r m)*(c67_2 f x s r m)) + ((c65_12 f x s r m)*(c67_0 f x s r m))


def c68_23 (f x s r m : ℝ) : ℝ := ((c65_12 f x s r m)*(c67_1 f x s r m))


def c68_24 (f x s r m : ℝ) : ℝ := ((c65_11 f x s r m)*(c67_2 f x s r m)) + ((c65_13 f x s r m)*(c67_0 f x s r m))


def c68_25 (f x s r m : ℝ) : ℝ := ((c65_13 f x s r m)*(c67_1 f x s r m)) + ((c65_12 f x s r m)*(c67_2 f x s r m))


def c68_26 (f x s r m : ℝ) : ℝ := ((c65_13 f x s r m)*(c67_2 f x s r m))


def c68_27 (f x s r m : ℝ) : ℝ := ((c65_14 f x s r m)*(c67_0 f x s r m))


def c68_28 (f x s r m : ℝ) : ℝ := ((c65_14 f x s r m)*(c67_1 f x s r m)) + ((c65_15 f x s r m)*(c67_0 f x s r m))


def c68_29 (f x s r m : ℝ) : ℝ := ((c65_15 f x s r m)*(c67_1 f x s r m))


def c68_30 (f x s r m : ℝ) : ℝ := ((c65_14 f x s r m)*(c67_2 f x s r m)) + ((c65_16 f x s r m)*(c67_0 f x s r m))


def c68_31 (f x s r m : ℝ) : ℝ := ((c65_16 f x s r m)*(c67_1 f x s r m)) + ((c65_15 f x s r m)*(c67_2 f x s r m))


def c68_32 (f x s r m : ℝ) : ℝ := ((c65_16 f x s r m)*(c67_2 f x s r m))


def c68_33 (f x s r m : ℝ) : ℝ := ((c65_17 f x s r m)*(c67_0 f x s r m))


def c68_34 (f x s r m : ℝ) : ℝ := ((c65_17 f x s r m)*(c67_1 f x s r m)) + ((c65_18 f x s r m)*(c67_0 f x s r m))


def c68_35 (f x s r m : ℝ) : ℝ := ((c65_18 f x s r m)*(c67_1 f x s r m))


def c68_36 (f x s r m : ℝ) : ℝ := ((c65_17 f x s r m)*(c67_2 f x s r m)) + ((c65_19 f x s r m)*(c67_0 f x s r m))


def c68_37 (f x s r m : ℝ) : ℝ := ((c65_19 f x s r m)*(c67_1 f x s r m)) + ((c65_18 f x s r m)*(c67_2 f x s r m)) + ((c65_20 f x s r m)*(c67_0 f x s r m))


def c68_38 (f x s r m : ℝ) : ℝ := ((c65_20 f x s r m)*(c67_1 f x s r m))


def c68_39 (f x s r m : ℝ) : ℝ := ((c65_19 f x s r m)*(c67_2 f x s r m)) + ((c65_21 f x s r m)*(c67_0 f x s r m))


def c68_40 (f x s r m : ℝ) : ℝ := ((c65_21 f x s r m)*(c67_1 f x s r m)) + ((c65_20 f x s r m)*(c67_2 f x s r m))


def c68_41 (f x s r m : ℝ) : ℝ := ((c65_21 f x s r m)*(c67_2 f x s r m))


def p68 (a E f x c s g r m : ℝ) : ℝ := (c68_0 f x s r m)*(1) + (c68_1 f x s r m)*(g) + (c68_2 f x s r m)*(g^2) + (c68_3 f x s r m)*(E) + (c68_4 f x s r m)*(E*g) + (c68_5 f x s r m)*(E*g^2) + (c68_6 f x s r m)*(E^2) + (c68_7 f x s r m)*(E^2*g) + (c68_8 f x s r m)*(E^3) + (c68_9 f x s r m)*(c) + (c68_10 f x s r m)*(c*g) + (c68_11 f x s r m)*(c*g^2) + (c68_12 f x s r m)*(c*E) + (c68_13 f x s r m)*(c*E*g) + (c68_14 f x s r m)*(c*E^2) + (c68_15 f x s r m)*(c^2) + (c68_16 f x s r m)*(c^2*g) + (c68_17 f x s r m)*(c^2*E) + (c68_18 f x s r m)*(a) + (c68_19 f x s r m)*(a*g) + (c68_20 f x s r m)*(a*g^2) + (c68_21 f x s r m)*(a*E) + (c68_22 f x s r m)*(a*E*g) + (c68_23 f x s r m)*(a*E*g^2) + (c68_24 f x s r m)*(a*E^2) + (c68_25 f x s r m)*(a*E^2*g) + (c68_26 f x s r m)*(a*E^3) + (c68_27 f x s r m)*(a*c) + (c68_28 f x s r m)*(a*c*g) + (c68_29 f x s r m)*(a*c*g^2) + (c68_30 f x s r m)*(a*c*E) + (c68_31 f x s r m)*(a*c*E*g) + (c68_32 f x s r m)*(a*c*E^2) + (c68_33 f x s r m)*(a^2) + (c68_34 f x s r m)*(a^2*g) + (c68_35 f x s r m)*(a^2*g^2) + (c68_36 f x s r m)*(a^2*E) + (c68_37 f x s r m)*(a^2*E*g) + (c68_38 f x s r m)*(a^2*E*g^2) + (c68_39 f x s r m)*(a^2*E^2) + (c68_40 f x s r m)*(a^2*E^2*g) + (c68_41 f x s r m)*(a^2*E^3)


def n69 (a E f x c s g r m : ℝ) : ℝ := (n6 a E f x c s g r m) * (b16 f x s r m)


def c69_0 (f x s r m : ℝ) : ℝ := ((c6_0 f x s r m)*(b16 f x s r m))


def p69 (a E f x c s g r m : ℝ) : ℝ := (c69_0 f x s r m)*(g)


def b70 (f x s r m : ℝ) : ℝ := (b11 f x s r m) * (b7 f x s r m)


def n71 (a E f x c s g r m : ℝ) : ℝ := (n69 a E f x c s g r m) + (b70 f x s r m)


def c71_0 (f x s r m : ℝ) : ℝ := (b70 f x s r m)


def c71_1 (f x s r m : ℝ) : ℝ := (c69_0 f x s r m)


def p71 (a E f x c s g r m : ℝ) : ℝ := (c71_0 f x s r m)*(1) + (c71_1 f x s r m)*(g)


def n72 (a E f x c s g r m : ℝ) : ℝ := (n68 a E f x c s g r m) * (n71 a E f x c s g r m)


def c72_0 (f x s r m : ℝ) : ℝ := ((c68_0 f x s r m)*(c71_0 f x s r m))


def c72_1 (f x s r m : ℝ) : ℝ := ((c68_0 f x s r m)*(c71_1 f x s r m)) + ((c68_1 f x s r m)*(c71_0 f x s r m))


def c72_2 (f x s r m : ℝ) : ℝ := ((c68_1 f x s r m)*(c71_1 f x s r m)) + ((c68_2 f x s r m)*(c71_0 f x s r m))


def c72_3 (f x s r m : ℝ) : ℝ := ((c68_2 f x s r m)*(c71_1 f x s r m))


def c72_4 (f x s r m : ℝ) : ℝ := ((c68_3 f x s r m)*(c71_0 f x s r m))


def c72_5 (f x s r m : ℝ) : ℝ := ((c68_3 f x s r m)*(c71_1 f x s r m)) + ((c68_4 f x s r m)*(c71_0 f x s r m))


def c72_6 (f x s r m : ℝ) : ℝ := ((c68_4 f x s r m)*(c71_1 f x s r m)) + ((c68_5 f x s r m)*(c71_0 f x s r m))


def c72_7 (f x s r m : ℝ) : ℝ := ((c68_5 f x s r m)*(c71_1 f x s r m))


def c72_8 (f x s r m : ℝ) : ℝ := ((c68_6 f x s r m)*(c71_0 f x s r m))


def c72_9 (f x s r m : ℝ) : ℝ := ((c68_6 f x s r m)*(c71_1 f x s r m)) + ((c68_7 f x s r m)*(c71_0 f x s r m))


def c72_10 (f x s r m : ℝ) : ℝ := ((c68_7 f x s r m)*(c71_1 f x s r m))


def c72_11 (f x s r m : ℝ) : ℝ := ((c68_8 f x s r m)*(c71_0 f x s r m))


def c72_12 (f x s r m : ℝ) : ℝ := ((c68_8 f x s r m)*(c71_1 f x s r m))


def c72_13 (f x s r m : ℝ) : ℝ := ((c68_9 f x s r m)*(c71_0 f x s r m))


def c72_14 (f x s r m : ℝ) : ℝ := ((c68_9 f x s r m)*(c71_1 f x s r m)) + ((c68_10 f x s r m)*(c71_0 f x s r m))


def c72_15 (f x s r m : ℝ) : ℝ := ((c68_10 f x s r m)*(c71_1 f x s r m)) + ((c68_11 f x s r m)*(c71_0 f x s r m))


def c72_16 (f x s r m : ℝ) : ℝ := ((c68_11 f x s r m)*(c71_1 f x s r m))


def c72_17 (f x s r m : ℝ) : ℝ := ((c68_12 f x s r m)*(c71_0 f x s r m))


def c72_18 (f x s r m : ℝ) : ℝ := ((c68_12 f x s r m)*(c71_1 f x s r m)) + ((c68_13 f x s r m)*(c71_0 f x s r m))


def c72_19 (f x s r m : ℝ) : ℝ := ((c68_13 f x s r m)*(c71_1 f x s r m))


def c72_20 (f x s r m : ℝ) : ℝ := ((c68_14 f x s r m)*(c71_0 f x s r m))


def c72_21 (f x s r m : ℝ) : ℝ := ((c68_14 f x s r m)*(c71_1 f x s r m))


def c72_22 (f x s r m : ℝ) : ℝ := ((c68_15 f x s r m)*(c71_0 f x s r m))


def c72_23 (f x s r m : ℝ) : ℝ := ((c68_15 f x s r m)*(c71_1 f x s r m)) + ((c68_16 f x s r m)*(c71_0 f x s r m))


def c72_24 (f x s r m : ℝ) : ℝ := ((c68_16 f x s r m)*(c71_1 f x s r m))


def c72_25 (f x s r m : ℝ) : ℝ := ((c68_17 f x s r m)*(c71_0 f x s r m))


def c72_26 (f x s r m : ℝ) : ℝ := ((c68_17 f x s r m)*(c71_1 f x s r m))


def c72_27 (f x s r m : ℝ) : ℝ := ((c68_18 f x s r m)*(c71_0 f x s r m))


def c72_28 (f x s r m : ℝ) : ℝ := ((c68_18 f x s r m)*(c71_1 f x s r m)) + ((c68_19 f x s r m)*(c71_0 f x s r m))


def c72_29 (f x s r m : ℝ) : ℝ := ((c68_19 f x s r m)*(c71_1 f x s r m)) + ((c68_20 f x s r m)*(c71_0 f x s r m))


def c72_30 (f x s r m : ℝ) : ℝ := ((c68_20 f x s r m)*(c71_1 f x s r m))


def c72_31 (f x s r m : ℝ) : ℝ := ((c68_21 f x s r m)*(c71_0 f x s r m))


def c72_32 (f x s r m : ℝ) : ℝ := ((c68_21 f x s r m)*(c71_1 f x s r m)) + ((c68_22 f x s r m)*(c71_0 f x s r m))


def c72_33 (f x s r m : ℝ) : ℝ := ((c68_22 f x s r m)*(c71_1 f x s r m)) + ((c68_23 f x s r m)*(c71_0 f x s r m))


def c72_34 (f x s r m : ℝ) : ℝ := ((c68_23 f x s r m)*(c71_1 f x s r m))


def c72_35 (f x s r m : ℝ) : ℝ := ((c68_24 f x s r m)*(c71_0 f x s r m))


def c72_36 (f x s r m : ℝ) : ℝ := ((c68_24 f x s r m)*(c71_1 f x s r m)) + ((c68_25 f x s r m)*(c71_0 f x s r m))


def c72_37 (f x s r m : ℝ) : ℝ := ((c68_25 f x s r m)*(c71_1 f x s r m))


def c72_38 (f x s r m : ℝ) : ℝ := ((c68_26 f x s r m)*(c71_0 f x s r m))


def c72_39 (f x s r m : ℝ) : ℝ := ((c68_26 f x s r m)*(c71_1 f x s r m))


def c72_40 (f x s r m : ℝ) : ℝ := ((c68_27 f x s r m)*(c71_0 f x s r m))


def c72_41 (f x s r m : ℝ) : ℝ := ((c68_27 f x s r m)*(c71_1 f x s r m)) + ((c68_28 f x s r m)*(c71_0 f x s r m))


def c72_42 (f x s r m : ℝ) : ℝ := ((c68_28 f x s r m)*(c71_1 f x s r m)) + ((c68_29 f x s r m)*(c71_0 f x s r m))


def c72_43 (f x s r m : ℝ) : ℝ := ((c68_29 f x s r m)*(c71_1 f x s r m))


def c72_44 (f x s r m : ℝ) : ℝ := ((c68_30 f x s r m)*(c71_0 f x s r m))


def c72_45 (f x s r m : ℝ) : ℝ := ((c68_30 f x s r m)*(c71_1 f x s r m)) + ((c68_31 f x s r m)*(c71_0 f x s r m))


def c72_46 (f x s r m : ℝ) : ℝ := ((c68_31 f x s r m)*(c71_1 f x s r m))


def c72_47 (f x s r m : ℝ) : ℝ := ((c68_32 f x s r m)*(c71_0 f x s r m))


def c72_48 (f x s r m : ℝ) : ℝ := ((c68_32 f x s r m)*(c71_1 f x s r m))


def c72_49 (f x s r m : ℝ) : ℝ := ((c68_33 f x s r m)*(c71_0 f x s r m))


def c72_50 (f x s r m : ℝ) : ℝ := ((c68_33 f x s r m)*(c71_1 f x s r m)) + ((c68_34 f x s r m)*(c71_0 f x s r m))


def c72_51 (f x s r m : ℝ) : ℝ := ((c68_34 f x s r m)*(c71_1 f x s r m)) + ((c68_35 f x s r m)*(c71_0 f x s r m))


def c72_52 (f x s r m : ℝ) : ℝ := ((c68_35 f x s r m)*(c71_1 f x s r m))


def c72_53 (f x s r m : ℝ) : ℝ := ((c68_36 f x s r m)*(c71_0 f x s r m))


def c72_54 (f x s r m : ℝ) : ℝ := ((c68_36 f x s r m)*(c71_1 f x s r m)) + ((c68_37 f x s r m)*(c71_0 f x s r m))


def c72_55 (f x s r m : ℝ) : ℝ := ((c68_37 f x s r m)*(c71_1 f x s r m)) + ((c68_38 f x s r m)*(c71_0 f x s r m))


def c72_56 (f x s r m : ℝ) : ℝ := ((c68_38 f x s r m)*(c71_1 f x s r m))


def c72_57 (f x s r m : ℝ) : ℝ := ((c68_39 f x s r m)*(c71_0 f x s r m))


def c72_58 (f x s r m : ℝ) : ℝ := ((c68_39 f x s r m)*(c71_1 f x s r m)) + ((c68_40 f x s r m)*(c71_0 f x s r m))


def c72_59 (f x s r m : ℝ) : ℝ := ((c68_40 f x s r m)*(c71_1 f x s r m))


def c72_60 (f x s r m : ℝ) : ℝ := ((c68_41 f x s r m)*(c71_0 f x s r m))


def c72_61 (f x s r m : ℝ) : ℝ := ((c68_41 f x s r m)*(c71_1 f x s r m))


def p72 (a E f x c s g r m : ℝ) : ℝ := (c72_0 f x s r m)*(1) + (c72_1 f x s r m)*(g) + (c72_2 f x s r m)*(g^2) + (c72_3 f x s r m)*(g^3) + (c72_4 f x s r m)*(E) + (c72_5 f x s r m)*(E*g) + (c72_6 f x s r m)*(E*g^2) + (c72_7 f x s r m)*(E*g^3) + (c72_8 f x s r m)*(E^2) + (c72_9 f x s r m)*(E^2*g) + (c72_10 f x s r m)*(E^2*g^2) + (c72_11 f x s r m)*(E^3) + (c72_12 f x s r m)*(E^3*g) + (c72_13 f x s r m)*(c) + (c72_14 f x s r m)*(c*g) + (c72_15 f x s r m)*(c*g^2) + (c72_16 f x s r m)*(c*g^3) + (c72_17 f x s r m)*(c*E) + (c72_18 f x s r m)*(c*E*g) + (c72_19 f x s r m)*(c*E*g^2) + (c72_20 f x s r m)*(c*E^2) + (c72_21 f x s r m)*(c*E^2*g) + (c72_22 f x s r m)*(c^2) + (c72_23 f x s r m)*(c^2*g) + (c72_24 f x s r m)*(c^2*g^2) + (c72_25 f x s r m)*(c^2*E) + (c72_26 f x s r m)*(c^2*E*g) + (c72_27 f x s r m)*(a) + (c72_28 f x s r m)*(a*g) + (c72_29 f x s r m)*(a*g^2) + (c72_30 f x s r m)*(a*g^3) + (c72_31 f x s r m)*(a*E) + (c72_32 f x s r m)*(a*E*g) + (c72_33 f x s r m)*(a*E*g^2) + (c72_34 f x s r m)*(a*E*g^3) + (c72_35 f x s r m)*(a*E^2) + (c72_36 f x s r m)*(a*E^2*g) + (c72_37 f x s r m)*(a*E^2*g^2) + (c72_38 f x s r m)*(a*E^3) + (c72_39 f x s r m)*(a*E^3*g) + (c72_40 f x s r m)*(a*c) + (c72_41 f x s r m)*(a*c*g) + (c72_42 f x s r m)*(a*c*g^2) + (c72_43 f x s r m)*(a*c*g^3) + (c72_44 f x s r m)*(a*c*E) + (c72_45 f x s r m)*(a*c*E*g) + (c72_46 f x s r m)*(a*c*E*g^2) + (c72_47 f x s r m)*(a*c*E^2) + (c72_48 f x s r m)*(a*c*E^2*g) + (c72_49 f x s r m)*(a^2) + (c72_50 f x s r m)*(a^2*g) + (c72_51 f x s r m)*(a^2*g^2) + (c72_52 f x s r m)*(a^2*g^3) + (c72_53 f x s r m)*(a^2*E) + (c72_54 f x s r m)*(a^2*E*g) + (c72_55 f x s r m)*(a^2*E*g^2) + (c72_56 f x s r m)*(a^2*E*g^3) + (c72_57 f x s r m)*(a^2*E^2) + (c72_58 f x s r m)*(a^2*E^2*g) + (c72_59 f x s r m)*(a^2*E^2*g^2) + (c72_60 f x s r m)*(a^2*E^3) + (c72_61 f x s r m)*(a^2*E^3*g)


def b73 (f x s r m : ℝ) : ℝ := (b2 f x s r m) * (b8 f x s r m)


def b74 (f x s r m : ℝ) : ℝ := (b73 f x s r m) * (b14 f x s r m)


def n75 (a E f x c s g r m : ℝ) : ℝ := (n56 a E f x c s g r m) + (n63 a E f x c s g r m)


def c75_0 (f x s r m : ℝ) : ℝ := (c56_0 f x s r m) + (c63_0 f x s r m)


def c75_1 (f x s r m : ℝ) : ℝ := (c56_1 f x s r m) + (c63_1 f x s r m)


def c75_2 (f x s r m : ℝ) : ℝ := (c56_2 f x s r m) + (c63_2 f x s r m)


def p75 (a E f x c s g r m : ℝ) : ℝ := (c75_0 f x s r m)*(1) + (c75_1 f x s r m)*(g) + (c75_2 f x s r m)*(E)


def n76 (a E f x c s g r m : ℝ) : ℝ := (n65 a E f x c s g r m) * (n75 a E f x c s g r m)


def c76_0 (f x s r m : ℝ) : ℝ := ((c65_0 f x s r m)*(c75_0 f x s r m))


def c76_1 (f x s r m : ℝ) : ℝ := ((c65_0 f x s r m)*(c75_1 f x s r m)) + ((c65_1 f x s r m)*(c75_0 f x s r m))


def c76_2 (f x s r m : ℝ) : ℝ := ((c65_1 f x s r m)*(c75_1 f x s r m))


def c76_3 (f x s r m : ℝ) : ℝ := ((c65_0 f x s r m)*(c75_2 f x s r m)) + ((c65_2 f x s r m)*(c75_0 f x s r m))


def c76_4 (f x s r m : ℝ) : ℝ := ((c65_2 f x s r m)*(c75_1 f x s r m)) + ((c65_1 f x s r m)*(c75_2 f x s r m)) + ((c65_3 f x s r m)*(c75_0 f x s r m))


def c76_5 (f x s r m : ℝ) : ℝ := ((c65_3 f x s r m)*(c75_1 f x s r m))


def c76_6 (f x s r m : ℝ) : ℝ := ((c65_2 f x s r m)*(c75_2 f x s r m)) + ((c65_4 f x s r m)*(c75_0 f x s r m))


def c76_7 (f x s r m : ℝ) : ℝ := ((c65_4 f x s r m)*(c75_1 f x s r m)) + ((c65_3 f x s r m)*(c75_2 f x s r m))


def c76_8 (f x s r m : ℝ) : ℝ := ((c65_4 f x s r m)*(c75_2 f x s r m))


def c76_9 (f x s r m : ℝ) : ℝ := ((c65_5 f x s r m)*(c75_0 f x s r m))


def c76_10 (f x s r m : ℝ) : ℝ := ((c65_5 f x s r m)*(c75_1 f x s r m)) + ((c65_6 f x s r m)*(c75_0 f x s r m))


def c76_11 (f x s r m : ℝ) : ℝ := ((c65_6 f x s r m)*(c75_1 f x s r m))


def c76_12 (f x s r m : ℝ) : ℝ := ((c65_5 f x s r m)*(c75_2 f x s r m)) + ((c65_7 f x s r m)*(c75_0 f x s r m))


def c76_13 (f x s r m : ℝ) : ℝ := ((c65_7 f x s r m)*(c75_1 f x s r m)) + ((c65_6 f x s r m)*(c75_2 f x s r m))


def c76_14 (f x s r m : ℝ) : ℝ := ((c65_7 f x s r m)*(c75_2 f x s r m))


def c76_15 (f x s r m : ℝ) : ℝ := ((c65_8 f x s r m)*(c75_0 f x s r m))


def c76_16 (f x s r m : ℝ) : ℝ := ((c65_8 f x s r m)*(c75_1 f x s r m))


def c76_17 (f x s r m : ℝ) : ℝ := ((c65_8 f x s r m)*(c75_2 f x s r m))


def c76_18 (f x s r m : ℝ) : ℝ := ((c65_9 f x s r m)*(c75_0 f x s r m))


def c76_19 (f x s r m : ℝ) : ℝ := ((c65_9 f x s r m)*(c75_1 f x s r m)) + ((c65_10 f x s r m)*(c75_0 f x s r m))


def c76_20 (f x s r m : ℝ) : ℝ := ((c65_10 f x s r m)*(c75_1 f x s r m))


def c76_21 (f x s r m : ℝ) : ℝ := ((c65_9 f x s r m)*(c75_2 f x s r m)) + ((c65_11 f x s r m)*(c75_0 f x s r m))


def c76_22 (f x s r m : ℝ) : ℝ := ((c65_11 f x s r m)*(c75_1 f x s r m)) + ((c65_10 f x s r m)*(c75_2 f x s r m)) + ((c65_12 f x s r m)*(c75_0 f x s r m))


def c76_23 (f x s r m : ℝ) : ℝ := ((c65_12 f x s r m)*(c75_1 f x s r m))


def c76_24 (f x s r m : ℝ) : ℝ := ((c65_11 f x s r m)*(c75_2 f x s r m)) + ((c65_13 f x s r m)*(c75_0 f x s r m))


def c76_25 (f x s r m : ℝ) : ℝ := ((c65_13 f x s r m)*(c75_1 f x s r m)) + ((c65_12 f x s r m)*(c75_2 f x s r m))


def c76_26 (f x s r m : ℝ) : ℝ := ((c65_13 f x s r m)*(c75_2 f x s r m))


def c76_27 (f x s r m : ℝ) : ℝ := ((c65_14 f x s r m)*(c75_0 f x s r m))


def c76_28 (f x s r m : ℝ) : ℝ := ((c65_14 f x s r m)*(c75_1 f x s r m)) + ((c65_15 f x s r m)*(c75_0 f x s r m))


def c76_29 (f x s r m : ℝ) : ℝ := ((c65_15 f x s r m)*(c75_1 f x s r m))


def c76_30 (f x s r m : ℝ) : ℝ := ((c65_14 f x s r m)*(c75_2 f x s r m)) + ((c65_16 f x s r m)*(c75_0 f x s r m))


def c76_31 (f x s r m : ℝ) : ℝ := ((c65_16 f x s r m)*(c75_1 f x s r m)) + ((c65_15 f x s r m)*(c75_2 f x s r m))


def c76_32 (f x s r m : ℝ) : ℝ := ((c65_16 f x s r m)*(c75_2 f x s r m))


def c76_33 (f x s r m : ℝ) : ℝ := ((c65_17 f x s r m)*(c75_0 f x s r m))


def c76_34 (f x s r m : ℝ) : ℝ := ((c65_17 f x s r m)*(c75_1 f x s r m)) + ((c65_18 f x s r m)*(c75_0 f x s r m))


def c76_35 (f x s r m : ℝ) : ℝ := ((c65_18 f x s r m)*(c75_1 f x s r m))


def c76_36 (f x s r m : ℝ) : ℝ := ((c65_17 f x s r m)*(c75_2 f x s r m)) + ((c65_19 f x s r m)*(c75_0 f x s r m))


def c76_37 (f x s r m : ℝ) : ℝ := ((c65_19 f x s r m)*(c75_1 f x s r m)) + ((c65_18 f x s r m)*(c75_2 f x s r m)) + ((c65_20 f x s r m)*(c75_0 f x s r m))


def c76_38 (f x s r m : ℝ) : ℝ := ((c65_20 f x s r m)*(c75_1 f x s r m))


def c76_39 (f x s r m : ℝ) : ℝ := ((c65_19 f x s r m)*(c75_2 f x s r m)) + ((c65_21 f x s r m)*(c75_0 f x s r m))


def c76_40 (f x s r m : ℝ) : ℝ := ((c65_21 f x s r m)*(c75_1 f x s r m)) + ((c65_20 f x s r m)*(c75_2 f x s r m))


def c76_41 (f x s r m : ℝ) : ℝ := ((c65_21 f x s r m)*(c75_2 f x s r m))


def p76 (a E f x c s g r m : ℝ) : ℝ := (c76_0 f x s r m)*(1) + (c76_1 f x s r m)*(g) + (c76_2 f x s r m)*(g^2) + (c76_3 f x s r m)*(E) + (c76_4 f x s r m)*(E*g) + (c76_5 f x s r m)*(E*g^2) + (c76_6 f x s r m)*(E^2) + (c76_7 f x s r m)*(E^2*g) + (c76_8 f x s r m)*(E^3) + (c76_9 f x s r m)*(c) + (c76_10 f x s r m)*(c*g) + (c76_11 f x s r m)*(c*g^2) + (c76_12 f x s r m)*(c*E) + (c76_13 f x s r m)*(c*E*g) + (c76_14 f x s r m)*(c*E^2) + (c76_15 f x s r m)*(c^2) + (c76_16 f x s r m)*(c^2*g) + (c76_17 f x s r m)*(c^2*E) + (c76_18 f x s r m)*(a) + (c76_19 f x s r m)*(a*g) + (c76_20 f x s r m)*(a*g^2) + (c76_21 f x s r m)*(a*E) + (c76_22 f x s r m)*(a*E*g) + (c76_23 f x s r m)*(a*E*g^2) + (c76_24 f x s r m)*(a*E^2) + (c76_25 f x s r m)*(a*E^2*g) + (c76_26 f x s r m)*(a*E^3) + (c76_27 f x s r m)*(a*c) + (c76_28 f x s r m)*(a*c*g) + (c76_29 f x s r m)*(a*c*g^2) + (c76_30 f x s r m)*(a*c*E) + (c76_31 f x s r m)*(a*c*E*g) + (c76_32 f x s r m)*(a*c*E^2) + (c76_33 f x s r m)*(a^2) + (c76_34 f x s r m)*(a^2*g) + (c76_35 f x s r m)*(a^2*g^2) + (c76_36 f x s r m)*(a^2*E) + (c76_37 f x s r m)*(a^2*E*g) + (c76_38 f x s r m)*(a^2*E*g^2) + (c76_39 f x s r m)*(a^2*E^2) + (c76_40 f x s r m)*(a^2*E^2*g) + (c76_41 f x s r m)*(a^2*E^3)


def n77 (a E f x c s g r m : ℝ) : ℝ := (n6 a E f x c s g r m) * (n1 a E f x c s g r m)


def c77_0 (f x s r m : ℝ) : ℝ := ((c6_0 f x s r m)*(c1_0 f x s r m))


def p77 (a E f x c s g r m : ℝ) : ℝ := (c77_0 f x s r m)*(E*g)


def n78 (a E f x c s g r m : ℝ) : ℝ := (n77 a E f x c s g r m) * (n51 a E f x c s g r m)


def c78_0 (f x s r m : ℝ) : ℝ := ((c77_0 f x s r m)*(c51_0 f x s r m))


def c78_1 (f x s r m : ℝ) : ℝ := ((c77_0 f x s r m)*(c51_1 f x s r m))


def c78_2 (f x s r m : ℝ) : ℝ := ((c77_0 f x s r m)*(c51_2 f x s r m))


def c78_3 (f x s r m : ℝ) : ℝ := ((c77_0 f x s r m)*(c51_3 f x s r m))


def c78_4 (f x s r m : ℝ) : ℝ := ((c77_0 f x s r m)*(c51_4 f x s r m))


def c78_5 (f x s r m : ℝ) : ℝ := ((c77_0 f x s r m)*(c51_5 f x s r m))


def c78_6 (f x s r m : ℝ) : ℝ := ((c77_0 f x s r m)*(c51_6 f x s r m))


def p78 (a E f x c s g r m : ℝ) : ℝ := (c78_0 f x s r m)*(E*g) + (c78_1 f x s r m)*(E*g^2) + (c78_2 f x s r m)*(E^2*g) + (c78_3 f x s r m)*(c*E*g) + (c78_4 f x s r m)*(a*E*g) + (c78_5 f x s r m)*(a*E*g^2) + (c78_6 f x s r m)*(a*E^2*g)


def n79 (a E f x c s g r m : ℝ) : ℝ := (n78 a E f x c s g r m) * (n4 a E f x c s g r m)


def c79_0 (f x s r m : ℝ) : ℝ := ((c78_0 f x s r m)*(c4_0 f x s r m))


def c79_1 (f x s r m : ℝ) : ℝ := ((c78_1 f x s r m)*(c4_0 f x s r m))


def c79_2 (f x s r m : ℝ) : ℝ := ((c78_2 f x s r m)*(c4_0 f x s r m))


def c79_3 (f x s r m : ℝ) : ℝ := ((c78_3 f x s r m)*(c4_0 f x s r m))


def c79_4 (f x s r m : ℝ) : ℝ := ((c78_4 f x s r m)*(c4_0 f x s r m))


def c79_5 (f x s r m : ℝ) : ℝ := ((c78_5 f x s r m)*(c4_0 f x s r m))


def c79_6 (f x s r m : ℝ) : ℝ := ((c78_6 f x s r m)*(c4_0 f x s r m))


def p79 (a E f x c s g r m : ℝ) : ℝ := (c79_0 f x s r m)*(c*E*g) + (c79_1 f x s r m)*(c*E*g^2) + (c79_2 f x s r m)*(c*E^2*g) + (c79_3 f x s r m)*(c^2*E*g) + (c79_4 f x s r m)*(a*c*E*g) + (c79_5 f x s r m)*(a*c*E*g^2) + (c79_6 f x s r m)*(a*c*E^2*g)


def n80 (a E f x c s g r m : ℝ) : ℝ := (n79 a E f x c s g r m) * (b14 f x s r m)


def c80_0 (f x s r m : ℝ) : ℝ := ((c79_0 f x s r m)*(b14 f x s r m))


def c80_1 (f x s r m : ℝ) : ℝ := ((c79_1 f x s r m)*(b14 f x s r m))


def c80_2 (f x s r m : ℝ) : ℝ := ((c79_2 f x s r m)*(b14 f x s r m))


def c80_3 (f x s r m : ℝ) : ℝ := ((c79_3 f x s r m)*(b14 f x s r m))


def c80_4 (f x s r m : ℝ) : ℝ := ((c79_4 f x s r m)*(b14 f x s r m))


def c80_5 (f x s r m : ℝ) : ℝ := ((c79_5 f x s r m)*(b14 f x s r m))


def c80_6 (f x s r m : ℝ) : ℝ := ((c79_6 f x s r m)*(b14 f x s r m))


def p80 (a E f x c s g r m : ℝ) : ℝ := (c80_0 f x s r m)*(c*E*g) + (c80_1 f x s r m)*(c*E*g^2) + (c80_2 f x s r m)*(c*E^2*g) + (c80_3 f x s r m)*(c^2*E*g) + (c80_4 f x s r m)*(a*c*E*g) + (c80_5 f x s r m)*(a*c*E*g^2) + (c80_6 f x s r m)*(a*c*E^2*g)


def n81 (a E f x c s g r m : ℝ) : ℝ := (n80 a E f x c s g r m) * (b12 f x s r m)


def c81_0 (f x s r m : ℝ) : ℝ := ((c80_0 f x s r m)*(b12 f x s r m))


def c81_1 (f x s r m : ℝ) : ℝ := ((c80_1 f x s r m)*(b12 f x s r m))


def c81_2 (f x s r m : ℝ) : ℝ := ((c80_2 f x s r m)*(b12 f x s r m))


def c81_3 (f x s r m : ℝ) : ℝ := ((c80_3 f x s r m)*(b12 f x s r m))


def c81_4 (f x s r m : ℝ) : ℝ := ((c80_4 f x s r m)*(b12 f x s r m))


def c81_5 (f x s r m : ℝ) : ℝ := ((c80_5 f x s r m)*(b12 f x s r m))


def c81_6 (f x s r m : ℝ) : ℝ := ((c80_6 f x s r m)*(b12 f x s r m))


def p81 (a E f x c s g r m : ℝ) : ℝ := (c81_0 f x s r m)*(c*E*g) + (c81_1 f x s r m)*(c*E*g^2) + (c81_2 f x s r m)*(c*E^2*g) + (c81_3 f x s r m)*(c^2*E*g) + (c81_4 f x s r m)*(a*c*E*g) + (c81_5 f x s r m)*(a*c*E*g^2) + (c81_6 f x s r m)*(a*c*E^2*g)


def n82 (a E f x c s g r m : ℝ) : ℝ := (-(n81 a E f x c s g r m))


def c82_0 (f x s r m : ℝ) : ℝ := (-(c81_0 f x s r m))


def c82_1 (f x s r m : ℝ) : ℝ := (-(c81_1 f x s r m))


def c82_2 (f x s r m : ℝ) : ℝ := (-(c81_2 f x s r m))


def c82_3 (f x s r m : ℝ) : ℝ := (-(c81_3 f x s r m))


def c82_4 (f x s r m : ℝ) : ℝ := (-(c81_4 f x s r m))


def c82_5 (f x s r m : ℝ) : ℝ := (-(c81_5 f x s r m))


def c82_6 (f x s r m : ℝ) : ℝ := (-(c81_6 f x s r m))


def p82 (a E f x c s g r m : ℝ) : ℝ := (c82_0 f x s r m)*(c*E*g) + (c82_1 f x s r m)*(c*E*g^2) + (c82_2 f x s r m)*(c*E^2*g) + (c82_3 f x s r m)*(c^2*E*g) + (c82_4 f x s r m)*(a*c*E*g) + (c82_5 f x s r m)*(a*c*E*g^2) + (c82_6 f x s r m)*(a*c*E^2*g)


def n83 (a E f x c s g r m : ℝ) : ℝ := (n76 a E f x c s g r m) + (n82 a E f x c s g r m)


def c83_0 (f x s r m : ℝ) : ℝ := (c76_0 f x s r m)


def c83_1 (f x s r m : ℝ) : ℝ := (c76_1 f x s r m)


def c83_2 (f x s r m : ℝ) : ℝ := (c76_2 f x s r m)


def c83_3 (f x s r m : ℝ) : ℝ := (c76_3 f x s r m)


def c83_4 (f x s r m : ℝ) : ℝ := (c76_4 f x s r m)


def c83_5 (f x s r m : ℝ) : ℝ := (c76_5 f x s r m)


def c83_6 (f x s r m : ℝ) : ℝ := (c76_6 f x s r m)


def c83_7 (f x s r m : ℝ) : ℝ := (c76_7 f x s r m)


def c83_8 (f x s r m : ℝ) : ℝ := (c76_8 f x s r m)


def c83_9 (f x s r m : ℝ) : ℝ := (c76_9 f x s r m)


def c83_10 (f x s r m : ℝ) : ℝ := (c76_10 f x s r m)


def c83_11 (f x s r m : ℝ) : ℝ := (c76_11 f x s r m)


def c83_12 (f x s r m : ℝ) : ℝ := (c76_12 f x s r m)


def c83_13 (f x s r m : ℝ) : ℝ := (c76_13 f x s r m) + (c82_0 f x s r m)


def c83_14 (f x s r m : ℝ) : ℝ := (c82_1 f x s r m)


def c83_15 (f x s r m : ℝ) : ℝ := (c76_14 f x s r m)


def c83_16 (f x s r m : ℝ) : ℝ := (c82_2 f x s r m)


def c83_17 (f x s r m : ℝ) : ℝ := (c76_15 f x s r m)


def c83_18 (f x s r m : ℝ) : ℝ := (c76_16 f x s r m)


def c83_19 (f x s r m : ℝ) : ℝ := (c76_17 f x s r m)


def c83_20 (f x s r m : ℝ) : ℝ := (c82_3 f x s r m)


def c83_21 (f x s r m : ℝ) : ℝ := (c76_18 f x s r m)


def c83_22 (f x s r m : ℝ) : ℝ := (c76_19 f x s r m)


def c83_23 (f x s r m : ℝ) : ℝ := (c76_20 f x s r m)


def c83_24 (f x s r m : ℝ) : ℝ := (c76_21 f x s r m)


def c83_25 (f x s r m : ℝ) : ℝ := (c76_22 f x s r m)


def c83_26 (f x s r m : ℝ) : ℝ := (c76_23 f x s r m)


def c83_27 (f x s r m : ℝ) : ℝ := (c76_24 f x s r m)


def c83_28 (f x s r m : ℝ) : ℝ := (c76_25 f x s r m)


def c83_29 (f x s r m : ℝ) : ℝ := (c76_26 f x s r m)


def c83_30 (f x s r m : ℝ) : ℝ := (c76_27 f x s r m)


def c83_31 (f x s r m : ℝ) : ℝ := (c76_28 f x s r m)


def c83_32 (f x s r m : ℝ) : ℝ := (c76_29 f x s r m)


def c83_33 (f x s r m : ℝ) : ℝ := (c76_30 f x s r m)


def c83_34 (f x s r m : ℝ) : ℝ := (c76_31 f x s r m) + (c82_4 f x s r m)


def c83_35 (f x s r m : ℝ) : ℝ := (c82_5 f x s r m)


def c83_36 (f x s r m : ℝ) : ℝ := (c76_32 f x s r m)


def c83_37 (f x s r m : ℝ) : ℝ := (c82_6 f x s r m)


def c83_38 (f x s r m : ℝ) : ℝ := (c76_33 f x s r m)


def c83_39 (f x s r m : ℝ) : ℝ := (c76_34 f x s r m)


def c83_40 (f x s r m : ℝ) : ℝ := (c76_35 f x s r m)


def c83_41 (f x s r m : ℝ) : ℝ := (c76_36 f x s r m)


def c83_42 (f x s r m : ℝ) : ℝ := (c76_37 f x s r m)


def c83_43 (f x s r m : ℝ) : ℝ := (c76_38 f x s r m)


def c83_44 (f x s r m : ℝ) : ℝ := (c76_39 f x s r m)


def c83_45 (f x s r m : ℝ) : ℝ := (c76_40 f x s r m)


def c83_46 (f x s r m : ℝ) : ℝ := (c76_41 f x s r m)


def p83 (a E f x c s g r m : ℝ) : ℝ := (c83_0 f x s r m)*(1) + (c83_1 f x s r m)*(g) + (c83_2 f x s r m)*(g^2) + (c83_3 f x s r m)*(E) + (c83_4 f x s r m)*(E*g) + (c83_5 f x s r m)*(E*g^2) + (c83_6 f x s r m)*(E^2) + (c83_7 f x s r m)*(E^2*g) + (c83_8 f x s r m)*(E^3) + (c83_9 f x s r m)*(c) + (c83_10 f x s r m)*(c*g) + (c83_11 f x s r m)*(c*g^2) + (c83_12 f x s r m)*(c*E) + (c83_13 f x s r m)*(c*E*g) + (c83_14 f x s r m)*(c*E*g^2) + (c83_15 f x s r m)*(c*E^2) + (c83_16 f x s r m)*(c*E^2*g) + (c83_17 f x s r m)*(c^2) + (c83_18 f x s r m)*(c^2*g) + (c83_19 f x s r m)*(c^2*E) + (c83_20 f x s r m)*(c^2*E*g) + (c83_21 f x s r m)*(a) + (c83_22 f x s r m)*(a*g) + (c83_23 f x s r m)*(a*g^2) + (c83_24 f x s r m)*(a*E) + (c83_25 f x s r m)*(a*E*g) + (c83_26 f x s r m)*(a*E*g^2) + (c83_27 f x s r m)*(a*E^2) + (c83_28 f x s r m)*(a*E^2*g) + (c83_29 f x s r m)*(a*E^3) + (c83_30 f x s r m)*(a*c) + (c83_31 f x s r m)*(a*c*g) + (c83_32 f x s r m)*(a*c*g^2) + (c83_33 f x s r m)*(a*c*E) + (c83_34 f x s r m)*(a*c*E*g) + (c83_35 f x s r m)*(a*c*E*g^2) + (c83_36 f x s r m)*(a*c*E^2) + (c83_37 f x s r m)*(a*c*E^2*g) + (c83_38 f x s r m)*(a^2) + (c83_39 f x s r m)*(a^2*g) + (c83_40 f x s r m)*(a^2*g^2) + (c83_41 f x s r m)*(a^2*E) + (c83_42 f x s r m)*(a^2*E*g) + (c83_43 f x s r m)*(a^2*E*g^2) + (c83_44 f x s r m)*(a^2*E^2) + (c83_45 f x s r m)*(a^2*E^2*g) + (c83_46 f x s r m)*(a^2*E^3)


def n84 (a E f x c s g r m : ℝ) : ℝ := (b74 f x s r m) * (n83 a E f x c s g r m)


def c84_0 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_0 f x s r m))


def c84_1 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_1 f x s r m))


def c84_2 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_2 f x s r m))


def c84_3 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_3 f x s r m))


def c84_4 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_4 f x s r m))


def c84_5 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_5 f x s r m))


def c84_6 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_6 f x s r m))


def c84_7 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_7 f x s r m))


def c84_8 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_8 f x s r m))


def c84_9 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_9 f x s r m))


def c84_10 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_10 f x s r m))


def c84_11 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_11 f x s r m))


def c84_12 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_12 f x s r m))


def c84_13 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_13 f x s r m))


def c84_14 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_14 f x s r m))


def c84_15 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_15 f x s r m))


def c84_16 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_16 f x s r m))


def c84_17 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_17 f x s r m))


def c84_18 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_18 f x s r m))


def c84_19 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_19 f x s r m))


def c84_20 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_20 f x s r m))


def c84_21 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_21 f x s r m))


def c84_22 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_22 f x s r m))


def c84_23 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_23 f x s r m))


def c84_24 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_24 f x s r m))


def c84_25 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_25 f x s r m))


def c84_26 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_26 f x s r m))


def c84_27 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_27 f x s r m))


def c84_28 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_28 f x s r m))


def c84_29 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_29 f x s r m))


def c84_30 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_30 f x s r m))


def c84_31 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_31 f x s r m))


def c84_32 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_32 f x s r m))


def c84_33 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_33 f x s r m))


def c84_34 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_34 f x s r m))


def c84_35 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_35 f x s r m))


def c84_36 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_36 f x s r m))


def c84_37 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_37 f x s r m))


def c84_38 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_38 f x s r m))


def c84_39 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_39 f x s r m))


def c84_40 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_40 f x s r m))


def c84_41 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_41 f x s r m))


def c84_42 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_42 f x s r m))


def c84_43 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_43 f x s r m))


def c84_44 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_44 f x s r m))


def c84_45 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_45 f x s r m))


def c84_46 (f x s r m : ℝ) : ℝ := ((b74 f x s r m)*(c83_46 f x s r m))


def p84 (a E f x c s g r m : ℝ) : ℝ := (c84_0 f x s r m)*(1) + (c84_1 f x s r m)*(g) + (c84_2 f x s r m)*(g^2) + (c84_3 f x s r m)*(E) + (c84_4 f x s r m)*(E*g) + (c84_5 f x s r m)*(E*g^2) + (c84_6 f x s r m)*(E^2) + (c84_7 f x s r m)*(E^2*g) + (c84_8 f x s r m)*(E^3) + (c84_9 f x s r m)*(c) + (c84_10 f x s r m)*(c*g) + (c84_11 f x s r m)*(c*g^2) + (c84_12 f x s r m)*(c*E) + (c84_13 f x s r m)*(c*E*g) + (c84_14 f x s r m)*(c*E*g^2) + (c84_15 f x s r m)*(c*E^2) + (c84_16 f x s r m)*(c*E^2*g) + (c84_17 f x s r m)*(c^2) + (c84_18 f x s r m)*(c^2*g) + (c84_19 f x s r m)*(c^2*E) + (c84_20 f x s r m)*(c^2*E*g) + (c84_21 f x s r m)*(a) + (c84_22 f x s r m)*(a*g) + (c84_23 f x s r m)*(a*g^2) + (c84_24 f x s r m)*(a*E) + (c84_25 f x s r m)*(a*E*g) + (c84_26 f x s r m)*(a*E*g^2) + (c84_27 f x s r m)*(a*E^2) + (c84_28 f x s r m)*(a*E^2*g) + (c84_29 f x s r m)*(a*E^3) + (c84_30 f x s r m)*(a*c) + (c84_31 f x s r m)*(a*c*g) + (c84_32 f x s r m)*(a*c*g^2) + (c84_33 f x s r m)*(a*c*E) + (c84_34 f x s r m)*(a*c*E*g) + (c84_35 f x s r m)*(a*c*E*g^2) + (c84_36 f x s r m)*(a*c*E^2) + (c84_37 f x s r m)*(a*c*E^2*g) + (c84_38 f x s r m)*(a^2) + (c84_39 f x s r m)*(a^2*g) + (c84_40 f x s r m)*(a^2*g^2) + (c84_41 f x s r m)*(a^2*E) + (c84_42 f x s r m)*(a^2*E*g) + (c84_43 f x s r m)*(a^2*E*g^2) + (c84_44 f x s r m)*(a^2*E^2) + (c84_45 f x s r m)*(a^2*E^2*g) + (c84_46 f x s r m)*(a^2*E^3)


def n85 (a E f x c s g r m : ℝ) : ℝ := (n72 a E f x c s g r m) + (n84 a E f x c s g r m)


def c85_0 (f x s r m : ℝ) : ℝ := (c72_0 f x s r m) + (c84_0 f x s r m)


def c85_1 (f x s r m : ℝ) : ℝ := (c72_1 f x s r m) + (c84_1 f x s r m)


def c85_2 (f x s r m : ℝ) : ℝ := (c72_2 f x s r m) + (c84_2 f x s r m)


def c85_3 (f x s r m : ℝ) : ℝ := (c72_3 f x s r m)


def c85_4 (f x s r m : ℝ) : ℝ := (c72_4 f x s r m) + (c84_3 f x s r m)


def c85_5 (f x s r m : ℝ) : ℝ := (c72_5 f x s r m) + (c84_4 f x s r m)


def c85_6 (f x s r m : ℝ) : ℝ := (c72_6 f x s r m) + (c84_5 f x s r m)


def c85_7 (f x s r m : ℝ) : ℝ := (c72_7 f x s r m)


def c85_8 (f x s r m : ℝ) : ℝ := (c72_8 f x s r m) + (c84_6 f x s r m)


def c85_9 (f x s r m : ℝ) : ℝ := (c72_9 f x s r m) + (c84_7 f x s r m)


def c85_10 (f x s r m : ℝ) : ℝ := (c72_10 f x s r m)


def c85_11 (f x s r m : ℝ) : ℝ := (c72_11 f x s r m) + (c84_8 f x s r m)


def c85_12 (f x s r m : ℝ) : ℝ := (c72_12 f x s r m)


def c85_13 (f x s r m : ℝ) : ℝ := (c72_13 f x s r m) + (c84_9 f x s r m)


def c85_14 (f x s r m : ℝ) : ℝ := (c72_14 f x s r m) + (c84_10 f x s r m)


def c85_15 (f x s r m : ℝ) : ℝ := (c72_15 f x s r m) + (c84_11 f x s r m)


def c85_16 (f x s r m : ℝ) : ℝ := (c72_16 f x s r m)


def c85_17 (f x s r m : ℝ) : ℝ := (c72_17 f x s r m) + (c84_12 f x s r m)


def c85_18 (f x s r m : ℝ) : ℝ := (c72_18 f x s r m) + (c84_13 f x s r m)


def c85_19 (f x s r m : ℝ) : ℝ := (c72_19 f x s r m) + (c84_14 f x s r m)


def c85_20 (f x s r m : ℝ) : ℝ := (c72_20 f x s r m) + (c84_15 f x s r m)


def c85_21 (f x s r m : ℝ) : ℝ := (c72_21 f x s r m) + (c84_16 f x s r m)


def c85_22 (f x s r m : ℝ) : ℝ := (c72_22 f x s r m) + (c84_17 f x s r m)


def c85_23 (f x s r m : ℝ) : ℝ := (c72_23 f x s r m) + (c84_18 f x s r m)


def c85_24 (f x s r m : ℝ) : ℝ := (c72_24 f x s r m)


def c85_25 (f x s r m : ℝ) : ℝ := (c72_25 f x s r m) + (c84_19 f x s r m)


def c85_26 (f x s r m : ℝ) : ℝ := (c72_26 f x s r m) + (c84_20 f x s r m)


def c85_27 (f x s r m : ℝ) : ℝ := (c72_27 f x s r m) + (c84_21 f x s r m)


def c85_28 (f x s r m : ℝ) : ℝ := (c72_28 f x s r m) + (c84_22 f x s r m)


def c85_29 (f x s r m : ℝ) : ℝ := (c72_29 f x s r m) + (c84_23 f x s r m)


def c85_30 (f x s r m : ℝ) : ℝ := (c72_30 f x s r m)


def c85_31 (f x s r m : ℝ) : ℝ := (c72_31 f x s r m) + (c84_24 f x s r m)


def c85_32 (f x s r m : ℝ) : ℝ := (c72_32 f x s r m) + (c84_25 f x s r m)


def c85_33 (f x s r m : ℝ) : ℝ := (c72_33 f x s r m) + (c84_26 f x s r m)


def c85_34 (f x s r m : ℝ) : ℝ := (c72_34 f x s r m)


def c85_35 (f x s r m : ℝ) : ℝ := (c72_35 f x s r m) + (c84_27 f x s r m)


def c85_36 (f x s r m : ℝ) : ℝ := (c72_36 f x s r m) + (c84_28 f x s r m)


def c85_37 (f x s r m : ℝ) : ℝ := (c72_37 f x s r m)


def c85_38 (f x s r m : ℝ) : ℝ := (c72_38 f x s r m) + (c84_29 f x s r m)


def c85_39 (f x s r m : ℝ) : ℝ := (c72_39 f x s r m)


def c85_40 (f x s r m : ℝ) : ℝ := (c72_40 f x s r m) + (c84_30 f x s r m)


def c85_41 (f x s r m : ℝ) : ℝ := (c72_41 f x s r m) + (c84_31 f x s r m)


def c85_42 (f x s r m : ℝ) : ℝ := (c72_42 f x s r m) + (c84_32 f x s r m)


def c85_43 (f x s r m : ℝ) : ℝ := (c72_43 f x s r m)


def c85_44 (f x s r m : ℝ) : ℝ := (c72_44 f x s r m) + (c84_33 f x s r m)


def c85_45 (f x s r m : ℝ) : ℝ := (c72_45 f x s r m) + (c84_34 f x s r m)


def c85_46 (f x s r m : ℝ) : ℝ := (c72_46 f x s r m) + (c84_35 f x s r m)


def c85_47 (f x s r m : ℝ) : ℝ := (c72_47 f x s r m) + (c84_36 f x s r m)


def c85_48 (f x s r m : ℝ) : ℝ := (c72_48 f x s r m) + (c84_37 f x s r m)


def c85_49 (f x s r m : ℝ) : ℝ := (c72_49 f x s r m) + (c84_38 f x s r m)


def c85_50 (f x s r m : ℝ) : ℝ := (c72_50 f x s r m) + (c84_39 f x s r m)


def c85_51 (f x s r m : ℝ) : ℝ := (c72_51 f x s r m) + (c84_40 f x s r m)


def c85_52 (f x s r m : ℝ) : ℝ := (c72_52 f x s r m)


def c85_53 (f x s r m : ℝ) : ℝ := (c72_53 f x s r m) + (c84_41 f x s r m)


def c85_54 (f x s r m : ℝ) : ℝ := (c72_54 f x s r m) + (c84_42 f x s r m)


def c85_55 (f x s r m : ℝ) : ℝ := (c72_55 f x s r m) + (c84_43 f x s r m)


def c85_56 (f x s r m : ℝ) : ℝ := (c72_56 f x s r m)


def c85_57 (f x s r m : ℝ) : ℝ := (c72_57 f x s r m) + (c84_44 f x s r m)


def c85_58 (f x s r m : ℝ) : ℝ := (c72_58 f x s r m) + (c84_45 f x s r m)


def c85_59 (f x s r m : ℝ) : ℝ := (c72_59 f x s r m)


def c85_60 (f x s r m : ℝ) : ℝ := (c72_60 f x s r m) + (c84_46 f x s r m)


def c85_61 (f x s r m : ℝ) : ℝ := (c72_61 f x s r m)


def p85 (a E f x c s g r m : ℝ) : ℝ := (c85_0 f x s r m)*(1) + (c85_1 f x s r m)*(g) + (c85_2 f x s r m)*(g^2) + (c85_3 f x s r m)*(g^3) + (c85_4 f x s r m)*(E) + (c85_5 f x s r m)*(E*g) + (c85_6 f x s r m)*(E*g^2) + (c85_7 f x s r m)*(E*g^3) + (c85_8 f x s r m)*(E^2) + (c85_9 f x s r m)*(E^2*g) + (c85_10 f x s r m)*(E^2*g^2) + (c85_11 f x s r m)*(E^3) + (c85_12 f x s r m)*(E^3*g) + (c85_13 f x s r m)*(c) + (c85_14 f x s r m)*(c*g) + (c85_15 f x s r m)*(c*g^2) + (c85_16 f x s r m)*(c*g^3) + (c85_17 f x s r m)*(c*E) + (c85_18 f x s r m)*(c*E*g) + (c85_19 f x s r m)*(c*E*g^2) + (c85_20 f x s r m)*(c*E^2) + (c85_21 f x s r m)*(c*E^2*g) + (c85_22 f x s r m)*(c^2) + (c85_23 f x s r m)*(c^2*g) + (c85_24 f x s r m)*(c^2*g^2) + (c85_25 f x s r m)*(c^2*E) + (c85_26 f x s r m)*(c^2*E*g) + (c85_27 f x s r m)*(a) + (c85_28 f x s r m)*(a*g) + (c85_29 f x s r m)*(a*g^2) + (c85_30 f x s r m)*(a*g^3) + (c85_31 f x s r m)*(a*E) + (c85_32 f x s r m)*(a*E*g) + (c85_33 f x s r m)*(a*E*g^2) + (c85_34 f x s r m)*(a*E*g^3) + (c85_35 f x s r m)*(a*E^2) + (c85_36 f x s r m)*(a*E^2*g) + (c85_37 f x s r m)*(a*E^2*g^2) + (c85_38 f x s r m)*(a*E^3) + (c85_39 f x s r m)*(a*E^3*g) + (c85_40 f x s r m)*(a*c) + (c85_41 f x s r m)*(a*c*g) + (c85_42 f x s r m)*(a*c*g^2) + (c85_43 f x s r m)*(a*c*g^3) + (c85_44 f x s r m)*(a*c*E) + (c85_45 f x s r m)*(a*c*E*g) + (c85_46 f x s r m)*(a*c*E*g^2) + (c85_47 f x s r m)*(a*c*E^2) + (c85_48 f x s r m)*(a*c*E^2*g) + (c85_49 f x s r m)*(a^2) + (c85_50 f x s r m)*(a^2*g) + (c85_51 f x s r m)*(a^2*g^2) + (c85_52 f x s r m)*(a^2*g^3) + (c85_53 f x s r m)*(a^2*E) + (c85_54 f x s r m)*(a^2*E*g) + (c85_55 f x s r m)*(a^2*E*g^2) + (c85_56 f x s r m)*(a^2*E*g^3) + (c85_57 f x s r m)*(a^2*E^2) + (c85_58 f x s r m)*(a^2*E^2*g) + (c85_59 f x s r m)*(a^2*E^2*g^2) + (c85_60 f x s r m)*(a^2*E^3) + (c85_61 f x s r m)*(a^2*E^3*g)


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
