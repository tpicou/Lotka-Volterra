import Maths.SixSpeciesClassification.BulkDistinctDefinitions

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

def n0 (a E f l x y z s v : ℝ) : ℝ := a


def c0_0 (f l x s v : ℝ) : ℝ := (1)


def p0 (a E f l x y z s v : ℝ) : ℝ := (c0_0 f l x s v)*(a)


def n1 (a E f l x y z s v : ℝ) : ℝ := E


def c1_0 (f l x s v : ℝ) : ℝ := (1)


def p1 (a E f l x y z s v : ℝ) : ℝ := (c1_0 f l x s v)*(E)


def b2 (f l x s v : ℝ) : ℝ := f


def b3 (f l x s v : ℝ) : ℝ := l


def b4 (f l x s v : ℝ) : ℝ := x


def n5 (a E f l x y z s v : ℝ) : ℝ := y


def c5_0 (f l x s v : ℝ) : ℝ := (1)


def p5 (a E f l x y z s v : ℝ) : ℝ := (c5_0 f l x s v)*(y)


def n6 (a E f l x y z s v : ℝ) : ℝ := z


def c6_0 (f l x s v : ℝ) : ℝ := (1)


def p6 (a E f l x y z s v : ℝ) : ℝ := (c6_0 f l x s v)*(z)


def b7 (f l x s v : ℝ) : ℝ := s


def b8 (f l x s v : ℝ) : ℝ := v


def b9 (f l x s v : ℝ) : ℝ := 1


def n10 (a E f l x y z s v : ℝ) : ℝ := (b9 f l x s v) + (n1 a E f l x y z s v)


def c10_0 (f l x s v : ℝ) : ℝ := (b9 f l x s v)


def c10_1 (f l x s v : ℝ) : ℝ := (c1_0 f l x s v)


def p10 (a E f l x y z s v : ℝ) : ℝ := (c10_0 f l x s v)*(1) + (c10_1 f l x s v)*(E)


def b11 (f l x s v : ℝ) : ℝ := (b9 f l x s v) + (b2 f l x s v)


def b12 (f l x s v : ℝ) : ℝ := (b9 f l x s v) + (b4 f l x s v)


def n13 (a E f l x y z s v : ℝ) : ℝ := (b12 f l x s v) + (n5 a E f l x y z s v)


def c13_0 (f l x s v : ℝ) : ℝ := (b12 f l x s v)


def c13_1 (f l x s v : ℝ) : ℝ := (c5_0 f l x s v)


def p13 (a E f l x y z s v : ℝ) : ℝ := (c13_0 f l x s v)*(1) + (c13_1 f l x s v)*(y)


def b14 (f l x s v : ℝ) : ℝ := (b9 f l x s v) + (b7 f l x s v)


def b15 (f l x s v : ℝ) : ℝ := (b3 f l x s v) * (b8 f l x s v)


def b16 (f l x s v : ℝ) : ℝ := (b11 f l x s v) + (b15 f l x s v)


def n17 (a E f l x y z s v : ℝ) : ℝ := (b2 f l x s v) * (n5 a E f l x y z s v)


def c17_0 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c5_0 f l x s v))


def p17 (a E f l x y z s v : ℝ) : ℝ := (c17_0 f l x s v)*(y)


def n18 (a E f l x y z s v : ℝ) : ℝ := (b8 f l x s v) * (n13 a E f l x y z s v)


def c18_0 (f l x s v : ℝ) : ℝ := ((b8 f l x s v)*(c13_0 f l x s v))


def c18_1 (f l x s v : ℝ) : ℝ := ((b8 f l x s v)*(c13_1 f l x s v))


def p18 (a E f l x y z s v : ℝ) : ℝ := (c18_0 f l x s v)*(1) + (c18_1 f l x s v)*(y)


def n19 (a E f l x y z s v : ℝ) : ℝ := (n17 a E f l x y z s v) + (n18 a E f l x y z s v)


def c19_0 (f l x s v : ℝ) : ℝ := (c18_0 f l x s v)


def c19_1 (f l x s v : ℝ) : ℝ := (c17_0 f l x s v) + (c18_1 f l x s v)


def p19 (a E f l x y z s v : ℝ) : ℝ := (c19_0 f l x s v)*(1) + (c19_1 f l x s v)*(y)


def n20 (a E f l x y z s v : ℝ) : ℝ := (n0 a E f l x y z s v) + (b7 f l x s v)


def c20_0 (f l x s v : ℝ) : ℝ := (b7 f l x s v)


def c20_1 (f l x s v : ℝ) : ℝ := (c0_0 f l x s v)


def p20 (a E f l x y z s v : ℝ) : ℝ := (c20_0 f l x s v)*(1) + (c20_1 f l x s v)*(a)


def n21 (a E f l x y z s v : ℝ) : ℝ := (n20 a E f l x y z s v) * (b16 f l x s v)


def c21_0 (f l x s v : ℝ) : ℝ := ((c20_0 f l x s v)*(b16 f l x s v))


def c21_1 (f l x s v : ℝ) : ℝ := ((c20_1 f l x s v)*(b16 f l x s v))


def p21 (a E f l x y z s v : ℝ) : ℝ := (c21_0 f l x s v)*(1) + (c21_1 f l x s v)*(a)


def b22 (f l x s v : ℝ) : ℝ := (b3 f l x s v) * (b11 f l x s v)


def b23 (f l x s v : ℝ) : ℝ := (b22 f l x s v) * (b14 f l x s v)


def n24 (a E f l x y z s v : ℝ) : ℝ := (n21 a E f l x y z s v) + (b23 f l x s v)


def c24_0 (f l x s v : ℝ) : ℝ := (c21_0 f l x s v) + (b23 f l x s v)


def c24_1 (f l x s v : ℝ) : ℝ := (c21_1 f l x s v)


def p24 (a E f l x y z s v : ℝ) : ℝ := (c24_0 f l x s v)*(1) + (c24_1 f l x s v)*(a)


def n25 (a E f l x y z s v : ℝ) : ℝ := (n10 a E f l x y z s v) * (n24 a E f l x y z s v)


def c25_0 (f l x s v : ℝ) : ℝ := ((c10_0 f l x s v)*(c24_0 f l x s v))


def c25_1 (f l x s v : ℝ) : ℝ := ((c10_1 f l x s v)*(c24_0 f l x s v))


def c25_2 (f l x s v : ℝ) : ℝ := ((c10_0 f l x s v)*(c24_1 f l x s v))


def c25_3 (f l x s v : ℝ) : ℝ := ((c10_1 f l x s v)*(c24_1 f l x s v))


def p25 (a E f l x y z s v : ℝ) : ℝ := (c25_0 f l x s v)*(1) + (c25_1 f l x s v)*(E) + (c25_2 f l x s v)*(a) + (c25_3 f l x s v)*(a*E)


def n26 (a E f l x y z s v : ℝ) : ℝ := (n6 a E f l x y z s v) * (b11 f l x s v)


def c26_0 (f l x s v : ℝ) : ℝ := ((c6_0 f l x s v)*(b11 f l x s v))


def p26 (a E f l x y z s v : ℝ) : ℝ := (c26_0 f l x s v)*(z)


def n27 (a E f l x y z s v : ℝ) : ℝ := (n26 a E f l x y z s v) * (b14 f l x s v)


def c27_0 (f l x s v : ℝ) : ℝ := ((c26_0 f l x s v)*(b14 f l x s v))


def p27 (a E f l x y z s v : ℝ) : ℝ := (c27_0 f l x s v)*(z)


def n28 (a E f l x y z s v : ℝ) : ℝ := (n25 a E f l x y z s v) + (n27 a E f l x y z s v)


def c28_0 (f l x s v : ℝ) : ℝ := (c25_0 f l x s v)


def c28_1 (f l x s v : ℝ) : ℝ := (c25_1 f l x s v)


def c28_2 (f l x s v : ℝ) : ℝ := (c27_0 f l x s v)


def c28_3 (f l x s v : ℝ) : ℝ := (c25_2 f l x s v)


def c28_4 (f l x s v : ℝ) : ℝ := (c25_3 f l x s v)


def p28 (a E f l x y z s v : ℝ) : ℝ := (c28_0 f l x s v)*(1) + (c28_1 f l x s v)*(E) + (c28_2 f l x s v)*(z) + (c28_3 f l x s v)*(a) + (c28_4 f l x s v)*(a*E)


def n29 (a E f l x y z s v : ℝ) : ℝ := (n13 a E f l x y z s v) * (n28 a E f l x y z s v)


def c29_0 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c28_0 f l x s v))


def c29_1 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c28_0 f l x s v))


def c29_2 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c28_1 f l x s v))


def c29_3 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c28_1 f l x s v))


def c29_4 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c28_2 f l x s v))


def c29_5 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c28_2 f l x s v))


def c29_6 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c28_3 f l x s v))


def c29_7 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c28_3 f l x s v))


def c29_8 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c28_4 f l x s v))


def c29_9 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c28_4 f l x s v))


def p29 (a E f l x y z s v : ℝ) : ℝ := (c29_0 f l x s v)*(1) + (c29_1 f l x s v)*(y) + (c29_2 f l x s v)*(E) + (c29_3 f l x s v)*(E*y) + (c29_4 f l x s v)*(z) + (c29_5 f l x s v)*(z*y) + (c29_6 f l x s v)*(a) + (c29_7 f l x s v)*(a*y) + (c29_8 f l x s v)*(a*E) + (c29_9 f l x s v)*(a*E*y)


def b30 (f l x s v : ℝ) : ℝ := (b11 f l x s v) * (b14 f l x s v)


def b31 (f l x s v : ℝ) : ℝ := (-(b30 f l x s v))


def n32 (a E f l x y z s v : ℝ) : ℝ := (n29 a E f l x y z s v) + (b31 f l x s v)


def c32_0 (f l x s v : ℝ) : ℝ := (c29_0 f l x s v) + (b31 f l x s v)


def c32_1 (f l x s v : ℝ) : ℝ := (c29_1 f l x s v)


def c32_2 (f l x s v : ℝ) : ℝ := (c29_2 f l x s v)


def c32_3 (f l x s v : ℝ) : ℝ := (c29_3 f l x s v)


def c32_4 (f l x s v : ℝ) : ℝ := (c29_4 f l x s v)


def c32_5 (f l x s v : ℝ) : ℝ := (c29_5 f l x s v)


def c32_6 (f l x s v : ℝ) : ℝ := (c29_6 f l x s v)


def c32_7 (f l x s v : ℝ) : ℝ := (c29_7 f l x s v)


def c32_8 (f l x s v : ℝ) : ℝ := (c29_8 f l x s v)


def c32_9 (f l x s v : ℝ) : ℝ := (c29_9 f l x s v)


def p32 (a E f l x y z s v : ℝ) : ℝ := (c32_0 f l x s v)*(1) + (c32_1 f l x s v)*(y) + (c32_2 f l x s v)*(E) + (c32_3 f l x s v)*(E*y) + (c32_4 f l x s v)*(z) + (c32_5 f l x s v)*(z*y) + (c32_6 f l x s v)*(a) + (c32_7 f l x s v)*(a*y) + (c32_8 f l x s v)*(a*E) + (c32_9 f l x s v)*(a*E*y)


def n33 (a E f l x y z s v : ℝ) : ℝ := (b12 f l x s v) * (n10 a E f l x y z s v)


def c33_0 (f l x s v : ℝ) : ℝ := ((b12 f l x s v)*(c10_0 f l x s v))


def c33_1 (f l x s v : ℝ) : ℝ := ((b12 f l x s v)*(c10_1 f l x s v))


def p33 (a E f l x y z s v : ℝ) : ℝ := (c33_0 f l x s v)*(1) + (c33_1 f l x s v)*(E)


def n34 (a E f l x y z s v : ℝ) : ℝ := (n33 a E f l x y z s v) * (n24 a E f l x y z s v)


def c34_0 (f l x s v : ℝ) : ℝ := ((c33_0 f l x s v)*(c24_0 f l x s v))


def c34_1 (f l x s v : ℝ) : ℝ := ((c33_1 f l x s v)*(c24_0 f l x s v))


def c34_2 (f l x s v : ℝ) : ℝ := ((c33_0 f l x s v)*(c24_1 f l x s v))


def c34_3 (f l x s v : ℝ) : ℝ := ((c33_1 f l x s v)*(c24_1 f l x s v))


def p34 (a E f l x y z s v : ℝ) : ℝ := (c34_0 f l x s v)*(1) + (c34_1 f l x s v)*(E) + (c34_2 f l x s v)*(a) + (c34_3 f l x s v)*(a*E)


def n35 (a E f l x y z s v : ℝ) : ℝ := (b4 f l x s v) * (n6 a E f l x y z s v)


def c35_0 (f l x s v : ℝ) : ℝ := ((b4 f l x s v)*(c6_0 f l x s v))


def p35 (a E f l x y z s v : ℝ) : ℝ := (c35_0 f l x s v)*(z)


def n36 (a E f l x y z s v : ℝ) : ℝ := (n35 a E f l x y z s v) * (b11 f l x s v)


def c36_0 (f l x s v : ℝ) : ℝ := ((c35_0 f l x s v)*(b11 f l x s v))


def p36 (a E f l x y z s v : ℝ) : ℝ := (c36_0 f l x s v)*(z)


def n37 (a E f l x y z s v : ℝ) : ℝ := (n36 a E f l x y z s v) * (b14 f l x s v)


def c37_0 (f l x s v : ℝ) : ℝ := ((c36_0 f l x s v)*(b14 f l x s v))


def p37 (a E f l x y z s v : ℝ) : ℝ := (c37_0 f l x s v)*(z)


def n38 (a E f l x y z s v : ℝ) : ℝ := (n34 a E f l x y z s v) + (n37 a E f l x y z s v)


def c38_0 (f l x s v : ℝ) : ℝ := (c34_0 f l x s v)


def c38_1 (f l x s v : ℝ) : ℝ := (c34_1 f l x s v)


def c38_2 (f l x s v : ℝ) : ℝ := (c37_0 f l x s v)


def c38_3 (f l x s v : ℝ) : ℝ := (c34_2 f l x s v)


def c38_4 (f l x s v : ℝ) : ℝ := (c34_3 f l x s v)


def p38 (a E f l x y z s v : ℝ) : ℝ := (c38_0 f l x s v)*(1) + (c38_1 f l x s v)*(E) + (c38_2 f l x s v)*(z) + (c38_3 f l x s v)*(a) + (c38_4 f l x s v)*(a*E)


def n39 (a E f l x y z s v : ℝ) : ℝ := (b2 f l x s v) * (n38 a E f l x y z s v)


def c39_0 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c38_0 f l x s v))


def c39_1 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c38_1 f l x s v))


def c39_2 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c38_2 f l x s v))


def c39_3 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c38_3 f l x s v))


def c39_4 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c38_4 f l x s v))


def p39 (a E f l x y z s v : ℝ) : ℝ := (c39_0 f l x s v)*(1) + (c39_1 f l x s v)*(E) + (c39_2 f l x s v)*(z) + (c39_3 f l x s v)*(a) + (c39_4 f l x s v)*(a*E)


def n40 (a E f l x y z s v : ℝ) : ℝ := (n29 a E f l x y z s v) + (n39 a E f l x y z s v)


def c40_0 (f l x s v : ℝ) : ℝ := (c29_0 f l x s v) + (c39_0 f l x s v)


def c40_1 (f l x s v : ℝ) : ℝ := (c29_1 f l x s v)


def c40_2 (f l x s v : ℝ) : ℝ := (c29_2 f l x s v) + (c39_1 f l x s v)


def c40_3 (f l x s v : ℝ) : ℝ := (c29_3 f l x s v)


def c40_4 (f l x s v : ℝ) : ℝ := (c29_4 f l x s v) + (c39_2 f l x s v)


def c40_5 (f l x s v : ℝ) : ℝ := (c29_5 f l x s v)


def c40_6 (f l x s v : ℝ) : ℝ := (c29_6 f l x s v) + (c39_3 f l x s v)


def c40_7 (f l x s v : ℝ) : ℝ := (c29_7 f l x s v)


def c40_8 (f l x s v : ℝ) : ℝ := (c29_8 f l x s v) + (c39_4 f l x s v)


def c40_9 (f l x s v : ℝ) : ℝ := (c29_9 f l x s v)


def p40 (a E f l x y z s v : ℝ) : ℝ := (c40_0 f l x s v)*(1) + (c40_1 f l x s v)*(y) + (c40_2 f l x s v)*(E) + (c40_3 f l x s v)*(E*y) + (c40_4 f l x s v)*(z) + (c40_5 f l x s v)*(z*y) + (c40_6 f l x s v)*(a) + (c40_7 f l x s v)*(a*y) + (c40_8 f l x s v)*(a*E) + (c40_9 f l x s v)*(a*E*y)


def n41 (a E f l x y z s v : ℝ) : ℝ := (n13 a E f l x y z s v) * (n40 a E f l x y z s v)


def c41_0 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c40_0 f l x s v))


def c41_1 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c40_1 f l x s v)) + ((c13_1 f l x s v)*(c40_0 f l x s v))


def c41_2 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c40_1 f l x s v))


def c41_3 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c40_2 f l x s v))


def c41_4 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c40_3 f l x s v)) + ((c13_1 f l x s v)*(c40_2 f l x s v))


def c41_5 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c40_3 f l x s v))


def c41_6 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c40_4 f l x s v))


def c41_7 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c40_5 f l x s v)) + ((c13_1 f l x s v)*(c40_4 f l x s v))


def c41_8 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c40_5 f l x s v))


def c41_9 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c40_6 f l x s v))


def c41_10 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c40_7 f l x s v)) + ((c13_1 f l x s v)*(c40_6 f l x s v))


def c41_11 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c40_7 f l x s v))


def c41_12 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c40_8 f l x s v))


def c41_13 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c40_9 f l x s v)) + ((c13_1 f l x s v)*(c40_8 f l x s v))


def c41_14 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c40_9 f l x s v))


def p41 (a E f l x y z s v : ℝ) : ℝ := (c41_0 f l x s v)*(1) + (c41_1 f l x s v)*(y) + (c41_2 f l x s v)*(y^2) + (c41_3 f l x s v)*(E) + (c41_4 f l x s v)*(E*y) + (c41_5 f l x s v)*(E*y^2) + (c41_6 f l x s v)*(z) + (c41_7 f l x s v)*(z*y) + (c41_8 f l x s v)*(z*y^2) + (c41_9 f l x s v)*(a) + (c41_10 f l x s v)*(a*y) + (c41_11 f l x s v)*(a*y^2) + (c41_12 f l x s v)*(a*E) + (c41_13 f l x s v)*(a*E*y) + (c41_14 f l x s v)*(a*E*y^2)


def n42 (a E f l x y z s v : ℝ) : ℝ := (n19 a E f l x y z s v) * (n24 a E f l x y z s v)


def c42_0 (f l x s v : ℝ) : ℝ := ((c19_0 f l x s v)*(c24_0 f l x s v))


def c42_1 (f l x s v : ℝ) : ℝ := ((c19_1 f l x s v)*(c24_0 f l x s v))


def c42_2 (f l x s v : ℝ) : ℝ := ((c19_0 f l x s v)*(c24_1 f l x s v))


def c42_3 (f l x s v : ℝ) : ℝ := ((c19_1 f l x s v)*(c24_1 f l x s v))


def p42 (a E f l x y z s v : ℝ) : ℝ := (c42_0 f l x s v)*(1) + (c42_1 f l x s v)*(y) + (c42_2 f l x s v)*(a) + (c42_3 f l x s v)*(a*y)


def n43 (a E f l x y z s v : ℝ) : ℝ := (n41 a E f l x y z s v) + (n42 a E f l x y z s v)


def c43_0 (f l x s v : ℝ) : ℝ := (c41_0 f l x s v) + (c42_0 f l x s v)


def c43_1 (f l x s v : ℝ) : ℝ := (c41_1 f l x s v) + (c42_1 f l x s v)


def c43_2 (f l x s v : ℝ) : ℝ := (c41_2 f l x s v)


def c43_3 (f l x s v : ℝ) : ℝ := (c41_3 f l x s v)


def c43_4 (f l x s v : ℝ) : ℝ := (c41_4 f l x s v)


def c43_5 (f l x s v : ℝ) : ℝ := (c41_5 f l x s v)


def c43_6 (f l x s v : ℝ) : ℝ := (c41_6 f l x s v)


def c43_7 (f l x s v : ℝ) : ℝ := (c41_7 f l x s v)


def c43_8 (f l x s v : ℝ) : ℝ := (c41_8 f l x s v)


def c43_9 (f l x s v : ℝ) : ℝ := (c41_9 f l x s v) + (c42_2 f l x s v)


def c43_10 (f l x s v : ℝ) : ℝ := (c41_10 f l x s v) + (c42_3 f l x s v)


def c43_11 (f l x s v : ℝ) : ℝ := (c41_11 f l x s v)


def c43_12 (f l x s v : ℝ) : ℝ := (c41_12 f l x s v)


def c43_13 (f l x s v : ℝ) : ℝ := (c41_13 f l x s v)


def c43_14 (f l x s v : ℝ) : ℝ := (c41_14 f l x s v)


def p43 (a E f l x y z s v : ℝ) : ℝ := (c43_0 f l x s v)*(1) + (c43_1 f l x s v)*(y) + (c43_2 f l x s v)*(y^2) + (c43_3 f l x s v)*(E) + (c43_4 f l x s v)*(E*y) + (c43_5 f l x s v)*(E*y^2) + (c43_6 f l x s v)*(z) + (c43_7 f l x s v)*(z*y) + (c43_8 f l x s v)*(z*y^2) + (c43_9 f l x s v)*(a) + (c43_10 f l x s v)*(a*y) + (c43_11 f l x s v)*(a*y^2) + (c43_12 f l x s v)*(a*E) + (c43_13 f l x s v)*(a*E*y) + (c43_14 f l x s v)*(a*E*y^2)


def n44 (a E f l x y z s v : ℝ) : ℝ := (b3 f l x s v) * (n10 a E f l x y z s v)


def c44_0 (f l x s v : ℝ) : ℝ := ((b3 f l x s v)*(c10_0 f l x s v))


def c44_1 (f l x s v : ℝ) : ℝ := ((b3 f l x s v)*(c10_1 f l x s v))


def p44 (a E f l x y z s v : ℝ) : ℝ := (c44_0 f l x s v)*(1) + (c44_1 f l x s v)*(E)


def n45 (a E f l x y z s v : ℝ) : ℝ := (n44 a E f l x y z s v) * (b2 f l x s v)


def c45_0 (f l x s v : ℝ) : ℝ := ((c44_0 f l x s v)*(b2 f l x s v))


def c45_1 (f l x s v : ℝ) : ℝ := ((c44_1 f l x s v)*(b2 f l x s v))


def p45 (a E f l x y z s v : ℝ) : ℝ := (c45_0 f l x s v)*(1) + (c45_1 f l x s v)*(E)


def n46 (a E f l x y z s v : ℝ) : ℝ := (b9 f l x s v) + (n45 a E f l x y z s v)


def c46_0 (f l x s v : ℝ) : ℝ := (b9 f l x s v) + (c45_0 f l x s v)


def c46_1 (f l x s v : ℝ) : ℝ := (c45_1 f l x s v)


def p46 (a E f l x y z s v : ℝ) : ℝ := (c46_0 f l x s v)*(1) + (c46_1 f l x s v)*(E)


def n47 (a E f l x y z s v : ℝ) : ℝ := (n13 a E f l x y z s v) * (n46 a E f l x y z s v)


def c47_0 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c46_0 f l x s v))


def c47_1 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c46_0 f l x s v))


def c47_2 (f l x s v : ℝ) : ℝ := ((c13_0 f l x s v)*(c46_1 f l x s v))


def c47_3 (f l x s v : ℝ) : ℝ := ((c13_1 f l x s v)*(c46_1 f l x s v))


def p47 (a E f l x y z s v : ℝ) : ℝ := (c47_0 f l x s v)*(1) + (c47_1 f l x s v)*(y) + (c47_2 f l x s v)*(E) + (c47_3 f l x s v)*(E*y)


def n48 (a E f l x y z s v : ℝ) : ℝ := (b3 f l x s v) * (n19 a E f l x y z s v)


def c48_0 (f l x s v : ℝ) : ℝ := ((b3 f l x s v)*(c19_0 f l x s v))


def c48_1 (f l x s v : ℝ) : ℝ := ((b3 f l x s v)*(c19_1 f l x s v))


def p48 (a E f l x y z s v : ℝ) : ℝ := (c48_0 f l x s v)*(1) + (c48_1 f l x s v)*(y)


def n49 (a E f l x y z s v : ℝ) : ℝ := (n47 a E f l x y z s v) + (n48 a E f l x y z s v)


def c49_0 (f l x s v : ℝ) : ℝ := (c47_0 f l x s v) + (c48_0 f l x s v)


def c49_1 (f l x s v : ℝ) : ℝ := (c47_1 f l x s v) + (c48_1 f l x s v)


def c49_2 (f l x s v : ℝ) : ℝ := (c47_2 f l x s v)


def c49_3 (f l x s v : ℝ) : ℝ := (c47_3 f l x s v)


def p49 (a E f l x y z s v : ℝ) : ℝ := (c49_0 f l x s v)*(1) + (c49_1 f l x s v)*(y) + (c49_2 f l x s v)*(E) + (c49_3 f l x s v)*(E*y)


def b50 (f l x s v : ℝ) : ℝ := (-(b9 f l x s v))


def n51 (a E f l x y z s v : ℝ) : ℝ := (n0 a E f l x y z s v) + (b50 f l x s v)


def c51_0 (f l x s v : ℝ) : ℝ := (b50 f l x s v)


def c51_1 (f l x s v : ℝ) : ℝ := (c0_0 f l x s v)


def p51 (a E f l x y z s v : ℝ) : ℝ := (c51_0 f l x s v)*(1) + (c51_1 f l x s v)*(a)


def n52 (a E f l x y z s v : ℝ) : ℝ := (n51 a E f l x y z s v) * (n49 a E f l x y z s v)


def c52_0 (f l x s v : ℝ) : ℝ := ((c51_0 f l x s v)*(c49_0 f l x s v))


def c52_1 (f l x s v : ℝ) : ℝ := ((c51_0 f l x s v)*(c49_1 f l x s v))


def c52_2 (f l x s v : ℝ) : ℝ := ((c51_0 f l x s v)*(c49_2 f l x s v))


def c52_3 (f l x s v : ℝ) : ℝ := ((c51_0 f l x s v)*(c49_3 f l x s v))


def c52_4 (f l x s v : ℝ) : ℝ := ((c51_1 f l x s v)*(c49_0 f l x s v))


def c52_5 (f l x s v : ℝ) : ℝ := ((c51_1 f l x s v)*(c49_1 f l x s v))


def c52_6 (f l x s v : ℝ) : ℝ := ((c51_1 f l x s v)*(c49_2 f l x s v))


def c52_7 (f l x s v : ℝ) : ℝ := ((c51_1 f l x s v)*(c49_3 f l x s v))


def p52 (a E f l x y z s v : ℝ) : ℝ := (c52_0 f l x s v)*(1) + (c52_1 f l x s v)*(y) + (c52_2 f l x s v)*(E) + (c52_3 f l x s v)*(E*y) + (c52_4 f l x s v)*(a) + (c52_5 f l x s v)*(a*y) + (c52_6 f l x s v)*(a*E) + (c52_7 f l x s v)*(a*E*y)


def n53 (a E f l x y z s v : ℝ) : ℝ := (n52 a E f l x y z s v) * (b16 f l x s v)


def c53_0 (f l x s v : ℝ) : ℝ := ((c52_0 f l x s v)*(b16 f l x s v))


def c53_1 (f l x s v : ℝ) : ℝ := ((c52_1 f l x s v)*(b16 f l x s v))


def c53_2 (f l x s v : ℝ) : ℝ := ((c52_2 f l x s v)*(b16 f l x s v))


def c53_3 (f l x s v : ℝ) : ℝ := ((c52_3 f l x s v)*(b16 f l x s v))


def c53_4 (f l x s v : ℝ) : ℝ := ((c52_4 f l x s v)*(b16 f l x s v))


def c53_5 (f l x s v : ℝ) : ℝ := ((c52_5 f l x s v)*(b16 f l x s v))


def c53_6 (f l x s v : ℝ) : ℝ := ((c52_6 f l x s v)*(b16 f l x s v))


def c53_7 (f l x s v : ℝ) : ℝ := ((c52_7 f l x s v)*(b16 f l x s v))


def p53 (a E f l x y z s v : ℝ) : ℝ := (c53_0 f l x s v)*(1) + (c53_1 f l x s v)*(y) + (c53_2 f l x s v)*(E) + (c53_3 f l x s v)*(E*y) + (c53_4 f l x s v)*(a) + (c53_5 f l x s v)*(a*y) + (c53_6 f l x s v)*(a*E) + (c53_7 f l x s v)*(a*E*y)


def n54 (a E f l x y z s v : ℝ) : ℝ := (n53 a E f l x y z s v) * (b11 f l x s v)


def c54_0 (f l x s v : ℝ) : ℝ := ((c53_0 f l x s v)*(b11 f l x s v))


def c54_1 (f l x s v : ℝ) : ℝ := ((c53_1 f l x s v)*(b11 f l x s v))


def c54_2 (f l x s v : ℝ) : ℝ := ((c53_2 f l x s v)*(b11 f l x s v))


def c54_3 (f l x s v : ℝ) : ℝ := ((c53_3 f l x s v)*(b11 f l x s v))


def c54_4 (f l x s v : ℝ) : ℝ := ((c53_4 f l x s v)*(b11 f l x s v))


def c54_5 (f l x s v : ℝ) : ℝ := ((c53_5 f l x s v)*(b11 f l x s v))


def c54_6 (f l x s v : ℝ) : ℝ := ((c53_6 f l x s v)*(b11 f l x s v))


def c54_7 (f l x s v : ℝ) : ℝ := ((c53_7 f l x s v)*(b11 f l x s v))


def p54 (a E f l x y z s v : ℝ) : ℝ := (c54_0 f l x s v)*(1) + (c54_1 f l x s v)*(y) + (c54_2 f l x s v)*(E) + (c54_3 f l x s v)*(E*y) + (c54_4 f l x s v)*(a) + (c54_5 f l x s v)*(a*y) + (c54_6 f l x s v)*(a*E) + (c54_7 f l x s v)*(a*E*y)


def n55 (a E f l x y z s v : ℝ) : ℝ := (n32 a E f l x y z s v) * (b4 f l x s v)


def c55_0 (f l x s v : ℝ) : ℝ := ((c32_0 f l x s v)*(b4 f l x s v))


def c55_1 (f l x s v : ℝ) : ℝ := ((c32_1 f l x s v)*(b4 f l x s v))


def c55_2 (f l x s v : ℝ) : ℝ := ((c32_2 f l x s v)*(b4 f l x s v))


def c55_3 (f l x s v : ℝ) : ℝ := ((c32_3 f l x s v)*(b4 f l x s v))


def c55_4 (f l x s v : ℝ) : ℝ := ((c32_4 f l x s v)*(b4 f l x s v))


def c55_5 (f l x s v : ℝ) : ℝ := ((c32_5 f l x s v)*(b4 f l x s v))


def c55_6 (f l x s v : ℝ) : ℝ := ((c32_6 f l x s v)*(b4 f l x s v))


def c55_7 (f l x s v : ℝ) : ℝ := ((c32_7 f l x s v)*(b4 f l x s v))


def c55_8 (f l x s v : ℝ) : ℝ := ((c32_8 f l x s v)*(b4 f l x s v))


def c55_9 (f l x s v : ℝ) : ℝ := ((c32_9 f l x s v)*(b4 f l x s v))


def p55 (a E f l x y z s v : ℝ) : ℝ := (c55_0 f l x s v)*(1) + (c55_1 f l x s v)*(y) + (c55_2 f l x s v)*(E) + (c55_3 f l x s v)*(E*y) + (c55_4 f l x s v)*(z) + (c55_5 f l x s v)*(z*y) + (c55_6 f l x s v)*(a) + (c55_7 f l x s v)*(a*y) + (c55_8 f l x s v)*(a*E) + (c55_9 f l x s v)*(a*E*y)


def n56 (a E f l x y z s v : ℝ) : ℝ := (n55 a E f l x y z s v) * (b3 f l x s v)


def c56_0 (f l x s v : ℝ) : ℝ := ((c55_0 f l x s v)*(b3 f l x s v))


def c56_1 (f l x s v : ℝ) : ℝ := ((c55_1 f l x s v)*(b3 f l x s v))


def c56_2 (f l x s v : ℝ) : ℝ := ((c55_2 f l x s v)*(b3 f l x s v))


def c56_3 (f l x s v : ℝ) : ℝ := ((c55_3 f l x s v)*(b3 f l x s v))


def c56_4 (f l x s v : ℝ) : ℝ := ((c55_4 f l x s v)*(b3 f l x s v))


def c56_5 (f l x s v : ℝ) : ℝ := ((c55_5 f l x s v)*(b3 f l x s v))


def c56_6 (f l x s v : ℝ) : ℝ := ((c55_6 f l x s v)*(b3 f l x s v))


def c56_7 (f l x s v : ℝ) : ℝ := ((c55_7 f l x s v)*(b3 f l x s v))


def c56_8 (f l x s v : ℝ) : ℝ := ((c55_8 f l x s v)*(b3 f l x s v))


def c56_9 (f l x s v : ℝ) : ℝ := ((c55_9 f l x s v)*(b3 f l x s v))


def p56 (a E f l x y z s v : ℝ) : ℝ := (c56_0 f l x s v)*(1) + (c56_1 f l x s v)*(y) + (c56_2 f l x s v)*(E) + (c56_3 f l x s v)*(E*y) + (c56_4 f l x s v)*(z) + (c56_5 f l x s v)*(z*y) + (c56_6 f l x s v)*(a) + (c56_7 f l x s v)*(a*y) + (c56_8 f l x s v)*(a*E) + (c56_9 f l x s v)*(a*E*y)


def n57 (a E f l x y z s v : ℝ) : ℝ := (n56 a E f l x y z s v) * (b2 f l x s v)


def c57_0 (f l x s v : ℝ) : ℝ := ((c56_0 f l x s v)*(b2 f l x s v))


def c57_1 (f l x s v : ℝ) : ℝ := ((c56_1 f l x s v)*(b2 f l x s v))


def c57_2 (f l x s v : ℝ) : ℝ := ((c56_2 f l x s v)*(b2 f l x s v))


def c57_3 (f l x s v : ℝ) : ℝ := ((c56_3 f l x s v)*(b2 f l x s v))


def c57_4 (f l x s v : ℝ) : ℝ := ((c56_4 f l x s v)*(b2 f l x s v))


def c57_5 (f l x s v : ℝ) : ℝ := ((c56_5 f l x s v)*(b2 f l x s v))


def c57_6 (f l x s v : ℝ) : ℝ := ((c56_6 f l x s v)*(b2 f l x s v))


def c57_7 (f l x s v : ℝ) : ℝ := ((c56_7 f l x s v)*(b2 f l x s v))


def c57_8 (f l x s v : ℝ) : ℝ := ((c56_8 f l x s v)*(b2 f l x s v))


def c57_9 (f l x s v : ℝ) : ℝ := ((c56_9 f l x s v)*(b2 f l x s v))


def p57 (a E f l x y z s v : ℝ) : ℝ := (c57_0 f l x s v)*(1) + (c57_1 f l x s v)*(y) + (c57_2 f l x s v)*(E) + (c57_3 f l x s v)*(E*y) + (c57_4 f l x s v)*(z) + (c57_5 f l x s v)*(z*y) + (c57_6 f l x s v)*(a) + (c57_7 f l x s v)*(a*y) + (c57_8 f l x s v)*(a*E) + (c57_9 f l x s v)*(a*E*y)


def n58 (a E f l x y z s v : ℝ) : ℝ := (n57 a E f l x y z s v) * (b11 f l x s v)


def c58_0 (f l x s v : ℝ) : ℝ := ((c57_0 f l x s v)*(b11 f l x s v))


def c58_1 (f l x s v : ℝ) : ℝ := ((c57_1 f l x s v)*(b11 f l x s v))


def c58_2 (f l x s v : ℝ) : ℝ := ((c57_2 f l x s v)*(b11 f l x s v))


def c58_3 (f l x s v : ℝ) : ℝ := ((c57_3 f l x s v)*(b11 f l x s v))


def c58_4 (f l x s v : ℝ) : ℝ := ((c57_4 f l x s v)*(b11 f l x s v))


def c58_5 (f l x s v : ℝ) : ℝ := ((c57_5 f l x s v)*(b11 f l x s v))


def c58_6 (f l x s v : ℝ) : ℝ := ((c57_6 f l x s v)*(b11 f l x s v))


def c58_7 (f l x s v : ℝ) : ℝ := ((c57_7 f l x s v)*(b11 f l x s v))


def c58_8 (f l x s v : ℝ) : ℝ := ((c57_8 f l x s v)*(b11 f l x s v))


def c58_9 (f l x s v : ℝ) : ℝ := ((c57_9 f l x s v)*(b11 f l x s v))


def p58 (a E f l x y z s v : ℝ) : ℝ := (c58_0 f l x s v)*(1) + (c58_1 f l x s v)*(y) + (c58_2 f l x s v)*(E) + (c58_3 f l x s v)*(E*y) + (c58_4 f l x s v)*(z) + (c58_5 f l x s v)*(z*y) + (c58_6 f l x s v)*(a) + (c58_7 f l x s v)*(a*y) + (c58_8 f l x s v)*(a*E) + (c58_9 f l x s v)*(a*E*y)


def n59 (a E f l x y z s v : ℝ) : ℝ := (n54 a E f l x y z s v) + (n58 a E f l x y z s v)


def c59_0 (f l x s v : ℝ) : ℝ := (c54_0 f l x s v) + (c58_0 f l x s v)


def c59_1 (f l x s v : ℝ) : ℝ := (c54_1 f l x s v) + (c58_1 f l x s v)


def c59_2 (f l x s v : ℝ) : ℝ := (c54_2 f l x s v) + (c58_2 f l x s v)


def c59_3 (f l x s v : ℝ) : ℝ := (c54_3 f l x s v) + (c58_3 f l x s v)


def c59_4 (f l x s v : ℝ) : ℝ := (c58_4 f l x s v)


def c59_5 (f l x s v : ℝ) : ℝ := (c58_5 f l x s v)


def c59_6 (f l x s v : ℝ) : ℝ := (c54_4 f l x s v) + (c58_6 f l x s v)


def c59_7 (f l x s v : ℝ) : ℝ := (c54_5 f l x s v) + (c58_7 f l x s v)


def c59_8 (f l x s v : ℝ) : ℝ := (c54_6 f l x s v) + (c58_8 f l x s v)


def c59_9 (f l x s v : ℝ) : ℝ := (c54_7 f l x s v) + (c58_9 f l x s v)


def p59 (a E f l x y z s v : ℝ) : ℝ := (c59_0 f l x s v)*(1) + (c59_1 f l x s v)*(y) + (c59_2 f l x s v)*(E) + (c59_3 f l x s v)*(E*y) + (c59_4 f l x s v)*(z) + (c59_5 f l x s v)*(z*y) + (c59_6 f l x s v)*(a) + (c59_7 f l x s v)*(a*y) + (c59_8 f l x s v)*(a*E) + (c59_9 f l x s v)*(a*E*y)


def n60 (a E f l x y z s v : ℝ) : ℝ := (n32 a E f l x y z s v) * (b16 f l x s v)


def c60_0 (f l x s v : ℝ) : ℝ := ((c32_0 f l x s v)*(b16 f l x s v))


def c60_1 (f l x s v : ℝ) : ℝ := ((c32_1 f l x s v)*(b16 f l x s v))


def c60_2 (f l x s v : ℝ) : ℝ := ((c32_2 f l x s v)*(b16 f l x s v))


def c60_3 (f l x s v : ℝ) : ℝ := ((c32_3 f l x s v)*(b16 f l x s v))


def c60_4 (f l x s v : ℝ) : ℝ := ((c32_4 f l x s v)*(b16 f l x s v))


def c60_5 (f l x s v : ℝ) : ℝ := ((c32_5 f l x s v)*(b16 f l x s v))


def c60_6 (f l x s v : ℝ) : ℝ := ((c32_6 f l x s v)*(b16 f l x s v))


def c60_7 (f l x s v : ℝ) : ℝ := ((c32_7 f l x s v)*(b16 f l x s v))


def c60_8 (f l x s v : ℝ) : ℝ := ((c32_8 f l x s v)*(b16 f l x s v))


def c60_9 (f l x s v : ℝ) : ℝ := ((c32_9 f l x s v)*(b16 f l x s v))


def p60 (a E f l x y z s v : ℝ) : ℝ := (c60_0 f l x s v)*(1) + (c60_1 f l x s v)*(y) + (c60_2 f l x s v)*(E) + (c60_3 f l x s v)*(E*y) + (c60_4 f l x s v)*(z) + (c60_5 f l x s v)*(z*y) + (c60_6 f l x s v)*(a) + (c60_7 f l x s v)*(a*y) + (c60_8 f l x s v)*(a*E) + (c60_9 f l x s v)*(a*E*y)


def n61 (a E f l x y z s v : ℝ) : ℝ := (n60 a E f l x y z s v) * (n13 a E f l x y z s v)


def c61_0 (f l x s v : ℝ) : ℝ := ((c60_0 f l x s v)*(c13_0 f l x s v))


def c61_1 (f l x s v : ℝ) : ℝ := ((c60_0 f l x s v)*(c13_1 f l x s v)) + ((c60_1 f l x s v)*(c13_0 f l x s v))


def c61_2 (f l x s v : ℝ) : ℝ := ((c60_1 f l x s v)*(c13_1 f l x s v))


def c61_3 (f l x s v : ℝ) : ℝ := ((c60_2 f l x s v)*(c13_0 f l x s v))


def c61_4 (f l x s v : ℝ) : ℝ := ((c60_2 f l x s v)*(c13_1 f l x s v)) + ((c60_3 f l x s v)*(c13_0 f l x s v))


def c61_5 (f l x s v : ℝ) : ℝ := ((c60_3 f l x s v)*(c13_1 f l x s v))


def c61_6 (f l x s v : ℝ) : ℝ := ((c60_4 f l x s v)*(c13_0 f l x s v))


def c61_7 (f l x s v : ℝ) : ℝ := ((c60_4 f l x s v)*(c13_1 f l x s v)) + ((c60_5 f l x s v)*(c13_0 f l x s v))


def c61_8 (f l x s v : ℝ) : ℝ := ((c60_5 f l x s v)*(c13_1 f l x s v))


def c61_9 (f l x s v : ℝ) : ℝ := ((c60_6 f l x s v)*(c13_0 f l x s v))


def c61_10 (f l x s v : ℝ) : ℝ := ((c60_6 f l x s v)*(c13_1 f l x s v)) + ((c60_7 f l x s v)*(c13_0 f l x s v))


def c61_11 (f l x s v : ℝ) : ℝ := ((c60_7 f l x s v)*(c13_1 f l x s v))


def c61_12 (f l x s v : ℝ) : ℝ := ((c60_8 f l x s v)*(c13_0 f l x s v))


def c61_13 (f l x s v : ℝ) : ℝ := ((c60_8 f l x s v)*(c13_1 f l x s v)) + ((c60_9 f l x s v)*(c13_0 f l x s v))


def c61_14 (f l x s v : ℝ) : ℝ := ((c60_9 f l x s v)*(c13_1 f l x s v))


def p61 (a E f l x y z s v : ℝ) : ℝ := (c61_0 f l x s v)*(1) + (c61_1 f l x s v)*(y) + (c61_2 f l x s v)*(y^2) + (c61_3 f l x s v)*(E) + (c61_4 f l x s v)*(E*y) + (c61_5 f l x s v)*(E*y^2) + (c61_6 f l x s v)*(z) + (c61_7 f l x s v)*(z*y) + (c61_8 f l x s v)*(z*y^2) + (c61_9 f l x s v)*(a) + (c61_10 f l x s v)*(a*y) + (c61_11 f l x s v)*(a*y^2) + (c61_12 f l x s v)*(a*E) + (c61_13 f l x s v)*(a*E*y) + (c61_14 f l x s v)*(a*E*y^2)


def n62 (a E f l x y z s v : ℝ) : ℝ := (-(n61 a E f l x y z s v))


def c62_0 (f l x s v : ℝ) : ℝ := (-(c61_0 f l x s v))


def c62_1 (f l x s v : ℝ) : ℝ := (-(c61_1 f l x s v))


def c62_2 (f l x s v : ℝ) : ℝ := (-(c61_2 f l x s v))


def c62_3 (f l x s v : ℝ) : ℝ := (-(c61_3 f l x s v))


def c62_4 (f l x s v : ℝ) : ℝ := (-(c61_4 f l x s v))


def c62_5 (f l x s v : ℝ) : ℝ := (-(c61_5 f l x s v))


def c62_6 (f l x s v : ℝ) : ℝ := (-(c61_6 f l x s v))


def c62_7 (f l x s v : ℝ) : ℝ := (-(c61_7 f l x s v))


def c62_8 (f l x s v : ℝ) : ℝ := (-(c61_8 f l x s v))


def c62_9 (f l x s v : ℝ) : ℝ := (-(c61_9 f l x s v))


def c62_10 (f l x s v : ℝ) : ℝ := (-(c61_10 f l x s v))


def c62_11 (f l x s v : ℝ) : ℝ := (-(c61_11 f l x s v))


def c62_12 (f l x s v : ℝ) : ℝ := (-(c61_12 f l x s v))


def c62_13 (f l x s v : ℝ) : ℝ := (-(c61_13 f l x s v))


def c62_14 (f l x s v : ℝ) : ℝ := (-(c61_14 f l x s v))


def p62 (a E f l x y z s v : ℝ) : ℝ := (c62_0 f l x s v)*(1) + (c62_1 f l x s v)*(y) + (c62_2 f l x s v)*(y^2) + (c62_3 f l x s v)*(E) + (c62_4 f l x s v)*(E*y) + (c62_5 f l x s v)*(E*y^2) + (c62_6 f l x s v)*(z) + (c62_7 f l x s v)*(z*y) + (c62_8 f l x s v)*(z*y^2) + (c62_9 f l x s v)*(a) + (c62_10 f l x s v)*(a*y) + (c62_11 f l x s v)*(a*y^2) + (c62_12 f l x s v)*(a*E) + (c62_13 f l x s v)*(a*E*y) + (c62_14 f l x s v)*(a*E*y^2)


def n63 (a E f l x y z s v : ℝ) : ℝ := (n59 a E f l x y z s v) + (n62 a E f l x y z s v)


def c63_0 (f l x s v : ℝ) : ℝ := (c59_0 f l x s v) + (c62_0 f l x s v)


def c63_1 (f l x s v : ℝ) : ℝ := (c59_1 f l x s v) + (c62_1 f l x s v)


def c63_2 (f l x s v : ℝ) : ℝ := (c62_2 f l x s v)


def c63_3 (f l x s v : ℝ) : ℝ := (c59_2 f l x s v) + (c62_3 f l x s v)


def c63_4 (f l x s v : ℝ) : ℝ := (c59_3 f l x s v) + (c62_4 f l x s v)


def c63_5 (f l x s v : ℝ) : ℝ := (c62_5 f l x s v)


def c63_6 (f l x s v : ℝ) : ℝ := (c59_4 f l x s v) + (c62_6 f l x s v)


def c63_7 (f l x s v : ℝ) : ℝ := (c59_5 f l x s v) + (c62_7 f l x s v)


def c63_8 (f l x s v : ℝ) : ℝ := (c62_8 f l x s v)


def c63_9 (f l x s v : ℝ) : ℝ := (c59_6 f l x s v) + (c62_9 f l x s v)


def c63_10 (f l x s v : ℝ) : ℝ := (c59_7 f l x s v) + (c62_10 f l x s v)


def c63_11 (f l x s v : ℝ) : ℝ := (c62_11 f l x s v)


def c63_12 (f l x s v : ℝ) : ℝ := (c59_8 f l x s v) + (c62_12 f l x s v)


def c63_13 (f l x s v : ℝ) : ℝ := (c59_9 f l x s v) + (c62_13 f l x s v)


def c63_14 (f l x s v : ℝ) : ℝ := (c62_14 f l x s v)


def p63 (a E f l x y z s v : ℝ) : ℝ := (c63_0 f l x s v)*(1) + (c63_1 f l x s v)*(y) + (c63_2 f l x s v)*(y^2) + (c63_3 f l x s v)*(E) + (c63_4 f l x s v)*(E*y) + (c63_5 f l x s v)*(E*y^2) + (c63_6 f l x s v)*(z) + (c63_7 f l x s v)*(z*y) + (c63_8 f l x s v)*(z*y^2) + (c63_9 f l x s v)*(a) + (c63_10 f l x s v)*(a*y) + (c63_11 f l x s v)*(a*y^2) + (c63_12 f l x s v)*(a*E) + (c63_13 f l x s v)*(a*E*y) + (c63_14 f l x s v)*(a*E*y^2)


def b64 (f l x s v : ℝ) : ℝ := (b4 f l x s v) * (b11 f l x s v)


def n65 (a E f l x y z s v : ℝ) : ℝ := (b11 f l x s v) * (n13 a E f l x y z s v)


def c65_0 (f l x s v : ℝ) : ℝ := ((b11 f l x s v)*(c13_0 f l x s v))


def c65_1 (f l x s v : ℝ) : ℝ := ((b11 f l x s v)*(c13_1 f l x s v))


def p65 (a E f l x y z s v : ℝ) : ℝ := (c65_0 f l x s v)*(1) + (c65_1 f l x s v)*(y)


def n66 (a E f l x y z s v : ℝ) : ℝ := (n65 a E f l x y z s v) + (n48 a E f l x y z s v)


def c66_0 (f l x s v : ℝ) : ℝ := (c65_0 f l x s v) + (c48_0 f l x s v)


def c66_1 (f l x s v : ℝ) : ℝ := (c65_1 f l x s v) + (c48_1 f l x s v)


def p66 (a E f l x y z s v : ℝ) : ℝ := (c66_0 f l x s v)*(1) + (c66_1 f l x s v)*(y)


def n67 (a E f l x y z s v : ℝ) : ℝ := (b64 f l x s v) * (n66 a E f l x y z s v)


def c67_0 (f l x s v : ℝ) : ℝ := ((b64 f l x s v)*(c66_0 f l x s v))


def c67_1 (f l x s v : ℝ) : ℝ := ((b64 f l x s v)*(c66_1 f l x s v))


def p67 (a E f l x y z s v : ℝ) : ℝ := (c67_0 f l x s v)*(1) + (c67_1 f l x s v)*(y)


def n68 (a E f l x y z s v : ℝ) : ℝ := (b16 f l x s v) * (n13 a E f l x y z s v)


def c68_0 (f l x s v : ℝ) : ℝ := ((b16 f l x s v)*(c13_0 f l x s v))


def c68_1 (f l x s v : ℝ) : ℝ := ((b16 f l x s v)*(c13_1 f l x s v))


def p68 (a E f l x y z s v : ℝ) : ℝ := (c68_0 f l x s v)*(1) + (c68_1 f l x s v)*(y)


def n69 (a E f l x y z s v : ℝ) : ℝ := (n10 a E f l x y z s v) * (b11 f l x s v)


def c69_0 (f l x s v : ℝ) : ℝ := ((c10_0 f l x s v)*(b11 f l x s v))


def c69_1 (f l x s v : ℝ) : ℝ := ((c10_1 f l x s v)*(b11 f l x s v))


def p69 (a E f l x y z s v : ℝ) : ℝ := (c69_0 f l x s v)*(1) + (c69_1 f l x s v)*(E)


def n70 (a E f l x y z s v : ℝ) : ℝ := (n69 a E f l x y z s v) * (n13 a E f l x y z s v)


def c70_0 (f l x s v : ℝ) : ℝ := ((c69_0 f l x s v)*(c13_0 f l x s v))


def c70_1 (f l x s v : ℝ) : ℝ := ((c69_0 f l x s v)*(c13_1 f l x s v))


def c70_2 (f l x s v : ℝ) : ℝ := ((c69_1 f l x s v)*(c13_0 f l x s v))


def c70_3 (f l x s v : ℝ) : ℝ := ((c69_1 f l x s v)*(c13_1 f l x s v))


def p70 (a E f l x y z s v : ℝ) : ℝ := (c70_0 f l x s v)*(1) + (c70_1 f l x s v)*(y) + (c70_2 f l x s v)*(E) + (c70_3 f l x s v)*(E*y)


def n71 (a E f l x y z s v : ℝ) : ℝ := (n70 a E f l x y z s v) + (n19 a E f l x y z s v)


def c71_0 (f l x s v : ℝ) : ℝ := (c70_0 f l x s v) + (c19_0 f l x s v)


def c71_1 (f l x s v : ℝ) : ℝ := (c70_1 f l x s v) + (c19_1 f l x s v)


def c71_2 (f l x s v : ℝ) : ℝ := (c70_2 f l x s v)


def c71_3 (f l x s v : ℝ) : ℝ := (c70_3 f l x s v)


def p71 (a E f l x y z s v : ℝ) : ℝ := (c71_0 f l x s v)*(1) + (c71_1 f l x s v)*(y) + (c71_2 f l x s v)*(E) + (c71_3 f l x s v)*(E*y)


def n72 (a E f l x y z s v : ℝ) : ℝ := (n68 a E f l x y z s v) * (n71 a E f l x y z s v)


def c72_0 (f l x s v : ℝ) : ℝ := ((c68_0 f l x s v)*(c71_0 f l x s v))


def c72_1 (f l x s v : ℝ) : ℝ := ((c68_0 f l x s v)*(c71_1 f l x s v)) + ((c68_1 f l x s v)*(c71_0 f l x s v))


def c72_2 (f l x s v : ℝ) : ℝ := ((c68_1 f l x s v)*(c71_1 f l x s v))


def c72_3 (f l x s v : ℝ) : ℝ := ((c68_0 f l x s v)*(c71_2 f l x s v))


def c72_4 (f l x s v : ℝ) : ℝ := ((c68_0 f l x s v)*(c71_3 f l x s v)) + ((c68_1 f l x s v)*(c71_2 f l x s v))


def c72_5 (f l x s v : ℝ) : ℝ := ((c68_1 f l x s v)*(c71_3 f l x s v))


def p72 (a E f l x y z s v : ℝ) : ℝ := (c72_0 f l x s v)*(1) + (c72_1 f l x s v)*(y) + (c72_2 f l x s v)*(y^2) + (c72_3 f l x s v)*(E) + (c72_4 f l x s v)*(E*y) + (c72_5 f l x s v)*(E*y^2)


def n73 (a E f l x y z s v : ℝ) : ℝ := (n67 a E f l x y z s v) + (n72 a E f l x y z s v)


def c73_0 (f l x s v : ℝ) : ℝ := (c67_0 f l x s v) + (c72_0 f l x s v)


def c73_1 (f l x s v : ℝ) : ℝ := (c67_1 f l x s v) + (c72_1 f l x s v)


def c73_2 (f l x s v : ℝ) : ℝ := (c72_2 f l x s v)


def c73_3 (f l x s v : ℝ) : ℝ := (c72_3 f l x s v)


def c73_4 (f l x s v : ℝ) : ℝ := (c72_4 f l x s v)


def c73_5 (f l x s v : ℝ) : ℝ := (c72_5 f l x s v)


def p73 (a E f l x y z s v : ℝ) : ℝ := (c73_0 f l x s v)*(1) + (c73_1 f l x s v)*(y) + (c73_2 f l x s v)*(y^2) + (c73_3 f l x s v)*(E) + (c73_4 f l x s v)*(E*y) + (c73_5 f l x s v)*(E*y^2)


def n74 (a E f l x y z s v : ℝ) : ℝ := (n5 a E f l x y z s v) * (n49 a E f l x y z s v)


def c74_0 (f l x s v : ℝ) : ℝ := ((c5_0 f l x s v)*(c49_0 f l x s v))


def c74_1 (f l x s v : ℝ) : ℝ := ((c5_0 f l x s v)*(c49_1 f l x s v))


def c74_2 (f l x s v : ℝ) : ℝ := ((c5_0 f l x s v)*(c49_2 f l x s v))


def c74_3 (f l x s v : ℝ) : ℝ := ((c5_0 f l x s v)*(c49_3 f l x s v))


def p74 (a E f l x y z s v : ℝ) : ℝ := (c74_0 f l x s v)*(y) + (c74_1 f l x s v)*(y^2) + (c74_2 f l x s v)*(E*y) + (c74_3 f l x s v)*(E*y^2)


def n75 (a E f l x y z s v : ℝ) : ℝ := (n74 a E f l x y z s v) * (b11 f l x s v)


def c75_0 (f l x s v : ℝ) : ℝ := ((c74_0 f l x s v)*(b11 f l x s v))


def c75_1 (f l x s v : ℝ) : ℝ := ((c74_1 f l x s v)*(b11 f l x s v))


def c75_2 (f l x s v : ℝ) : ℝ := ((c74_2 f l x s v)*(b11 f l x s v))


def c75_3 (f l x s v : ℝ) : ℝ := ((c74_3 f l x s v)*(b11 f l x s v))


def p75 (a E f l x y z s v : ℝ) : ℝ := (c75_0 f l x s v)*(y) + (c75_1 f l x s v)*(y^2) + (c75_2 f l x s v)*(E*y) + (c75_3 f l x s v)*(E*y^2)


def n76 (a E f l x y z s v : ℝ) : ℝ := (n73 a E f l x y z s v) + (n75 a E f l x y z s v)


def c76_0 (f l x s v : ℝ) : ℝ := (c73_0 f l x s v)


def c76_1 (f l x s v : ℝ) : ℝ := (c73_1 f l x s v) + (c75_0 f l x s v)


def c76_2 (f l x s v : ℝ) : ℝ := (c73_2 f l x s v) + (c75_1 f l x s v)


def c76_3 (f l x s v : ℝ) : ℝ := (c73_3 f l x s v)


def c76_4 (f l x s v : ℝ) : ℝ := (c73_4 f l x s v) + (c75_2 f l x s v)


def c76_5 (f l x s v : ℝ) : ℝ := (c73_5 f l x s v) + (c75_3 f l x s v)


def p76 (a E f l x y z s v : ℝ) : ℝ := (c76_0 f l x s v)*(1) + (c76_1 f l x s v)*(y) + (c76_2 f l x s v)*(y^2) + (c76_3 f l x s v)*(E) + (c76_4 f l x s v)*(E*y) + (c76_5 f l x s v)*(E*y^2)


def n77 (a E f l x y z s v : ℝ) : ℝ := (n10 a E f l x y z s v) * (b16 f l x s v)


def c77_0 (f l x s v : ℝ) : ℝ := ((c10_0 f l x s v)*(b16 f l x s v))


def c77_1 (f l x s v : ℝ) : ℝ := ((c10_1 f l x s v)*(b16 f l x s v))


def p77 (a E f l x y z s v : ℝ) : ℝ := (c77_0 f l x s v)*(1) + (c77_1 f l x s v)*(E)


def n78 (a E f l x y z s v : ℝ) : ℝ := (n77 a E f l x y z s v) + (n32 a E f l x y z s v)


def c78_0 (f l x s v : ℝ) : ℝ := (c77_0 f l x s v) + (c32_0 f l x s v)


def c78_1 (f l x s v : ℝ) : ℝ := (c32_1 f l x s v)


def c78_2 (f l x s v : ℝ) : ℝ := (c77_1 f l x s v) + (c32_2 f l x s v)


def c78_3 (f l x s v : ℝ) : ℝ := (c32_3 f l x s v)


def c78_4 (f l x s v : ℝ) : ℝ := (c32_4 f l x s v)


def c78_5 (f l x s v : ℝ) : ℝ := (c32_5 f l x s v)


def c78_6 (f l x s v : ℝ) : ℝ := (c32_6 f l x s v)


def c78_7 (f l x s v : ℝ) : ℝ := (c32_7 f l x s v)


def c78_8 (f l x s v : ℝ) : ℝ := (c32_8 f l x s v)


def c78_9 (f l x s v : ℝ) : ℝ := (c32_9 f l x s v)


def p78 (a E f l x y z s v : ℝ) : ℝ := (c78_0 f l x s v)*(1) + (c78_1 f l x s v)*(y) + (c78_2 f l x s v)*(E) + (c78_3 f l x s v)*(E*y) + (c78_4 f l x s v)*(z) + (c78_5 f l x s v)*(z*y) + (c78_6 f l x s v)*(a) + (c78_7 f l x s v)*(a*y) + (c78_8 f l x s v)*(a*E) + (c78_9 f l x s v)*(a*E*y)


def n79 (a E f l x y z s v : ℝ) : ℝ := (n78 a E f l x y z s v) * (n43 a E f l x y z s v)


def c79_0 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_0 f l x s v))


def c79_1 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_1 f l x s v)) + ((c78_1 f l x s v)*(c43_0 f l x s v))


def c79_2 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_2 f l x s v)) + ((c78_1 f l x s v)*(c43_1 f l x s v))


def c79_3 (f l x s v : ℝ) : ℝ := ((c78_1 f l x s v)*(c43_2 f l x s v))


def c79_4 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_3 f l x s v)) + ((c78_2 f l x s v)*(c43_0 f l x s v))


def c79_5 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_4 f l x s v)) + ((c78_2 f l x s v)*(c43_1 f l x s v)) + ((c78_1 f l x s v)*(c43_3 f l x s v)) + ((c78_3 f l x s v)*(c43_0 f l x s v))


def c79_6 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_5 f l x s v)) + ((c78_2 f l x s v)*(c43_2 f l x s v)) + ((c78_1 f l x s v)*(c43_4 f l x s v)) + ((c78_3 f l x s v)*(c43_1 f l x s v))


def c79_7 (f l x s v : ℝ) : ℝ := ((c78_1 f l x s v)*(c43_5 f l x s v)) + ((c78_3 f l x s v)*(c43_2 f l x s v))


def c79_8 (f l x s v : ℝ) : ℝ := ((c78_2 f l x s v)*(c43_3 f l x s v))


def c79_9 (f l x s v : ℝ) : ℝ := ((c78_2 f l x s v)*(c43_4 f l x s v)) + ((c78_3 f l x s v)*(c43_3 f l x s v))


def c79_10 (f l x s v : ℝ) : ℝ := ((c78_2 f l x s v)*(c43_5 f l x s v)) + ((c78_3 f l x s v)*(c43_4 f l x s v))


def c79_11 (f l x s v : ℝ) : ℝ := ((c78_3 f l x s v)*(c43_5 f l x s v))


def c79_12 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_6 f l x s v)) + ((c78_4 f l x s v)*(c43_0 f l x s v))


def c79_13 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_7 f l x s v)) + ((c78_4 f l x s v)*(c43_1 f l x s v)) + ((c78_1 f l x s v)*(c43_6 f l x s v)) + ((c78_5 f l x s v)*(c43_0 f l x s v))


def c79_14 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_8 f l x s v)) + ((c78_4 f l x s v)*(c43_2 f l x s v)) + ((c78_1 f l x s v)*(c43_7 f l x s v)) + ((c78_5 f l x s v)*(c43_1 f l x s v))


def c79_15 (f l x s v : ℝ) : ℝ := ((c78_1 f l x s v)*(c43_8 f l x s v)) + ((c78_5 f l x s v)*(c43_2 f l x s v))


def c79_16 (f l x s v : ℝ) : ℝ := ((c78_2 f l x s v)*(c43_6 f l x s v)) + ((c78_4 f l x s v)*(c43_3 f l x s v))


def c79_17 (f l x s v : ℝ) : ℝ := ((c78_2 f l x s v)*(c43_7 f l x s v)) + ((c78_4 f l x s v)*(c43_4 f l x s v)) + ((c78_3 f l x s v)*(c43_6 f l x s v)) + ((c78_5 f l x s v)*(c43_3 f l x s v))


def c79_18 (f l x s v : ℝ) : ℝ := ((c78_2 f l x s v)*(c43_8 f l x s v)) + ((c78_4 f l x s v)*(c43_5 f l x s v)) + ((c78_3 f l x s v)*(c43_7 f l x s v)) + ((c78_5 f l x s v)*(c43_4 f l x s v))


def c79_19 (f l x s v : ℝ) : ℝ := ((c78_3 f l x s v)*(c43_8 f l x s v)) + ((c78_5 f l x s v)*(c43_5 f l x s v))


def c79_20 (f l x s v : ℝ) : ℝ := ((c78_4 f l x s v)*(c43_6 f l x s v))


def c79_21 (f l x s v : ℝ) : ℝ := ((c78_4 f l x s v)*(c43_7 f l x s v)) + ((c78_5 f l x s v)*(c43_6 f l x s v))


def c79_22 (f l x s v : ℝ) : ℝ := ((c78_4 f l x s v)*(c43_8 f l x s v)) + ((c78_5 f l x s v)*(c43_7 f l x s v))


def c79_23 (f l x s v : ℝ) : ℝ := ((c78_5 f l x s v)*(c43_8 f l x s v))


def c79_24 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_9 f l x s v)) + ((c78_6 f l x s v)*(c43_0 f l x s v))


def c79_25 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_10 f l x s v)) + ((c78_6 f l x s v)*(c43_1 f l x s v)) + ((c78_7 f l x s v)*(c43_0 f l x s v)) + ((c78_1 f l x s v)*(c43_9 f l x s v))


def c79_26 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_11 f l x s v)) + ((c78_6 f l x s v)*(c43_2 f l x s v)) + ((c78_7 f l x s v)*(c43_1 f l x s v)) + ((c78_1 f l x s v)*(c43_10 f l x s v))


def c79_27 (f l x s v : ℝ) : ℝ := ((c78_7 f l x s v)*(c43_2 f l x s v)) + ((c78_1 f l x s v)*(c43_11 f l x s v))


def c79_28 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_12 f l x s v)) + ((c78_2 f l x s v)*(c43_9 f l x s v)) + ((c78_6 f l x s v)*(c43_3 f l x s v)) + ((c78_8 f l x s v)*(c43_0 f l x s v))


def c79_29 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_13 f l x s v)) + ((c78_2 f l x s v)*(c43_10 f l x s v)) + ((c78_6 f l x s v)*(c43_4 f l x s v)) + ((c78_8 f l x s v)*(c43_1 f l x s v)) + ((c78_7 f l x s v)*(c43_3 f l x s v)) + ((c78_1 f l x s v)*(c43_12 f l x s v)) + ((c78_9 f l x s v)*(c43_0 f l x s v)) + ((c78_3 f l x s v)*(c43_9 f l x s v))


def c79_30 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c43_14 f l x s v)) + ((c78_2 f l x s v)*(c43_11 f l x s v)) + ((c78_6 f l x s v)*(c43_5 f l x s v)) + ((c78_8 f l x s v)*(c43_2 f l x s v)) + ((c78_7 f l x s v)*(c43_4 f l x s v)) + ((c78_1 f l x s v)*(c43_13 f l x s v)) + ((c78_9 f l x s v)*(c43_1 f l x s v)) + ((c78_3 f l x s v)*(c43_10 f l x s v))


def c79_31 (f l x s v : ℝ) : ℝ := ((c78_7 f l x s v)*(c43_5 f l x s v)) + ((c78_1 f l x s v)*(c43_14 f l x s v)) + ((c78_9 f l x s v)*(c43_2 f l x s v)) + ((c78_3 f l x s v)*(c43_11 f l x s v))


def c79_32 (f l x s v : ℝ) : ℝ := ((c78_2 f l x s v)*(c43_12 f l x s v)) + ((c78_8 f l x s v)*(c43_3 f l x s v))


def c79_33 (f l x s v : ℝ) : ℝ := ((c78_2 f l x s v)*(c43_13 f l x s v)) + ((c78_8 f l x s v)*(c43_4 f l x s v)) + ((c78_9 f l x s v)*(c43_3 f l x s v)) + ((c78_3 f l x s v)*(c43_12 f l x s v))


def c79_34 (f l x s v : ℝ) : ℝ := ((c78_2 f l x s v)*(c43_14 f l x s v)) + ((c78_8 f l x s v)*(c43_5 f l x s v)) + ((c78_9 f l x s v)*(c43_4 f l x s v)) + ((c78_3 f l x s v)*(c43_13 f l x s v))


def c79_35 (f l x s v : ℝ) : ℝ := ((c78_9 f l x s v)*(c43_5 f l x s v)) + ((c78_3 f l x s v)*(c43_14 f l x s v))


def c79_36 (f l x s v : ℝ) : ℝ := ((c78_6 f l x s v)*(c43_6 f l x s v)) + ((c78_4 f l x s v)*(c43_9 f l x s v))


def c79_37 (f l x s v : ℝ) : ℝ := ((c78_6 f l x s v)*(c43_7 f l x s v)) + ((c78_4 f l x s v)*(c43_10 f l x s v)) + ((c78_7 f l x s v)*(c43_6 f l x s v)) + ((c78_5 f l x s v)*(c43_9 f l x s v))


def c79_38 (f l x s v : ℝ) : ℝ := ((c78_6 f l x s v)*(c43_8 f l x s v)) + ((c78_4 f l x s v)*(c43_11 f l x s v)) + ((c78_7 f l x s v)*(c43_7 f l x s v)) + ((c78_5 f l x s v)*(c43_10 f l x s v))


def c79_39 (f l x s v : ℝ) : ℝ := ((c78_7 f l x s v)*(c43_8 f l x s v)) + ((c78_5 f l x s v)*(c43_11 f l x s v))


def c79_40 (f l x s v : ℝ) : ℝ := ((c78_8 f l x s v)*(c43_6 f l x s v)) + ((c78_4 f l x s v)*(c43_12 f l x s v))


def c79_41 (f l x s v : ℝ) : ℝ := ((c78_8 f l x s v)*(c43_7 f l x s v)) + ((c78_4 f l x s v)*(c43_13 f l x s v)) + ((c78_9 f l x s v)*(c43_6 f l x s v)) + ((c78_5 f l x s v)*(c43_12 f l x s v))


def c79_42 (f l x s v : ℝ) : ℝ := ((c78_8 f l x s v)*(c43_8 f l x s v)) + ((c78_4 f l x s v)*(c43_14 f l x s v)) + ((c78_9 f l x s v)*(c43_7 f l x s v)) + ((c78_5 f l x s v)*(c43_13 f l x s v))


def c79_43 (f l x s v : ℝ) : ℝ := ((c78_9 f l x s v)*(c43_8 f l x s v)) + ((c78_5 f l x s v)*(c43_14 f l x s v))


def c79_44 (f l x s v : ℝ) : ℝ := ((c78_6 f l x s v)*(c43_9 f l x s v))


def c79_45 (f l x s v : ℝ) : ℝ := ((c78_6 f l x s v)*(c43_10 f l x s v)) + ((c78_7 f l x s v)*(c43_9 f l x s v))


def c79_46 (f l x s v : ℝ) : ℝ := ((c78_6 f l x s v)*(c43_11 f l x s v)) + ((c78_7 f l x s v)*(c43_10 f l x s v))


def c79_47 (f l x s v : ℝ) : ℝ := ((c78_7 f l x s v)*(c43_11 f l x s v))


def c79_48 (f l x s v : ℝ) : ℝ := ((c78_6 f l x s v)*(c43_12 f l x s v)) + ((c78_8 f l x s v)*(c43_9 f l x s v))


def c79_49 (f l x s v : ℝ) : ℝ := ((c78_6 f l x s v)*(c43_13 f l x s v)) + ((c78_8 f l x s v)*(c43_10 f l x s v)) + ((c78_7 f l x s v)*(c43_12 f l x s v)) + ((c78_9 f l x s v)*(c43_9 f l x s v))


def c79_50 (f l x s v : ℝ) : ℝ := ((c78_6 f l x s v)*(c43_14 f l x s v)) + ((c78_8 f l x s v)*(c43_11 f l x s v)) + ((c78_7 f l x s v)*(c43_13 f l x s v)) + ((c78_9 f l x s v)*(c43_10 f l x s v))


def c79_51 (f l x s v : ℝ) : ℝ := ((c78_7 f l x s v)*(c43_14 f l x s v)) + ((c78_9 f l x s v)*(c43_11 f l x s v))


def c79_52 (f l x s v : ℝ) : ℝ := ((c78_8 f l x s v)*(c43_12 f l x s v))


def c79_53 (f l x s v : ℝ) : ℝ := ((c78_8 f l x s v)*(c43_13 f l x s v)) + ((c78_9 f l x s v)*(c43_12 f l x s v))


def c79_54 (f l x s v : ℝ) : ℝ := ((c78_8 f l x s v)*(c43_14 f l x s v)) + ((c78_9 f l x s v)*(c43_13 f l x s v))


def c79_55 (f l x s v : ℝ) : ℝ := ((c78_9 f l x s v)*(c43_14 f l x s v))


def p79 (a E f l x y z s v : ℝ) : ℝ := (c79_0 f l x s v)*(1) + (c79_1 f l x s v)*(y) + (c79_2 f l x s v)*(y^2) + (c79_3 f l x s v)*(y^3) + (c79_4 f l x s v)*(E) + (c79_5 f l x s v)*(E*y) + (c79_6 f l x s v)*(E*y^2) + (c79_7 f l x s v)*(E*y^3) + (c79_8 f l x s v)*(E^2) + (c79_9 f l x s v)*(E^2*y) + (c79_10 f l x s v)*(E^2*y^2) + (c79_11 f l x s v)*(E^2*y^3) + (c79_12 f l x s v)*(z) + (c79_13 f l x s v)*(z*y) + (c79_14 f l x s v)*(z*y^2) + (c79_15 f l x s v)*(z*y^3) + (c79_16 f l x s v)*(z*E) + (c79_17 f l x s v)*(z*E*y) + (c79_18 f l x s v)*(z*E*y^2) + (c79_19 f l x s v)*(z*E*y^3) + (c79_20 f l x s v)*(z^2) + (c79_21 f l x s v)*(z^2*y) + (c79_22 f l x s v)*(z^2*y^2) + (c79_23 f l x s v)*(z^2*y^3) + (c79_24 f l x s v)*(a) + (c79_25 f l x s v)*(a*y) + (c79_26 f l x s v)*(a*y^2) + (c79_27 f l x s v)*(a*y^3) + (c79_28 f l x s v)*(a*E) + (c79_29 f l x s v)*(a*E*y) + (c79_30 f l x s v)*(a*E*y^2) + (c79_31 f l x s v)*(a*E*y^3) + (c79_32 f l x s v)*(a*E^2) + (c79_33 f l x s v)*(a*E^2*y) + (c79_34 f l x s v)*(a*E^2*y^2) + (c79_35 f l x s v)*(a*E^2*y^3) + (c79_36 f l x s v)*(a*z) + (c79_37 f l x s v)*(a*z*y) + (c79_38 f l x s v)*(a*z*y^2) + (c79_39 f l x s v)*(a*z*y^3) + (c79_40 f l x s v)*(a*z*E) + (c79_41 f l x s v)*(a*z*E*y) + (c79_42 f l x s v)*(a*z*E*y^2) + (c79_43 f l x s v)*(a*z*E*y^3) + (c79_44 f l x s v)*(a^2) + (c79_45 f l x s v)*(a^2*y) + (c79_46 f l x s v)*(a^2*y^2) + (c79_47 f l x s v)*(a^2*y^3) + (c79_48 f l x s v)*(a^2*E) + (c79_49 f l x s v)*(a^2*E*y) + (c79_50 f l x s v)*(a^2*E*y^2) + (c79_51 f l x s v)*(a^2*E*y^3) + (c79_52 f l x s v)*(a^2*E^2) + (c79_53 f l x s v)*(a^2*E^2*y) + (c79_54 f l x s v)*(a^2*E^2*y^2) + (c79_55 f l x s v)*(a^2*E^2*y^3)


def n80 (a E f l x y z s v : ℝ) : ℝ := (n79 a E f l x y z s v) * (n76 a E f l x y z s v)


def c80_0 (f l x s v : ℝ) : ℝ := ((c79_0 f l x s v)*(c76_0 f l x s v))


def c80_1 (f l x s v : ℝ) : ℝ := ((c79_0 f l x s v)*(c76_1 f l x s v)) + ((c79_1 f l x s v)*(c76_0 f l x s v))


def c80_2 (f l x s v : ℝ) : ℝ := ((c79_0 f l x s v)*(c76_2 f l x s v)) + ((c79_1 f l x s v)*(c76_1 f l x s v)) + ((c79_2 f l x s v)*(c76_0 f l x s v))


def c80_3 (f l x s v : ℝ) : ℝ := ((c79_1 f l x s v)*(c76_2 f l x s v)) + ((c79_2 f l x s v)*(c76_1 f l x s v)) + ((c79_3 f l x s v)*(c76_0 f l x s v))


def c80_4 (f l x s v : ℝ) : ℝ := ((c79_2 f l x s v)*(c76_2 f l x s v)) + ((c79_3 f l x s v)*(c76_1 f l x s v))


def c80_5 (f l x s v : ℝ) : ℝ := ((c79_3 f l x s v)*(c76_2 f l x s v))


def c80_6 (f l x s v : ℝ) : ℝ := ((c79_0 f l x s v)*(c76_3 f l x s v)) + ((c79_4 f l x s v)*(c76_0 f l x s v))


def c80_7 (f l x s v : ℝ) : ℝ := ((c79_0 f l x s v)*(c76_4 f l x s v)) + ((c79_4 f l x s v)*(c76_1 f l x s v)) + ((c79_1 f l x s v)*(c76_3 f l x s v)) + ((c79_5 f l x s v)*(c76_0 f l x s v))


def c80_8 (f l x s v : ℝ) : ℝ := ((c79_0 f l x s v)*(c76_5 f l x s v)) + ((c79_4 f l x s v)*(c76_2 f l x s v)) + ((c79_1 f l x s v)*(c76_4 f l x s v)) + ((c79_5 f l x s v)*(c76_1 f l x s v)) + ((c79_2 f l x s v)*(c76_3 f l x s v)) + ((c79_6 f l x s v)*(c76_0 f l x s v))


def c80_9 (f l x s v : ℝ) : ℝ := ((c79_1 f l x s v)*(c76_5 f l x s v)) + ((c79_5 f l x s v)*(c76_2 f l x s v)) + ((c79_2 f l x s v)*(c76_4 f l x s v)) + ((c79_6 f l x s v)*(c76_1 f l x s v)) + ((c79_3 f l x s v)*(c76_3 f l x s v)) + ((c79_7 f l x s v)*(c76_0 f l x s v))


def c80_10 (f l x s v : ℝ) : ℝ := ((c79_2 f l x s v)*(c76_5 f l x s v)) + ((c79_6 f l x s v)*(c76_2 f l x s v)) + ((c79_3 f l x s v)*(c76_4 f l x s v)) + ((c79_7 f l x s v)*(c76_1 f l x s v))


def c80_11 (f l x s v : ℝ) : ℝ := ((c79_3 f l x s v)*(c76_5 f l x s v)) + ((c79_7 f l x s v)*(c76_2 f l x s v))


def c80_12 (f l x s v : ℝ) : ℝ := ((c79_4 f l x s v)*(c76_3 f l x s v)) + ((c79_8 f l x s v)*(c76_0 f l x s v))


def c80_13 (f l x s v : ℝ) : ℝ := ((c79_4 f l x s v)*(c76_4 f l x s v)) + ((c79_5 f l x s v)*(c76_3 f l x s v)) + ((c79_8 f l x s v)*(c76_1 f l x s v)) + ((c79_9 f l x s v)*(c76_0 f l x s v))


def c80_14 (f l x s v : ℝ) : ℝ := ((c79_4 f l x s v)*(c76_5 f l x s v)) + ((c79_5 f l x s v)*(c76_4 f l x s v)) + ((c79_6 f l x s v)*(c76_3 f l x s v)) + ((c79_8 f l x s v)*(c76_2 f l x s v)) + ((c79_9 f l x s v)*(c76_1 f l x s v)) + ((c79_10 f l x s v)*(c76_0 f l x s v))


def c80_15 (f l x s v : ℝ) : ℝ := ((c79_5 f l x s v)*(c76_5 f l x s v)) + ((c79_6 f l x s v)*(c76_4 f l x s v)) + ((c79_9 f l x s v)*(c76_2 f l x s v)) + ((c79_10 f l x s v)*(c76_1 f l x s v)) + ((c79_7 f l x s v)*(c76_3 f l x s v)) + ((c79_11 f l x s v)*(c76_0 f l x s v))


def c80_16 (f l x s v : ℝ) : ℝ := ((c79_6 f l x s v)*(c76_5 f l x s v)) + ((c79_10 f l x s v)*(c76_2 f l x s v)) + ((c79_7 f l x s v)*(c76_4 f l x s v)) + ((c79_11 f l x s v)*(c76_1 f l x s v))


def c80_17 (f l x s v : ℝ) : ℝ := ((c79_7 f l x s v)*(c76_5 f l x s v)) + ((c79_11 f l x s v)*(c76_2 f l x s v))


def c80_18 (f l x s v : ℝ) : ℝ := ((c79_8 f l x s v)*(c76_3 f l x s v))


def c80_19 (f l x s v : ℝ) : ℝ := ((c79_8 f l x s v)*(c76_4 f l x s v)) + ((c79_9 f l x s v)*(c76_3 f l x s v))


def c80_20 (f l x s v : ℝ) : ℝ := ((c79_8 f l x s v)*(c76_5 f l x s v)) + ((c79_9 f l x s v)*(c76_4 f l x s v)) + ((c79_10 f l x s v)*(c76_3 f l x s v))


def c80_21 (f l x s v : ℝ) : ℝ := ((c79_9 f l x s v)*(c76_5 f l x s v)) + ((c79_10 f l x s v)*(c76_4 f l x s v)) + ((c79_11 f l x s v)*(c76_3 f l x s v))


def c80_22 (f l x s v : ℝ) : ℝ := ((c79_10 f l x s v)*(c76_5 f l x s v)) + ((c79_11 f l x s v)*(c76_4 f l x s v))


def c80_23 (f l x s v : ℝ) : ℝ := ((c79_11 f l x s v)*(c76_5 f l x s v))


def c80_24 (f l x s v : ℝ) : ℝ := ((c79_12 f l x s v)*(c76_0 f l x s v))


def c80_25 (f l x s v : ℝ) : ℝ := ((c79_12 f l x s v)*(c76_1 f l x s v)) + ((c79_13 f l x s v)*(c76_0 f l x s v))


def c80_26 (f l x s v : ℝ) : ℝ := ((c79_12 f l x s v)*(c76_2 f l x s v)) + ((c79_13 f l x s v)*(c76_1 f l x s v)) + ((c79_14 f l x s v)*(c76_0 f l x s v))


def c80_27 (f l x s v : ℝ) : ℝ := ((c79_13 f l x s v)*(c76_2 f l x s v)) + ((c79_14 f l x s v)*(c76_1 f l x s v)) + ((c79_15 f l x s v)*(c76_0 f l x s v))


def c80_28 (f l x s v : ℝ) : ℝ := ((c79_14 f l x s v)*(c76_2 f l x s v)) + ((c79_15 f l x s v)*(c76_1 f l x s v))


def c80_29 (f l x s v : ℝ) : ℝ := ((c79_15 f l x s v)*(c76_2 f l x s v))


def c80_30 (f l x s v : ℝ) : ℝ := ((c79_12 f l x s v)*(c76_3 f l x s v)) + ((c79_16 f l x s v)*(c76_0 f l x s v))


def c80_31 (f l x s v : ℝ) : ℝ := ((c79_12 f l x s v)*(c76_4 f l x s v)) + ((c79_13 f l x s v)*(c76_3 f l x s v)) + ((c79_16 f l x s v)*(c76_1 f l x s v)) + ((c79_17 f l x s v)*(c76_0 f l x s v))


def c80_32 (f l x s v : ℝ) : ℝ := ((c79_12 f l x s v)*(c76_5 f l x s v)) + ((c79_13 f l x s v)*(c76_4 f l x s v)) + ((c79_14 f l x s v)*(c76_3 f l x s v)) + ((c79_16 f l x s v)*(c76_2 f l x s v)) + ((c79_17 f l x s v)*(c76_1 f l x s v)) + ((c79_18 f l x s v)*(c76_0 f l x s v))


def c80_33 (f l x s v : ℝ) : ℝ := ((c79_13 f l x s v)*(c76_5 f l x s v)) + ((c79_14 f l x s v)*(c76_4 f l x s v)) + ((c79_17 f l x s v)*(c76_2 f l x s v)) + ((c79_18 f l x s v)*(c76_1 f l x s v)) + ((c79_15 f l x s v)*(c76_3 f l x s v)) + ((c79_19 f l x s v)*(c76_0 f l x s v))


def c80_34 (f l x s v : ℝ) : ℝ := ((c79_14 f l x s v)*(c76_5 f l x s v)) + ((c79_18 f l x s v)*(c76_2 f l x s v)) + ((c79_15 f l x s v)*(c76_4 f l x s v)) + ((c79_19 f l x s v)*(c76_1 f l x s v))


def c80_35 (f l x s v : ℝ) : ℝ := ((c79_15 f l x s v)*(c76_5 f l x s v)) + ((c79_19 f l x s v)*(c76_2 f l x s v))


def c80_36 (f l x s v : ℝ) : ℝ := ((c79_16 f l x s v)*(c76_3 f l x s v))


def c80_37 (f l x s v : ℝ) : ℝ := ((c79_16 f l x s v)*(c76_4 f l x s v)) + ((c79_17 f l x s v)*(c76_3 f l x s v))


def c80_38 (f l x s v : ℝ) : ℝ := ((c79_16 f l x s v)*(c76_5 f l x s v)) + ((c79_17 f l x s v)*(c76_4 f l x s v)) + ((c79_18 f l x s v)*(c76_3 f l x s v))


def c80_39 (f l x s v : ℝ) : ℝ := ((c79_17 f l x s v)*(c76_5 f l x s v)) + ((c79_18 f l x s v)*(c76_4 f l x s v)) + ((c79_19 f l x s v)*(c76_3 f l x s v))


def c80_40 (f l x s v : ℝ) : ℝ := ((c79_18 f l x s v)*(c76_5 f l x s v)) + ((c79_19 f l x s v)*(c76_4 f l x s v))


def c80_41 (f l x s v : ℝ) : ℝ := ((c79_19 f l x s v)*(c76_5 f l x s v))


def c80_42 (f l x s v : ℝ) : ℝ := ((c79_20 f l x s v)*(c76_0 f l x s v))


def c80_43 (f l x s v : ℝ) : ℝ := ((c79_20 f l x s v)*(c76_1 f l x s v)) + ((c79_21 f l x s v)*(c76_0 f l x s v))


def c80_44 (f l x s v : ℝ) : ℝ := ((c79_20 f l x s v)*(c76_2 f l x s v)) + ((c79_21 f l x s v)*(c76_1 f l x s v)) + ((c79_22 f l x s v)*(c76_0 f l x s v))


def c80_45 (f l x s v : ℝ) : ℝ := ((c79_21 f l x s v)*(c76_2 f l x s v)) + ((c79_22 f l x s v)*(c76_1 f l x s v)) + ((c79_23 f l x s v)*(c76_0 f l x s v))


def c80_46 (f l x s v : ℝ) : ℝ := ((c79_22 f l x s v)*(c76_2 f l x s v)) + ((c79_23 f l x s v)*(c76_1 f l x s v))


def c80_47 (f l x s v : ℝ) : ℝ := ((c79_23 f l x s v)*(c76_2 f l x s v))


def c80_48 (f l x s v : ℝ) : ℝ := ((c79_20 f l x s v)*(c76_3 f l x s v))


def c80_49 (f l x s v : ℝ) : ℝ := ((c79_20 f l x s v)*(c76_4 f l x s v)) + ((c79_21 f l x s v)*(c76_3 f l x s v))


def c80_50 (f l x s v : ℝ) : ℝ := ((c79_20 f l x s v)*(c76_5 f l x s v)) + ((c79_21 f l x s v)*(c76_4 f l x s v)) + ((c79_22 f l x s v)*(c76_3 f l x s v))


def c80_51 (f l x s v : ℝ) : ℝ := ((c79_21 f l x s v)*(c76_5 f l x s v)) + ((c79_22 f l x s v)*(c76_4 f l x s v)) + ((c79_23 f l x s v)*(c76_3 f l x s v))


def c80_52 (f l x s v : ℝ) : ℝ := ((c79_22 f l x s v)*(c76_5 f l x s v)) + ((c79_23 f l x s v)*(c76_4 f l x s v))


def c80_53 (f l x s v : ℝ) : ℝ := ((c79_23 f l x s v)*(c76_5 f l x s v))


def c80_54 (f l x s v : ℝ) : ℝ := ((c79_24 f l x s v)*(c76_0 f l x s v))


def c80_55 (f l x s v : ℝ) : ℝ := ((c79_24 f l x s v)*(c76_1 f l x s v)) + ((c79_25 f l x s v)*(c76_0 f l x s v))


def c80_56 (f l x s v : ℝ) : ℝ := ((c79_24 f l x s v)*(c76_2 f l x s v)) + ((c79_25 f l x s v)*(c76_1 f l x s v)) + ((c79_26 f l x s v)*(c76_0 f l x s v))


def c80_57 (f l x s v : ℝ) : ℝ := ((c79_25 f l x s v)*(c76_2 f l x s v)) + ((c79_26 f l x s v)*(c76_1 f l x s v)) + ((c79_27 f l x s v)*(c76_0 f l x s v))


def c80_58 (f l x s v : ℝ) : ℝ := ((c79_26 f l x s v)*(c76_2 f l x s v)) + ((c79_27 f l x s v)*(c76_1 f l x s v))


def c80_59 (f l x s v : ℝ) : ℝ := ((c79_27 f l x s v)*(c76_2 f l x s v))


def c80_60 (f l x s v : ℝ) : ℝ := ((c79_24 f l x s v)*(c76_3 f l x s v)) + ((c79_28 f l x s v)*(c76_0 f l x s v))


def c80_61 (f l x s v : ℝ) : ℝ := ((c79_24 f l x s v)*(c76_4 f l x s v)) + ((c79_28 f l x s v)*(c76_1 f l x s v)) + ((c79_25 f l x s v)*(c76_3 f l x s v)) + ((c79_29 f l x s v)*(c76_0 f l x s v))


def c80_62 (f l x s v : ℝ) : ℝ := ((c79_24 f l x s v)*(c76_5 f l x s v)) + ((c79_28 f l x s v)*(c76_2 f l x s v)) + ((c79_25 f l x s v)*(c76_4 f l x s v)) + ((c79_29 f l x s v)*(c76_1 f l x s v)) + ((c79_26 f l x s v)*(c76_3 f l x s v)) + ((c79_30 f l x s v)*(c76_0 f l x s v))


def c80_63 (f l x s v : ℝ) : ℝ := ((c79_25 f l x s v)*(c76_5 f l x s v)) + ((c79_29 f l x s v)*(c76_2 f l x s v)) + ((c79_26 f l x s v)*(c76_4 f l x s v)) + ((c79_30 f l x s v)*(c76_1 f l x s v)) + ((c79_27 f l x s v)*(c76_3 f l x s v)) + ((c79_31 f l x s v)*(c76_0 f l x s v))


def c80_64 (f l x s v : ℝ) : ℝ := ((c79_26 f l x s v)*(c76_5 f l x s v)) + ((c79_30 f l x s v)*(c76_2 f l x s v)) + ((c79_27 f l x s v)*(c76_4 f l x s v)) + ((c79_31 f l x s v)*(c76_1 f l x s v))


def c80_65 (f l x s v : ℝ) : ℝ := ((c79_27 f l x s v)*(c76_5 f l x s v)) + ((c79_31 f l x s v)*(c76_2 f l x s v))


def c80_66 (f l x s v : ℝ) : ℝ := ((c79_28 f l x s v)*(c76_3 f l x s v)) + ((c79_32 f l x s v)*(c76_0 f l x s v))


def c80_67 (f l x s v : ℝ) : ℝ := ((c79_28 f l x s v)*(c76_4 f l x s v)) + ((c79_29 f l x s v)*(c76_3 f l x s v)) + ((c79_32 f l x s v)*(c76_1 f l x s v)) + ((c79_33 f l x s v)*(c76_0 f l x s v))


def c80_68 (f l x s v : ℝ) : ℝ := ((c79_28 f l x s v)*(c76_5 f l x s v)) + ((c79_29 f l x s v)*(c76_4 f l x s v)) + ((c79_30 f l x s v)*(c76_3 f l x s v)) + ((c79_32 f l x s v)*(c76_2 f l x s v)) + ((c79_33 f l x s v)*(c76_1 f l x s v)) + ((c79_34 f l x s v)*(c76_0 f l x s v))


def c80_69 (f l x s v : ℝ) : ℝ := ((c79_29 f l x s v)*(c76_5 f l x s v)) + ((c79_30 f l x s v)*(c76_4 f l x s v)) + ((c79_33 f l x s v)*(c76_2 f l x s v)) + ((c79_34 f l x s v)*(c76_1 f l x s v)) + ((c79_31 f l x s v)*(c76_3 f l x s v)) + ((c79_35 f l x s v)*(c76_0 f l x s v))


def c80_70 (f l x s v : ℝ) : ℝ := ((c79_30 f l x s v)*(c76_5 f l x s v)) + ((c79_34 f l x s v)*(c76_2 f l x s v)) + ((c79_31 f l x s v)*(c76_4 f l x s v)) + ((c79_35 f l x s v)*(c76_1 f l x s v))


def c80_71 (f l x s v : ℝ) : ℝ := ((c79_31 f l x s v)*(c76_5 f l x s v)) + ((c79_35 f l x s v)*(c76_2 f l x s v))


def c80_72 (f l x s v : ℝ) : ℝ := ((c79_32 f l x s v)*(c76_3 f l x s v))


def c80_73 (f l x s v : ℝ) : ℝ := ((c79_32 f l x s v)*(c76_4 f l x s v)) + ((c79_33 f l x s v)*(c76_3 f l x s v))


def c80_74 (f l x s v : ℝ) : ℝ := ((c79_32 f l x s v)*(c76_5 f l x s v)) + ((c79_33 f l x s v)*(c76_4 f l x s v)) + ((c79_34 f l x s v)*(c76_3 f l x s v))


def c80_75 (f l x s v : ℝ) : ℝ := ((c79_33 f l x s v)*(c76_5 f l x s v)) + ((c79_34 f l x s v)*(c76_4 f l x s v)) + ((c79_35 f l x s v)*(c76_3 f l x s v))


def c80_76 (f l x s v : ℝ) : ℝ := ((c79_34 f l x s v)*(c76_5 f l x s v)) + ((c79_35 f l x s v)*(c76_4 f l x s v))


def c80_77 (f l x s v : ℝ) : ℝ := ((c79_35 f l x s v)*(c76_5 f l x s v))


def c80_78 (f l x s v : ℝ) : ℝ := ((c79_36 f l x s v)*(c76_0 f l x s v))


def c80_79 (f l x s v : ℝ) : ℝ := ((c79_36 f l x s v)*(c76_1 f l x s v)) + ((c79_37 f l x s v)*(c76_0 f l x s v))


def c80_80 (f l x s v : ℝ) : ℝ := ((c79_36 f l x s v)*(c76_2 f l x s v)) + ((c79_37 f l x s v)*(c76_1 f l x s v)) + ((c79_38 f l x s v)*(c76_0 f l x s v))


def c80_81 (f l x s v : ℝ) : ℝ := ((c79_37 f l x s v)*(c76_2 f l x s v)) + ((c79_38 f l x s v)*(c76_1 f l x s v)) + ((c79_39 f l x s v)*(c76_0 f l x s v))


def c80_82 (f l x s v : ℝ) : ℝ := ((c79_38 f l x s v)*(c76_2 f l x s v)) + ((c79_39 f l x s v)*(c76_1 f l x s v))


def c80_83 (f l x s v : ℝ) : ℝ := ((c79_39 f l x s v)*(c76_2 f l x s v))


def c80_84 (f l x s v : ℝ) : ℝ := ((c79_36 f l x s v)*(c76_3 f l x s v)) + ((c79_40 f l x s v)*(c76_0 f l x s v))


def c80_85 (f l x s v : ℝ) : ℝ := ((c79_36 f l x s v)*(c76_4 f l x s v)) + ((c79_37 f l x s v)*(c76_3 f l x s v)) + ((c79_40 f l x s v)*(c76_1 f l x s v)) + ((c79_41 f l x s v)*(c76_0 f l x s v))


def c80_86 (f l x s v : ℝ) : ℝ := ((c79_36 f l x s v)*(c76_5 f l x s v)) + ((c79_37 f l x s v)*(c76_4 f l x s v)) + ((c79_38 f l x s v)*(c76_3 f l x s v)) + ((c79_40 f l x s v)*(c76_2 f l x s v)) + ((c79_41 f l x s v)*(c76_1 f l x s v)) + ((c79_42 f l x s v)*(c76_0 f l x s v))


def c80_87 (f l x s v : ℝ) : ℝ := ((c79_37 f l x s v)*(c76_5 f l x s v)) + ((c79_38 f l x s v)*(c76_4 f l x s v)) + ((c79_41 f l x s v)*(c76_2 f l x s v)) + ((c79_42 f l x s v)*(c76_1 f l x s v)) + ((c79_39 f l x s v)*(c76_3 f l x s v)) + ((c79_43 f l x s v)*(c76_0 f l x s v))


def c80_88 (f l x s v : ℝ) : ℝ := ((c79_38 f l x s v)*(c76_5 f l x s v)) + ((c79_42 f l x s v)*(c76_2 f l x s v)) + ((c79_39 f l x s v)*(c76_4 f l x s v)) + ((c79_43 f l x s v)*(c76_1 f l x s v))


def c80_89 (f l x s v : ℝ) : ℝ := ((c79_39 f l x s v)*(c76_5 f l x s v)) + ((c79_43 f l x s v)*(c76_2 f l x s v))


def c80_90 (f l x s v : ℝ) : ℝ := ((c79_40 f l x s v)*(c76_3 f l x s v))


def c80_91 (f l x s v : ℝ) : ℝ := ((c79_40 f l x s v)*(c76_4 f l x s v)) + ((c79_41 f l x s v)*(c76_3 f l x s v))


def c80_92 (f l x s v : ℝ) : ℝ := ((c79_40 f l x s v)*(c76_5 f l x s v)) + ((c79_41 f l x s v)*(c76_4 f l x s v)) + ((c79_42 f l x s v)*(c76_3 f l x s v))


def c80_93 (f l x s v : ℝ) : ℝ := ((c79_41 f l x s v)*(c76_5 f l x s v)) + ((c79_42 f l x s v)*(c76_4 f l x s v)) + ((c79_43 f l x s v)*(c76_3 f l x s v))


def c80_94 (f l x s v : ℝ) : ℝ := ((c79_42 f l x s v)*(c76_5 f l x s v)) + ((c79_43 f l x s v)*(c76_4 f l x s v))


def c80_95 (f l x s v : ℝ) : ℝ := ((c79_43 f l x s v)*(c76_5 f l x s v))


def c80_96 (f l x s v : ℝ) : ℝ := ((c79_44 f l x s v)*(c76_0 f l x s v))


def c80_97 (f l x s v : ℝ) : ℝ := ((c79_44 f l x s v)*(c76_1 f l x s v)) + ((c79_45 f l x s v)*(c76_0 f l x s v))


def c80_98 (f l x s v : ℝ) : ℝ := ((c79_44 f l x s v)*(c76_2 f l x s v)) + ((c79_45 f l x s v)*(c76_1 f l x s v)) + ((c79_46 f l x s v)*(c76_0 f l x s v))


def c80_99 (f l x s v : ℝ) : ℝ := ((c79_45 f l x s v)*(c76_2 f l x s v)) + ((c79_46 f l x s v)*(c76_1 f l x s v)) + ((c79_47 f l x s v)*(c76_0 f l x s v))


def c80_100 (f l x s v : ℝ) : ℝ := ((c79_46 f l x s v)*(c76_2 f l x s v)) + ((c79_47 f l x s v)*(c76_1 f l x s v))


def c80_101 (f l x s v : ℝ) : ℝ := ((c79_47 f l x s v)*(c76_2 f l x s v))


def c80_102 (f l x s v : ℝ) : ℝ := ((c79_44 f l x s v)*(c76_3 f l x s v)) + ((c79_48 f l x s v)*(c76_0 f l x s v))


def c80_103 (f l x s v : ℝ) : ℝ := ((c79_44 f l x s v)*(c76_4 f l x s v)) + ((c79_48 f l x s v)*(c76_1 f l x s v)) + ((c79_45 f l x s v)*(c76_3 f l x s v)) + ((c79_49 f l x s v)*(c76_0 f l x s v))


def c80_104 (f l x s v : ℝ) : ℝ := ((c79_44 f l x s v)*(c76_5 f l x s v)) + ((c79_48 f l x s v)*(c76_2 f l x s v)) + ((c79_45 f l x s v)*(c76_4 f l x s v)) + ((c79_49 f l x s v)*(c76_1 f l x s v)) + ((c79_46 f l x s v)*(c76_3 f l x s v)) + ((c79_50 f l x s v)*(c76_0 f l x s v))


def c80_105 (f l x s v : ℝ) : ℝ := ((c79_45 f l x s v)*(c76_5 f l x s v)) + ((c79_49 f l x s v)*(c76_2 f l x s v)) + ((c79_46 f l x s v)*(c76_4 f l x s v)) + ((c79_50 f l x s v)*(c76_1 f l x s v)) + ((c79_47 f l x s v)*(c76_3 f l x s v)) + ((c79_51 f l x s v)*(c76_0 f l x s v))


def c80_106 (f l x s v : ℝ) : ℝ := ((c79_46 f l x s v)*(c76_5 f l x s v)) + ((c79_50 f l x s v)*(c76_2 f l x s v)) + ((c79_47 f l x s v)*(c76_4 f l x s v)) + ((c79_51 f l x s v)*(c76_1 f l x s v))


def c80_107 (f l x s v : ℝ) : ℝ := ((c79_47 f l x s v)*(c76_5 f l x s v)) + ((c79_51 f l x s v)*(c76_2 f l x s v))


def c80_108 (f l x s v : ℝ) : ℝ := ((c79_48 f l x s v)*(c76_3 f l x s v)) + ((c79_52 f l x s v)*(c76_0 f l x s v))


def c80_109 (f l x s v : ℝ) : ℝ := ((c79_48 f l x s v)*(c76_4 f l x s v)) + ((c79_49 f l x s v)*(c76_3 f l x s v)) + ((c79_52 f l x s v)*(c76_1 f l x s v)) + ((c79_53 f l x s v)*(c76_0 f l x s v))


def c80_110 (f l x s v : ℝ) : ℝ := ((c79_48 f l x s v)*(c76_5 f l x s v)) + ((c79_49 f l x s v)*(c76_4 f l x s v)) + ((c79_50 f l x s v)*(c76_3 f l x s v)) + ((c79_52 f l x s v)*(c76_2 f l x s v)) + ((c79_53 f l x s v)*(c76_1 f l x s v)) + ((c79_54 f l x s v)*(c76_0 f l x s v))


def c80_111 (f l x s v : ℝ) : ℝ := ((c79_49 f l x s v)*(c76_5 f l x s v)) + ((c79_50 f l x s v)*(c76_4 f l x s v)) + ((c79_53 f l x s v)*(c76_2 f l x s v)) + ((c79_54 f l x s v)*(c76_1 f l x s v)) + ((c79_51 f l x s v)*(c76_3 f l x s v)) + ((c79_55 f l x s v)*(c76_0 f l x s v))


def c80_112 (f l x s v : ℝ) : ℝ := ((c79_50 f l x s v)*(c76_5 f l x s v)) + ((c79_54 f l x s v)*(c76_2 f l x s v)) + ((c79_51 f l x s v)*(c76_4 f l x s v)) + ((c79_55 f l x s v)*(c76_1 f l x s v))


def c80_113 (f l x s v : ℝ) : ℝ := ((c79_51 f l x s v)*(c76_5 f l x s v)) + ((c79_55 f l x s v)*(c76_2 f l x s v))


def c80_114 (f l x s v : ℝ) : ℝ := ((c79_52 f l x s v)*(c76_3 f l x s v))


def c80_115 (f l x s v : ℝ) : ℝ := ((c79_52 f l x s v)*(c76_4 f l x s v)) + ((c79_53 f l x s v)*(c76_3 f l x s v))


def c80_116 (f l x s v : ℝ) : ℝ := ((c79_52 f l x s v)*(c76_5 f l x s v)) + ((c79_53 f l x s v)*(c76_4 f l x s v)) + ((c79_54 f l x s v)*(c76_3 f l x s v))


def c80_117 (f l x s v : ℝ) : ℝ := ((c79_53 f l x s v)*(c76_5 f l x s v)) + ((c79_54 f l x s v)*(c76_4 f l x s v)) + ((c79_55 f l x s v)*(c76_3 f l x s v))


def c80_118 (f l x s v : ℝ) : ℝ := ((c79_54 f l x s v)*(c76_5 f l x s v)) + ((c79_55 f l x s v)*(c76_4 f l x s v))


def c80_119 (f l x s v : ℝ) : ℝ := ((c79_55 f l x s v)*(c76_5 f l x s v))


def p80 (a E f l x y z s v : ℝ) : ℝ := (c80_0 f l x s v)*(1) + (c80_1 f l x s v)*(y) + (c80_2 f l x s v)*(y^2) + (c80_3 f l x s v)*(y^3) + (c80_4 f l x s v)*(y^4) + (c80_5 f l x s v)*(y^5) + (c80_6 f l x s v)*(E) + (c80_7 f l x s v)*(E*y) + (c80_8 f l x s v)*(E*y^2) + (c80_9 f l x s v)*(E*y^3) + (c80_10 f l x s v)*(E*y^4) + (c80_11 f l x s v)*(E*y^5) + (c80_12 f l x s v)*(E^2) + (c80_13 f l x s v)*(E^2*y) + (c80_14 f l x s v)*(E^2*y^2) + (c80_15 f l x s v)*(E^2*y^3) + (c80_16 f l x s v)*(E^2*y^4) + (c80_17 f l x s v)*(E^2*y^5) + (c80_18 f l x s v)*(E^3) + (c80_19 f l x s v)*(E^3*y) + (c80_20 f l x s v)*(E^3*y^2) + (c80_21 f l x s v)*(E^3*y^3) + (c80_22 f l x s v)*(E^3*y^4) + (c80_23 f l x s v)*(E^3*y^5) + (c80_24 f l x s v)*(z) + (c80_25 f l x s v)*(z*y) + (c80_26 f l x s v)*(z*y^2) + (c80_27 f l x s v)*(z*y^3) + (c80_28 f l x s v)*(z*y^4) + (c80_29 f l x s v)*(z*y^5) + (c80_30 f l x s v)*(z*E) + (c80_31 f l x s v)*(z*E*y) + (c80_32 f l x s v)*(z*E*y^2) + (c80_33 f l x s v)*(z*E*y^3) + (c80_34 f l x s v)*(z*E*y^4) + (c80_35 f l x s v)*(z*E*y^5) + (c80_36 f l x s v)*(z*E^2) + (c80_37 f l x s v)*(z*E^2*y) + (c80_38 f l x s v)*(z*E^2*y^2) + (c80_39 f l x s v)*(z*E^2*y^3) + (c80_40 f l x s v)*(z*E^2*y^4) + (c80_41 f l x s v)*(z*E^2*y^5) + (c80_42 f l x s v)*(z^2) + (c80_43 f l x s v)*(z^2*y) + (c80_44 f l x s v)*(z^2*y^2) + (c80_45 f l x s v)*(z^2*y^3) + (c80_46 f l x s v)*(z^2*y^4) + (c80_47 f l x s v)*(z^2*y^5) + (c80_48 f l x s v)*(z^2*E) + (c80_49 f l x s v)*(z^2*E*y) + (c80_50 f l x s v)*(z^2*E*y^2) + (c80_51 f l x s v)*(z^2*E*y^3) + (c80_52 f l x s v)*(z^2*E*y^4) + (c80_53 f l x s v)*(z^2*E*y^5) + (c80_54 f l x s v)*(a) + (c80_55 f l x s v)*(a*y) + (c80_56 f l x s v)*(a*y^2) + (c80_57 f l x s v)*(a*y^3) + (c80_58 f l x s v)*(a*y^4) + (c80_59 f l x s v)*(a*y^5) + (c80_60 f l x s v)*(a*E) + (c80_61 f l x s v)*(a*E*y) + (c80_62 f l x s v)*(a*E*y^2) + (c80_63 f l x s v)*(a*E*y^3) + (c80_64 f l x s v)*(a*E*y^4) + (c80_65 f l x s v)*(a*E*y^5) + (c80_66 f l x s v)*(a*E^2) + (c80_67 f l x s v)*(a*E^2*y) + (c80_68 f l x s v)*(a*E^2*y^2) + (c80_69 f l x s v)*(a*E^2*y^3) + (c80_70 f l x s v)*(a*E^2*y^4) + (c80_71 f l x s v)*(a*E^2*y^5) + (c80_72 f l x s v)*(a*E^3) + (c80_73 f l x s v)*(a*E^3*y) + (c80_74 f l x s v)*(a*E^3*y^2) + (c80_75 f l x s v)*(a*E^3*y^3) + (c80_76 f l x s v)*(a*E^3*y^4) + (c80_77 f l x s v)*(a*E^3*y^5) + (c80_78 f l x s v)*(a*z) + (c80_79 f l x s v)*(a*z*y) + (c80_80 f l x s v)*(a*z*y^2) + (c80_81 f l x s v)*(a*z*y^3) + (c80_82 f l x s v)*(a*z*y^4) + (c80_83 f l x s v)*(a*z*y^5) + (c80_84 f l x s v)*(a*z*E) + (c80_85 f l x s v)*(a*z*E*y) + (c80_86 f l x s v)*(a*z*E*y^2) + (c80_87 f l x s v)*(a*z*E*y^3) + (c80_88 f l x s v)*(a*z*E*y^4) + (c80_89 f l x s v)*(a*z*E*y^5) + (c80_90 f l x s v)*(a*z*E^2) + (c80_91 f l x s v)*(a*z*E^2*y) + (c80_92 f l x s v)*(a*z*E^2*y^2) + (c80_93 f l x s v)*(a*z*E^2*y^3) + (c80_94 f l x s v)*(a*z*E^2*y^4) + (c80_95 f l x s v)*(a*z*E^2*y^5) + (c80_96 f l x s v)*(a^2) + (c80_97 f l x s v)*(a^2*y) + (c80_98 f l x s v)*(a^2*y^2) + (c80_99 f l x s v)*(a^2*y^3) + (c80_100 f l x s v)*(a^2*y^4) + (c80_101 f l x s v)*(a^2*y^5) + (c80_102 f l x s v)*(a^2*E) + (c80_103 f l x s v)*(a^2*E*y) + (c80_104 f l x s v)*(a^2*E*y^2) + (c80_105 f l x s v)*(a^2*E*y^3) + (c80_106 f l x s v)*(a^2*E*y^4) + (c80_107 f l x s v)*(a^2*E*y^5) + (c80_108 f l x s v)*(a^2*E^2) + (c80_109 f l x s v)*(a^2*E^2*y) + (c80_110 f l x s v)*(a^2*E^2*y^2) + (c80_111 f l x s v)*(a^2*E^2*y^3) + (c80_112 f l x s v)*(a^2*E^2*y^4) + (c80_113 f l x s v)*(a^2*E^2*y^5) + (c80_114 f l x s v)*(a^2*E^3) + (c80_115 f l x s v)*(a^2*E^3*y) + (c80_116 f l x s v)*(a^2*E^3*y^2) + (c80_117 f l x s v)*(a^2*E^3*y^3) + (c80_118 f l x s v)*(a^2*E^3*y^4) + (c80_119 f l x s v)*(a^2*E^3*y^5)


def n81 (a E f l x y z s v : ℝ) : ℝ := (n19 a E f l x y z s v) * (n1 a E f l x y z s v)


def c81_0 (f l x s v : ℝ) : ℝ := ((c19_0 f l x s v)*(c1_0 f l x s v))


def c81_1 (f l x s v : ℝ) : ℝ := ((c19_1 f l x s v)*(c1_0 f l x s v))


def p81 (a E f l x y z s v : ℝ) : ℝ := (c81_0 f l x s v)*(E) + (c81_1 f l x s v)*(E*y)


def n82 (a E f l x y z s v : ℝ) : ℝ := (n81 a E f l x y z s v) * (n6 a E f l x y z s v)


def c82_0 (f l x s v : ℝ) : ℝ := ((c81_0 f l x s v)*(c6_0 f l x s v))


def c82_1 (f l x s v : ℝ) : ℝ := ((c81_1 f l x s v)*(c6_0 f l x s v))


def p82 (a E f l x y z s v : ℝ) : ℝ := (c82_0 f l x s v)*(z*E) + (c82_1 f l x s v)*(z*E*y)


def n83 (a E f l x y z s v : ℝ) : ℝ := (n82 a E f l x y z s v) * (n63 a E f l x y z s v)


def c83_0 (f l x s v : ℝ) : ℝ := ((c82_0 f l x s v)*(c63_0 f l x s v))


def c83_1 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_0 f l x s v)) + ((c82_0 f l x s v)*(c63_1 f l x s v))


def c83_2 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_1 f l x s v)) + ((c82_0 f l x s v)*(c63_2 f l x s v))


def c83_3 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_2 f l x s v))


def c83_4 (f l x s v : ℝ) : ℝ := ((c82_0 f l x s v)*(c63_3 f l x s v))


def c83_5 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_3 f l x s v)) + ((c82_0 f l x s v)*(c63_4 f l x s v))


def c83_6 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_4 f l x s v)) + ((c82_0 f l x s v)*(c63_5 f l x s v))


def c83_7 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_5 f l x s v))


def c83_8 (f l x s v : ℝ) : ℝ := ((c82_0 f l x s v)*(c63_6 f l x s v))


def c83_9 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_6 f l x s v)) + ((c82_0 f l x s v)*(c63_7 f l x s v))


def c83_10 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_7 f l x s v)) + ((c82_0 f l x s v)*(c63_8 f l x s v))


def c83_11 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_8 f l x s v))


def c83_12 (f l x s v : ℝ) : ℝ := ((c82_0 f l x s v)*(c63_9 f l x s v))


def c83_13 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_9 f l x s v)) + ((c82_0 f l x s v)*(c63_10 f l x s v))


def c83_14 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_10 f l x s v)) + ((c82_0 f l x s v)*(c63_11 f l x s v))


def c83_15 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_11 f l x s v))


def c83_16 (f l x s v : ℝ) : ℝ := ((c82_0 f l x s v)*(c63_12 f l x s v))


def c83_17 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_12 f l x s v)) + ((c82_0 f l x s v)*(c63_13 f l x s v))


def c83_18 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_13 f l x s v)) + ((c82_0 f l x s v)*(c63_14 f l x s v))


def c83_19 (f l x s v : ℝ) : ℝ := ((c82_1 f l x s v)*(c63_14 f l x s v))


def p83 (a E f l x y z s v : ℝ) : ℝ := (c83_0 f l x s v)*(z*E) + (c83_1 f l x s v)*(z*E*y) + (c83_2 f l x s v)*(z*E*y^2) + (c83_3 f l x s v)*(z*E*y^3) + (c83_4 f l x s v)*(z*E^2) + (c83_5 f l x s v)*(z*E^2*y) + (c83_6 f l x s v)*(z*E^2*y^2) + (c83_7 f l x s v)*(z*E^2*y^3) + (c83_8 f l x s v)*(z^2*E) + (c83_9 f l x s v)*(z^2*E*y) + (c83_10 f l x s v)*(z^2*E*y^2) + (c83_11 f l x s v)*(z^2*E*y^3) + (c83_12 f l x s v)*(a*z*E) + (c83_13 f l x s v)*(a*z*E*y) + (c83_14 f l x s v)*(a*z*E*y^2) + (c83_15 f l x s v)*(a*z*E*y^3) + (c83_16 f l x s v)*(a*z*E^2) + (c83_17 f l x s v)*(a*z*E^2*y) + (c83_18 f l x s v)*(a*z*E^2*y^2) + (c83_19 f l x s v)*(a*z*E^2*y^3)


def n84 (a E f l x y z s v : ℝ) : ℝ := (n83 a E f l x y z s v) * (n13 a E f l x y z s v)


def c84_0 (f l x s v : ℝ) : ℝ := ((c83_0 f l x s v)*(c13_0 f l x s v))


def c84_1 (f l x s v : ℝ) : ℝ := ((c83_1 f l x s v)*(c13_0 f l x s v)) + ((c83_0 f l x s v)*(c13_1 f l x s v))


def c84_2 (f l x s v : ℝ) : ℝ := ((c83_1 f l x s v)*(c13_1 f l x s v)) + ((c83_2 f l x s v)*(c13_0 f l x s v))


def c84_3 (f l x s v : ℝ) : ℝ := ((c83_2 f l x s v)*(c13_1 f l x s v)) + ((c83_3 f l x s v)*(c13_0 f l x s v))


def c84_4 (f l x s v : ℝ) : ℝ := ((c83_3 f l x s v)*(c13_1 f l x s v))


def c84_5 (f l x s v : ℝ) : ℝ := ((c83_4 f l x s v)*(c13_0 f l x s v))


def c84_6 (f l x s v : ℝ) : ℝ := ((c83_5 f l x s v)*(c13_0 f l x s v)) + ((c83_4 f l x s v)*(c13_1 f l x s v))


def c84_7 (f l x s v : ℝ) : ℝ := ((c83_5 f l x s v)*(c13_1 f l x s v)) + ((c83_6 f l x s v)*(c13_0 f l x s v))


def c84_8 (f l x s v : ℝ) : ℝ := ((c83_6 f l x s v)*(c13_1 f l x s v)) + ((c83_7 f l x s v)*(c13_0 f l x s v))


def c84_9 (f l x s v : ℝ) : ℝ := ((c83_7 f l x s v)*(c13_1 f l x s v))


def c84_10 (f l x s v : ℝ) : ℝ := ((c83_8 f l x s v)*(c13_0 f l x s v))


def c84_11 (f l x s v : ℝ) : ℝ := ((c83_9 f l x s v)*(c13_0 f l x s v)) + ((c83_8 f l x s v)*(c13_1 f l x s v))


def c84_12 (f l x s v : ℝ) : ℝ := ((c83_9 f l x s v)*(c13_1 f l x s v)) + ((c83_10 f l x s v)*(c13_0 f l x s v))


def c84_13 (f l x s v : ℝ) : ℝ := ((c83_10 f l x s v)*(c13_1 f l x s v)) + ((c83_11 f l x s v)*(c13_0 f l x s v))


def c84_14 (f l x s v : ℝ) : ℝ := ((c83_11 f l x s v)*(c13_1 f l x s v))


def c84_15 (f l x s v : ℝ) : ℝ := ((c83_12 f l x s v)*(c13_0 f l x s v))


def c84_16 (f l x s v : ℝ) : ℝ := ((c83_13 f l x s v)*(c13_0 f l x s v)) + ((c83_12 f l x s v)*(c13_1 f l x s v))


def c84_17 (f l x s v : ℝ) : ℝ := ((c83_13 f l x s v)*(c13_1 f l x s v)) + ((c83_14 f l x s v)*(c13_0 f l x s v))


def c84_18 (f l x s v : ℝ) : ℝ := ((c83_14 f l x s v)*(c13_1 f l x s v)) + ((c83_15 f l x s v)*(c13_0 f l x s v))


def c84_19 (f l x s v : ℝ) : ℝ := ((c83_15 f l x s v)*(c13_1 f l x s v))


def c84_20 (f l x s v : ℝ) : ℝ := ((c83_16 f l x s v)*(c13_0 f l x s v))


def c84_21 (f l x s v : ℝ) : ℝ := ((c83_17 f l x s v)*(c13_0 f l x s v)) + ((c83_16 f l x s v)*(c13_1 f l x s v))


def c84_22 (f l x s v : ℝ) : ℝ := ((c83_17 f l x s v)*(c13_1 f l x s v)) + ((c83_18 f l x s v)*(c13_0 f l x s v))


def c84_23 (f l x s v : ℝ) : ℝ := ((c83_18 f l x s v)*(c13_1 f l x s v)) + ((c83_19 f l x s v)*(c13_0 f l x s v))


def c84_24 (f l x s v : ℝ) : ℝ := ((c83_19 f l x s v)*(c13_1 f l x s v))


def p84 (a E f l x y z s v : ℝ) : ℝ := (c84_0 f l x s v)*(z*E) + (c84_1 f l x s v)*(z*E*y) + (c84_2 f l x s v)*(z*E*y^2) + (c84_3 f l x s v)*(z*E*y^3) + (c84_4 f l x s v)*(z*E*y^4) + (c84_5 f l x s v)*(z*E^2) + (c84_6 f l x s v)*(z*E^2*y) + (c84_7 f l x s v)*(z*E^2*y^2) + (c84_8 f l x s v)*(z*E^2*y^3) + (c84_9 f l x s v)*(z*E^2*y^4) + (c84_10 f l x s v)*(z^2*E) + (c84_11 f l x s v)*(z^2*E*y) + (c84_12 f l x s v)*(z^2*E*y^2) + (c84_13 f l x s v)*(z^2*E*y^3) + (c84_14 f l x s v)*(z^2*E*y^4) + (c84_15 f l x s v)*(a*z*E) + (c84_16 f l x s v)*(a*z*E*y) + (c84_17 f l x s v)*(a*z*E*y^2) + (c84_18 f l x s v)*(a*z*E*y^3) + (c84_19 f l x s v)*(a*z*E*y^4) + (c84_20 f l x s v)*(a*z*E^2) + (c84_21 f l x s v)*(a*z*E^2*y) + (c84_22 f l x s v)*(a*z*E^2*y^2) + (c84_23 f l x s v)*(a*z*E^2*y^3) + (c84_24 f l x s v)*(a*z*E^2*y^4)


def n85 (a E f l x y z s v : ℝ) : ℝ := (n84 a E f l x y z s v) * (b11 f l x s v)


def c85_0 (f l x s v : ℝ) : ℝ := ((c84_0 f l x s v)*(b11 f l x s v))


def c85_1 (f l x s v : ℝ) : ℝ := ((c84_1 f l x s v)*(b11 f l x s v))


def c85_2 (f l x s v : ℝ) : ℝ := ((c84_2 f l x s v)*(b11 f l x s v))


def c85_3 (f l x s v : ℝ) : ℝ := ((c84_3 f l x s v)*(b11 f l x s v))


def c85_4 (f l x s v : ℝ) : ℝ := ((c84_4 f l x s v)*(b11 f l x s v))


def c85_5 (f l x s v : ℝ) : ℝ := ((c84_5 f l x s v)*(b11 f l x s v))


def c85_6 (f l x s v : ℝ) : ℝ := ((c84_6 f l x s v)*(b11 f l x s v))


def c85_7 (f l x s v : ℝ) : ℝ := ((c84_7 f l x s v)*(b11 f l x s v))


def c85_8 (f l x s v : ℝ) : ℝ := ((c84_8 f l x s v)*(b11 f l x s v))


def c85_9 (f l x s v : ℝ) : ℝ := ((c84_9 f l x s v)*(b11 f l x s v))


def c85_10 (f l x s v : ℝ) : ℝ := ((c84_10 f l x s v)*(b11 f l x s v))


def c85_11 (f l x s v : ℝ) : ℝ := ((c84_11 f l x s v)*(b11 f l x s v))


def c85_12 (f l x s v : ℝ) : ℝ := ((c84_12 f l x s v)*(b11 f l x s v))


def c85_13 (f l x s v : ℝ) : ℝ := ((c84_13 f l x s v)*(b11 f l x s v))


def c85_14 (f l x s v : ℝ) : ℝ := ((c84_14 f l x s v)*(b11 f l x s v))


def c85_15 (f l x s v : ℝ) : ℝ := ((c84_15 f l x s v)*(b11 f l x s v))


def c85_16 (f l x s v : ℝ) : ℝ := ((c84_16 f l x s v)*(b11 f l x s v))


def c85_17 (f l x s v : ℝ) : ℝ := ((c84_17 f l x s v)*(b11 f l x s v))


def c85_18 (f l x s v : ℝ) : ℝ := ((c84_18 f l x s v)*(b11 f l x s v))


def c85_19 (f l x s v : ℝ) : ℝ := ((c84_19 f l x s v)*(b11 f l x s v))


def c85_20 (f l x s v : ℝ) : ℝ := ((c84_20 f l x s v)*(b11 f l x s v))


def c85_21 (f l x s v : ℝ) : ℝ := ((c84_21 f l x s v)*(b11 f l x s v))


def c85_22 (f l x s v : ℝ) : ℝ := ((c84_22 f l x s v)*(b11 f l x s v))


def c85_23 (f l x s v : ℝ) : ℝ := ((c84_23 f l x s v)*(b11 f l x s v))


def c85_24 (f l x s v : ℝ) : ℝ := ((c84_24 f l x s v)*(b11 f l x s v))


def p85 (a E f l x y z s v : ℝ) : ℝ := (c85_0 f l x s v)*(z*E) + (c85_1 f l x s v)*(z*E*y) + (c85_2 f l x s v)*(z*E*y^2) + (c85_3 f l x s v)*(z*E*y^3) + (c85_4 f l x s v)*(z*E*y^4) + (c85_5 f l x s v)*(z*E^2) + (c85_6 f l x s v)*(z*E^2*y) + (c85_7 f l x s v)*(z*E^2*y^2) + (c85_8 f l x s v)*(z*E^2*y^3) + (c85_9 f l x s v)*(z*E^2*y^4) + (c85_10 f l x s v)*(z^2*E) + (c85_11 f l x s v)*(z^2*E*y) + (c85_12 f l x s v)*(z^2*E*y^2) + (c85_13 f l x s v)*(z^2*E*y^3) + (c85_14 f l x s v)*(z^2*E*y^4) + (c85_15 f l x s v)*(a*z*E) + (c85_16 f l x s v)*(a*z*E*y) + (c85_17 f l x s v)*(a*z*E*y^2) + (c85_18 f l x s v)*(a*z*E*y^3) + (c85_19 f l x s v)*(a*z*E*y^4) + (c85_20 f l x s v)*(a*z*E^2) + (c85_21 f l x s v)*(a*z*E^2*y) + (c85_22 f l x s v)*(a*z*E^2*y^2) + (c85_23 f l x s v)*(a*z*E^2*y^3) + (c85_24 f l x s v)*(a*z*E^2*y^4)


def n86 (a E f l x y z s v : ℝ) : ℝ := (n85 a E f l x y z s v) * (b14 f l x s v)


def c86_0 (f l x s v : ℝ) : ℝ := ((c85_0 f l x s v)*(b14 f l x s v))


def c86_1 (f l x s v : ℝ) : ℝ := ((c85_1 f l x s v)*(b14 f l x s v))


def c86_2 (f l x s v : ℝ) : ℝ := ((c85_2 f l x s v)*(b14 f l x s v))


def c86_3 (f l x s v : ℝ) : ℝ := ((c85_3 f l x s v)*(b14 f l x s v))


def c86_4 (f l x s v : ℝ) : ℝ := ((c85_4 f l x s v)*(b14 f l x s v))


def c86_5 (f l x s v : ℝ) : ℝ := ((c85_5 f l x s v)*(b14 f l x s v))


def c86_6 (f l x s v : ℝ) : ℝ := ((c85_6 f l x s v)*(b14 f l x s v))


def c86_7 (f l x s v : ℝ) : ℝ := ((c85_7 f l x s v)*(b14 f l x s v))


def c86_8 (f l x s v : ℝ) : ℝ := ((c85_8 f l x s v)*(b14 f l x s v))


def c86_9 (f l x s v : ℝ) : ℝ := ((c85_9 f l x s v)*(b14 f l x s v))


def c86_10 (f l x s v : ℝ) : ℝ := ((c85_10 f l x s v)*(b14 f l x s v))


def c86_11 (f l x s v : ℝ) : ℝ := ((c85_11 f l x s v)*(b14 f l x s v))


def c86_12 (f l x s v : ℝ) : ℝ := ((c85_12 f l x s v)*(b14 f l x s v))


def c86_13 (f l x s v : ℝ) : ℝ := ((c85_13 f l x s v)*(b14 f l x s v))


def c86_14 (f l x s v : ℝ) : ℝ := ((c85_14 f l x s v)*(b14 f l x s v))


def c86_15 (f l x s v : ℝ) : ℝ := ((c85_15 f l x s v)*(b14 f l x s v))


def c86_16 (f l x s v : ℝ) : ℝ := ((c85_16 f l x s v)*(b14 f l x s v))


def c86_17 (f l x s v : ℝ) : ℝ := ((c85_17 f l x s v)*(b14 f l x s v))


def c86_18 (f l x s v : ℝ) : ℝ := ((c85_18 f l x s v)*(b14 f l x s v))


def c86_19 (f l x s v : ℝ) : ℝ := ((c85_19 f l x s v)*(b14 f l x s v))


def c86_20 (f l x s v : ℝ) : ℝ := ((c85_20 f l x s v)*(b14 f l x s v))


def c86_21 (f l x s v : ℝ) : ℝ := ((c85_21 f l x s v)*(b14 f l x s v))


def c86_22 (f l x s v : ℝ) : ℝ := ((c85_22 f l x s v)*(b14 f l x s v))


def c86_23 (f l x s v : ℝ) : ℝ := ((c85_23 f l x s v)*(b14 f l x s v))


def c86_24 (f l x s v : ℝ) : ℝ := ((c85_24 f l x s v)*(b14 f l x s v))


def p86 (a E f l x y z s v : ℝ) : ℝ := (c86_0 f l x s v)*(z*E) + (c86_1 f l x s v)*(z*E*y) + (c86_2 f l x s v)*(z*E*y^2) + (c86_3 f l x s v)*(z*E*y^3) + (c86_4 f l x s v)*(z*E*y^4) + (c86_5 f l x s v)*(z*E^2) + (c86_6 f l x s v)*(z*E^2*y) + (c86_7 f l x s v)*(z*E^2*y^2) + (c86_8 f l x s v)*(z*E^2*y^3) + (c86_9 f l x s v)*(z*E^2*y^4) + (c86_10 f l x s v)*(z^2*E) + (c86_11 f l x s v)*(z^2*E*y) + (c86_12 f l x s v)*(z^2*E*y^2) + (c86_13 f l x s v)*(z^2*E*y^3) + (c86_14 f l x s v)*(z^2*E*y^4) + (c86_15 f l x s v)*(a*z*E) + (c86_16 f l x s v)*(a*z*E*y) + (c86_17 f l x s v)*(a*z*E*y^2) + (c86_18 f l x s v)*(a*z*E*y^3) + (c86_19 f l x s v)*(a*z*E*y^4) + (c86_20 f l x s v)*(a*z*E^2) + (c86_21 f l x s v)*(a*z*E^2*y) + (c86_22 f l x s v)*(a*z*E^2*y^2) + (c86_23 f l x s v)*(a*z*E^2*y^3) + (c86_24 f l x s v)*(a*z*E^2*y^4)


def n87 (a E f l x y z s v : ℝ) : ℝ := (-(n86 a E f l x y z s v))


def c87_0 (f l x s v : ℝ) : ℝ := (-(c86_0 f l x s v))


def c87_1 (f l x s v : ℝ) : ℝ := (-(c86_1 f l x s v))


def c87_2 (f l x s v : ℝ) : ℝ := (-(c86_2 f l x s v))


def c87_3 (f l x s v : ℝ) : ℝ := (-(c86_3 f l x s v))


def c87_4 (f l x s v : ℝ) : ℝ := (-(c86_4 f l x s v))


def c87_5 (f l x s v : ℝ) : ℝ := (-(c86_5 f l x s v))


def c87_6 (f l x s v : ℝ) : ℝ := (-(c86_6 f l x s v))


def c87_7 (f l x s v : ℝ) : ℝ := (-(c86_7 f l x s v))


def c87_8 (f l x s v : ℝ) : ℝ := (-(c86_8 f l x s v))


def c87_9 (f l x s v : ℝ) : ℝ := (-(c86_9 f l x s v))


def c87_10 (f l x s v : ℝ) : ℝ := (-(c86_10 f l x s v))


def c87_11 (f l x s v : ℝ) : ℝ := (-(c86_11 f l x s v))


def c87_12 (f l x s v : ℝ) : ℝ := (-(c86_12 f l x s v))


def c87_13 (f l x s v : ℝ) : ℝ := (-(c86_13 f l x s v))


def c87_14 (f l x s v : ℝ) : ℝ := (-(c86_14 f l x s v))


def c87_15 (f l x s v : ℝ) : ℝ := (-(c86_15 f l x s v))


def c87_16 (f l x s v : ℝ) : ℝ := (-(c86_16 f l x s v))


def c87_17 (f l x s v : ℝ) : ℝ := (-(c86_17 f l x s v))


def c87_18 (f l x s v : ℝ) : ℝ := (-(c86_18 f l x s v))


def c87_19 (f l x s v : ℝ) : ℝ := (-(c86_19 f l x s v))


def c87_20 (f l x s v : ℝ) : ℝ := (-(c86_20 f l x s v))


def c87_21 (f l x s v : ℝ) : ℝ := (-(c86_21 f l x s v))


def c87_22 (f l x s v : ℝ) : ℝ := (-(c86_22 f l x s v))


def c87_23 (f l x s v : ℝ) : ℝ := (-(c86_23 f l x s v))


def c87_24 (f l x s v : ℝ) : ℝ := (-(c86_24 f l x s v))


def p87 (a E f l x y z s v : ℝ) : ℝ := (c87_0 f l x s v)*(z*E) + (c87_1 f l x s v)*(z*E*y) + (c87_2 f l x s v)*(z*E*y^2) + (c87_3 f l x s v)*(z*E*y^3) + (c87_4 f l x s v)*(z*E*y^4) + (c87_5 f l x s v)*(z*E^2) + (c87_6 f l x s v)*(z*E^2*y) + (c87_7 f l x s v)*(z*E^2*y^2) + (c87_8 f l x s v)*(z*E^2*y^3) + (c87_9 f l x s v)*(z*E^2*y^4) + (c87_10 f l x s v)*(z^2*E) + (c87_11 f l x s v)*(z^2*E*y) + (c87_12 f l x s v)*(z^2*E*y^2) + (c87_13 f l x s v)*(z^2*E*y^3) + (c87_14 f l x s v)*(z^2*E*y^4) + (c87_15 f l x s v)*(a*z*E) + (c87_16 f l x s v)*(a*z*E*y) + (c87_17 f l x s v)*(a*z*E*y^2) + (c87_18 f l x s v)*(a*z*E*y^3) + (c87_19 f l x s v)*(a*z*E*y^4) + (c87_20 f l x s v)*(a*z*E^2) + (c87_21 f l x s v)*(a*z*E^2*y) + (c87_22 f l x s v)*(a*z*E^2*y^2) + (c87_23 f l x s v)*(a*z*E^2*y^3) + (c87_24 f l x s v)*(a*z*E^2*y^4)


def n88 (a E f l x y z s v : ℝ) : ℝ := (n80 a E f l x y z s v) + (n87 a E f l x y z s v)


def c88_0 (f l x s v : ℝ) : ℝ := (c80_0 f l x s v)


def c88_1 (f l x s v : ℝ) : ℝ := (c80_1 f l x s v)


def c88_2 (f l x s v : ℝ) : ℝ := (c80_2 f l x s v)


def c88_3 (f l x s v : ℝ) : ℝ := (c80_3 f l x s v)


def c88_4 (f l x s v : ℝ) : ℝ := (c80_4 f l x s v)


def c88_5 (f l x s v : ℝ) : ℝ := (c80_5 f l x s v)


def c88_6 (f l x s v : ℝ) : ℝ := (c80_6 f l x s v)


def c88_7 (f l x s v : ℝ) : ℝ := (c80_7 f l x s v)


def c88_8 (f l x s v : ℝ) : ℝ := (c80_8 f l x s v)


def c88_9 (f l x s v : ℝ) : ℝ := (c80_9 f l x s v)


def c88_10 (f l x s v : ℝ) : ℝ := (c80_10 f l x s v)


def c88_11 (f l x s v : ℝ) : ℝ := (c80_11 f l x s v)


def c88_12 (f l x s v : ℝ) : ℝ := (c80_12 f l x s v)


def c88_13 (f l x s v : ℝ) : ℝ := (c80_13 f l x s v)


def c88_14 (f l x s v : ℝ) : ℝ := (c80_14 f l x s v)


def c88_15 (f l x s v : ℝ) : ℝ := (c80_15 f l x s v)


def c88_16 (f l x s v : ℝ) : ℝ := (c80_16 f l x s v)


def c88_17 (f l x s v : ℝ) : ℝ := (c80_17 f l x s v)


def c88_18 (f l x s v : ℝ) : ℝ := (c80_18 f l x s v)


def c88_19 (f l x s v : ℝ) : ℝ := (c80_19 f l x s v)


def c88_20 (f l x s v : ℝ) : ℝ := (c80_20 f l x s v)


def c88_21 (f l x s v : ℝ) : ℝ := (c80_21 f l x s v)


def c88_22 (f l x s v : ℝ) : ℝ := (c80_22 f l x s v)


def c88_23 (f l x s v : ℝ) : ℝ := (c80_23 f l x s v)


def c88_24 (f l x s v : ℝ) : ℝ := (c80_24 f l x s v)


def c88_25 (f l x s v : ℝ) : ℝ := (c80_25 f l x s v)


def c88_26 (f l x s v : ℝ) : ℝ := (c80_26 f l x s v)


def c88_27 (f l x s v : ℝ) : ℝ := (c80_27 f l x s v)


def c88_28 (f l x s v : ℝ) : ℝ := (c80_28 f l x s v)


def c88_29 (f l x s v : ℝ) : ℝ := (c80_29 f l x s v)


def c88_30 (f l x s v : ℝ) : ℝ := (c80_30 f l x s v) + (c87_0 f l x s v)


def c88_31 (f l x s v : ℝ) : ℝ := (c80_31 f l x s v) + (c87_1 f l x s v)


def c88_32 (f l x s v : ℝ) : ℝ := (c80_32 f l x s v) + (c87_2 f l x s v)


def c88_33 (f l x s v : ℝ) : ℝ := (c80_33 f l x s v) + (c87_3 f l x s v)


def c88_34 (f l x s v : ℝ) : ℝ := (c80_34 f l x s v) + (c87_4 f l x s v)


def c88_35 (f l x s v : ℝ) : ℝ := (c80_35 f l x s v)


def c88_36 (f l x s v : ℝ) : ℝ := (c80_36 f l x s v) + (c87_5 f l x s v)


def c88_37 (f l x s v : ℝ) : ℝ := (c80_37 f l x s v) + (c87_6 f l x s v)


def c88_38 (f l x s v : ℝ) : ℝ := (c80_38 f l x s v) + (c87_7 f l x s v)


def c88_39 (f l x s v : ℝ) : ℝ := (c80_39 f l x s v) + (c87_8 f l x s v)


def c88_40 (f l x s v : ℝ) : ℝ := (c80_40 f l x s v) + (c87_9 f l x s v)


def c88_41 (f l x s v : ℝ) : ℝ := (c80_41 f l x s v)


def c88_42 (f l x s v : ℝ) : ℝ := (c80_42 f l x s v)


def c88_43 (f l x s v : ℝ) : ℝ := (c80_43 f l x s v)


def c88_44 (f l x s v : ℝ) : ℝ := (c80_44 f l x s v)


def c88_45 (f l x s v : ℝ) : ℝ := (c80_45 f l x s v)


def c88_46 (f l x s v : ℝ) : ℝ := (c80_46 f l x s v)


def c88_47 (f l x s v : ℝ) : ℝ := (c80_47 f l x s v)


def c88_48 (f l x s v : ℝ) : ℝ := (c80_48 f l x s v) + (c87_10 f l x s v)


def c88_49 (f l x s v : ℝ) : ℝ := (c80_49 f l x s v) + (c87_11 f l x s v)


def c88_50 (f l x s v : ℝ) : ℝ := (c80_50 f l x s v) + (c87_12 f l x s v)


def c88_51 (f l x s v : ℝ) : ℝ := (c80_51 f l x s v) + (c87_13 f l x s v)


def c88_52 (f l x s v : ℝ) : ℝ := (c80_52 f l x s v) + (c87_14 f l x s v)


def c88_53 (f l x s v : ℝ) : ℝ := (c80_53 f l x s v)


def c88_54 (f l x s v : ℝ) : ℝ := (c80_54 f l x s v)


def c88_55 (f l x s v : ℝ) : ℝ := (c80_55 f l x s v)


def c88_56 (f l x s v : ℝ) : ℝ := (c80_56 f l x s v)


def c88_57 (f l x s v : ℝ) : ℝ := (c80_57 f l x s v)


def c88_58 (f l x s v : ℝ) : ℝ := (c80_58 f l x s v)


def c88_59 (f l x s v : ℝ) : ℝ := (c80_59 f l x s v)


def c88_60 (f l x s v : ℝ) : ℝ := (c80_60 f l x s v)


def c88_61 (f l x s v : ℝ) : ℝ := (c80_61 f l x s v)


def c88_62 (f l x s v : ℝ) : ℝ := (c80_62 f l x s v)


def c88_63 (f l x s v : ℝ) : ℝ := (c80_63 f l x s v)


def c88_64 (f l x s v : ℝ) : ℝ := (c80_64 f l x s v)


def c88_65 (f l x s v : ℝ) : ℝ := (c80_65 f l x s v)


def c88_66 (f l x s v : ℝ) : ℝ := (c80_66 f l x s v)


def c88_67 (f l x s v : ℝ) : ℝ := (c80_67 f l x s v)


def c88_68 (f l x s v : ℝ) : ℝ := (c80_68 f l x s v)


def c88_69 (f l x s v : ℝ) : ℝ := (c80_69 f l x s v)


def c88_70 (f l x s v : ℝ) : ℝ := (c80_70 f l x s v)


def c88_71 (f l x s v : ℝ) : ℝ := (c80_71 f l x s v)


def c88_72 (f l x s v : ℝ) : ℝ := (c80_72 f l x s v)


def c88_73 (f l x s v : ℝ) : ℝ := (c80_73 f l x s v)


def c88_74 (f l x s v : ℝ) : ℝ := (c80_74 f l x s v)


def c88_75 (f l x s v : ℝ) : ℝ := (c80_75 f l x s v)


def c88_76 (f l x s v : ℝ) : ℝ := (c80_76 f l x s v)


def c88_77 (f l x s v : ℝ) : ℝ := (c80_77 f l x s v)


def c88_78 (f l x s v : ℝ) : ℝ := (c80_78 f l x s v)


def c88_79 (f l x s v : ℝ) : ℝ := (c80_79 f l x s v)


def c88_80 (f l x s v : ℝ) : ℝ := (c80_80 f l x s v)


def c88_81 (f l x s v : ℝ) : ℝ := (c80_81 f l x s v)


def c88_82 (f l x s v : ℝ) : ℝ := (c80_82 f l x s v)


def c88_83 (f l x s v : ℝ) : ℝ := (c80_83 f l x s v)


def c88_84 (f l x s v : ℝ) : ℝ := (c80_84 f l x s v) + (c87_15 f l x s v)


def c88_85 (f l x s v : ℝ) : ℝ := (c80_85 f l x s v) + (c87_16 f l x s v)


def c88_86 (f l x s v : ℝ) : ℝ := (c80_86 f l x s v) + (c87_17 f l x s v)


def c88_87 (f l x s v : ℝ) : ℝ := (c80_87 f l x s v) + (c87_18 f l x s v)


def c88_88 (f l x s v : ℝ) : ℝ := (c80_88 f l x s v) + (c87_19 f l x s v)


def c88_89 (f l x s v : ℝ) : ℝ := (c80_89 f l x s v)


def c88_90 (f l x s v : ℝ) : ℝ := (c80_90 f l x s v) + (c87_20 f l x s v)


def c88_91 (f l x s v : ℝ) : ℝ := (c80_91 f l x s v) + (c87_21 f l x s v)


def c88_92 (f l x s v : ℝ) : ℝ := (c80_92 f l x s v) + (c87_22 f l x s v)


def c88_93 (f l x s v : ℝ) : ℝ := (c80_93 f l x s v) + (c87_23 f l x s v)


def c88_94 (f l x s v : ℝ) : ℝ := (c80_94 f l x s v) + (c87_24 f l x s v)


def c88_95 (f l x s v : ℝ) : ℝ := (c80_95 f l x s v)


def c88_96 (f l x s v : ℝ) : ℝ := (c80_96 f l x s v)


def c88_97 (f l x s v : ℝ) : ℝ := (c80_97 f l x s v)


def c88_98 (f l x s v : ℝ) : ℝ := (c80_98 f l x s v)


def c88_99 (f l x s v : ℝ) : ℝ := (c80_99 f l x s v)


def c88_100 (f l x s v : ℝ) : ℝ := (c80_100 f l x s v)


def c88_101 (f l x s v : ℝ) : ℝ := (c80_101 f l x s v)


def c88_102 (f l x s v : ℝ) : ℝ := (c80_102 f l x s v)


def c88_103 (f l x s v : ℝ) : ℝ := (c80_103 f l x s v)


def c88_104 (f l x s v : ℝ) : ℝ := (c80_104 f l x s v)


def c88_105 (f l x s v : ℝ) : ℝ := (c80_105 f l x s v)


def c88_106 (f l x s v : ℝ) : ℝ := (c80_106 f l x s v)


def c88_107 (f l x s v : ℝ) : ℝ := (c80_107 f l x s v)


def c88_108 (f l x s v : ℝ) : ℝ := (c80_108 f l x s v)


def c88_109 (f l x s v : ℝ) : ℝ := (c80_109 f l x s v)


def c88_110 (f l x s v : ℝ) : ℝ := (c80_110 f l x s v)


def c88_111 (f l x s v : ℝ) : ℝ := (c80_111 f l x s v)


def c88_112 (f l x s v : ℝ) : ℝ := (c80_112 f l x s v)


def c88_113 (f l x s v : ℝ) : ℝ := (c80_113 f l x s v)


def c88_114 (f l x s v : ℝ) : ℝ := (c80_114 f l x s v)


def c88_115 (f l x s v : ℝ) : ℝ := (c80_115 f l x s v)


def c88_116 (f l x s v : ℝ) : ℝ := (c80_116 f l x s v)


def c88_117 (f l x s v : ℝ) : ℝ := (c80_117 f l x s v)


def c88_118 (f l x s v : ℝ) : ℝ := (c80_118 f l x s v)


def c88_119 (f l x s v : ℝ) : ℝ := (c80_119 f l x s v)


def p88 (a E f l x y z s v : ℝ) : ℝ := (c88_0 f l x s v)*(1) + (c88_1 f l x s v)*(y) + (c88_2 f l x s v)*(y^2) + (c88_3 f l x s v)*(y^3) + (c88_4 f l x s v)*(y^4) + (c88_5 f l x s v)*(y^5) + (c88_6 f l x s v)*(E) + (c88_7 f l x s v)*(E*y) + (c88_8 f l x s v)*(E*y^2) + (c88_9 f l x s v)*(E*y^3) + (c88_10 f l x s v)*(E*y^4) + (c88_11 f l x s v)*(E*y^5) + (c88_12 f l x s v)*(E^2) + (c88_13 f l x s v)*(E^2*y) + (c88_14 f l x s v)*(E^2*y^2) + (c88_15 f l x s v)*(E^2*y^3) + (c88_16 f l x s v)*(E^2*y^4) + (c88_17 f l x s v)*(E^2*y^5) + (c88_18 f l x s v)*(E^3) + (c88_19 f l x s v)*(E^3*y) + (c88_20 f l x s v)*(E^3*y^2) + (c88_21 f l x s v)*(E^3*y^3) + (c88_22 f l x s v)*(E^3*y^4) + (c88_23 f l x s v)*(E^3*y^5) + (c88_24 f l x s v)*(z) + (c88_25 f l x s v)*(z*y) + (c88_26 f l x s v)*(z*y^2) + (c88_27 f l x s v)*(z*y^3) + (c88_28 f l x s v)*(z*y^4) + (c88_29 f l x s v)*(z*y^5) + (c88_30 f l x s v)*(z*E) + (c88_31 f l x s v)*(z*E*y) + (c88_32 f l x s v)*(z*E*y^2) + (c88_33 f l x s v)*(z*E*y^3) + (c88_34 f l x s v)*(z*E*y^4) + (c88_35 f l x s v)*(z*E*y^5) + (c88_36 f l x s v)*(z*E^2) + (c88_37 f l x s v)*(z*E^2*y) + (c88_38 f l x s v)*(z*E^2*y^2) + (c88_39 f l x s v)*(z*E^2*y^3) + (c88_40 f l x s v)*(z*E^2*y^4) + (c88_41 f l x s v)*(z*E^2*y^5) + (c88_42 f l x s v)*(z^2) + (c88_43 f l x s v)*(z^2*y) + (c88_44 f l x s v)*(z^2*y^2) + (c88_45 f l x s v)*(z^2*y^3) + (c88_46 f l x s v)*(z^2*y^4) + (c88_47 f l x s v)*(z^2*y^5) + (c88_48 f l x s v)*(z^2*E) + (c88_49 f l x s v)*(z^2*E*y) + (c88_50 f l x s v)*(z^2*E*y^2) + (c88_51 f l x s v)*(z^2*E*y^3) + (c88_52 f l x s v)*(z^2*E*y^4) + (c88_53 f l x s v)*(z^2*E*y^5) + (c88_54 f l x s v)*(a) + (c88_55 f l x s v)*(a*y) + (c88_56 f l x s v)*(a*y^2) + (c88_57 f l x s v)*(a*y^3) + (c88_58 f l x s v)*(a*y^4) + (c88_59 f l x s v)*(a*y^5) + (c88_60 f l x s v)*(a*E) + (c88_61 f l x s v)*(a*E*y) + (c88_62 f l x s v)*(a*E*y^2) + (c88_63 f l x s v)*(a*E*y^3) + (c88_64 f l x s v)*(a*E*y^4) + (c88_65 f l x s v)*(a*E*y^5) + (c88_66 f l x s v)*(a*E^2) + (c88_67 f l x s v)*(a*E^2*y) + (c88_68 f l x s v)*(a*E^2*y^2) + (c88_69 f l x s v)*(a*E^2*y^3) + (c88_70 f l x s v)*(a*E^2*y^4) + (c88_71 f l x s v)*(a*E^2*y^5) + (c88_72 f l x s v)*(a*E^3) + (c88_73 f l x s v)*(a*E^3*y) + (c88_74 f l x s v)*(a*E^3*y^2) + (c88_75 f l x s v)*(a*E^3*y^3) + (c88_76 f l x s v)*(a*E^3*y^4) + (c88_77 f l x s v)*(a*E^3*y^5) + (c88_78 f l x s v)*(a*z) + (c88_79 f l x s v)*(a*z*y) + (c88_80 f l x s v)*(a*z*y^2) + (c88_81 f l x s v)*(a*z*y^3) + (c88_82 f l x s v)*(a*z*y^4) + (c88_83 f l x s v)*(a*z*y^5) + (c88_84 f l x s v)*(a*z*E) + (c88_85 f l x s v)*(a*z*E*y) + (c88_86 f l x s v)*(a*z*E*y^2) + (c88_87 f l x s v)*(a*z*E*y^3) + (c88_88 f l x s v)*(a*z*E*y^4) + (c88_89 f l x s v)*(a*z*E*y^5) + (c88_90 f l x s v)*(a*z*E^2) + (c88_91 f l x s v)*(a*z*E^2*y) + (c88_92 f l x s v)*(a*z*E^2*y^2) + (c88_93 f l x s v)*(a*z*E^2*y^3) + (c88_94 f l x s v)*(a*z*E^2*y^4) + (c88_95 f l x s v)*(a*z*E^2*y^5) + (c88_96 f l x s v)*(a^2) + (c88_97 f l x s v)*(a^2*y) + (c88_98 f l x s v)*(a^2*y^2) + (c88_99 f l x s v)*(a^2*y^3) + (c88_100 f l x s v)*(a^2*y^4) + (c88_101 f l x s v)*(a^2*y^5) + (c88_102 f l x s v)*(a^2*E) + (c88_103 f l x s v)*(a^2*E*y) + (c88_104 f l x s v)*(a^2*E*y^2) + (c88_105 f l x s v)*(a^2*E*y^3) + (c88_106 f l x s v)*(a^2*E*y^4) + (c88_107 f l x s v)*(a^2*E*y^5) + (c88_108 f l x s v)*(a^2*E^2) + (c88_109 f l x s v)*(a^2*E^2*y) + (c88_110 f l x s v)*(a^2*E^2*y^2) + (c88_111 f l x s v)*(a^2*E^2*y^3) + (c88_112 f l x s v)*(a^2*E^2*y^4) + (c88_113 f l x s v)*(a^2*E^2*y^5) + (c88_114 f l x s v)*(a^2*E^3) + (c88_115 f l x s v)*(a^2*E^3*y) + (c88_116 f l x s v)*(a^2*E^3*y^2) + (c88_117 f l x s v)*(a^2*E^3*y^3) + (c88_118 f l x s v)*(a^2*E^3*y^4) + (c88_119 f l x s v)*(a^2*E^3*y^5)


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient
