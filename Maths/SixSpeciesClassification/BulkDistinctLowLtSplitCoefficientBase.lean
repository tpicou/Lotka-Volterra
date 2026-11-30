import Maths.SixSpeciesClassification.BulkDistinctDefinitions

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

def n0 (a E f x y z s v w : ℝ) : ℝ := a


def c0_0 (f x s v w : ℝ) : ℝ := (1)


def p0 (a E f x y z s v w : ℝ) : ℝ := (c0_0 f x s v w)*(a)


def n1 (a E f x y z s v w : ℝ) : ℝ := E


def c1_0 (f x s v w : ℝ) : ℝ := (1)


def p1 (a E f x y z s v w : ℝ) : ℝ := (c1_0 f x s v w)*(E)


def b2 (f x s v w : ℝ) : ℝ := f


def b3 (f x s v w : ℝ) : ℝ := x


def n4 (a E f x y z s v w : ℝ) : ℝ := y


def c4_0 (f x s v w : ℝ) : ℝ := (1)


def p4 (a E f x y z s v w : ℝ) : ℝ := (c4_0 f x s v w)*(y)


def n5 (a E f x y z s v w : ℝ) : ℝ := z


def c5_0 (f x s v w : ℝ) : ℝ := (1)


def p5 (a E f x y z s v w : ℝ) : ℝ := (c5_0 f x s v w)*(z)


def b6 (f x s v w : ℝ) : ℝ := s


def b7 (f x s v w : ℝ) : ℝ := v


def b8 (f x s v w : ℝ) : ℝ := w


def b9 (f x s v w : ℝ) : ℝ := 1


def n10 (a E f x y z s v w : ℝ) : ℝ := (b9 f x s v w) + (n1 a E f x y z s v w)


def c10_0 (f x s v w : ℝ) : ℝ := (b9 f x s v w)


def c10_1 (f x s v w : ℝ) : ℝ := (c1_0 f x s v w)


def p10 (a E f x y z s v w : ℝ) : ℝ := (c10_0 f x s v w)*(1) + (c10_1 f x s v w)*(E)


def b11 (f x s v w : ℝ) : ℝ := (b9 f x s v w) + (b2 f x s v w)


def b12 (f x s v w : ℝ) : ℝ := (b9 f x s v w) + (b3 f x s v w)


def n13 (a E f x y z s v w : ℝ) : ℝ := (b12 f x s v w) + (n4 a E f x y z s v w)


def c13_0 (f x s v w : ℝ) : ℝ := (b12 f x s v w)


def c13_1 (f x s v w : ℝ) : ℝ := (c4_0 f x s v w)


def p13 (a E f x y z s v w : ℝ) : ℝ := (c13_0 f x s v w)*(1) + (c13_1 f x s v w)*(y)


def b14 (f x s v w : ℝ) : ℝ := (b9 f x s v w) + (b6 f x s v w)


def b15 (f x s v w : ℝ) : ℝ := (b9 f x s v w) + (b8 f x s v w)


def b16 (f x s v w : ℝ) : ℝ := (b9 f x s v w) + (b7 f x s v w)


def n17 (a E f x y z s v w : ℝ) : ℝ := (b2 f x s v w) * (n4 a E f x y z s v w)


def c17_0 (f x s v w : ℝ) : ℝ := ((b2 f x s v w)*(c4_0 f x s v w))


def p17 (a E f x y z s v w : ℝ) : ℝ := (c17_0 f x s v w)*(y)


def n18 (a E f x y z s v w : ℝ) : ℝ := (n17 a E f x y z s v w) * (b7 f x s v w)


def c18_0 (f x s v w : ℝ) : ℝ := ((c17_0 f x s v w)*(b7 f x s v w))


def p18 (a E f x y z s v w : ℝ) : ℝ := (c18_0 f x s v w)*(y)


def n19 (a E f x y z s v w : ℝ) : ℝ := (n0 a E f x y z s v w) + (b6 f x s v w)


def c19_0 (f x s v w : ℝ) : ℝ := (b6 f x s v w)


def c19_1 (f x s v w : ℝ) : ℝ := (c0_0 f x s v w)


def p19 (a E f x y z s v w : ℝ) : ℝ := (c19_0 f x s v w)*(1) + (c19_1 f x s v w)*(a)


def n20 (a E f x y z s v w : ℝ) : ℝ := (n19 a E f x y z s v w) * (n18 a E f x y z s v w)


def c20_0 (f x s v w : ℝ) : ℝ := ((c19_0 f x s v w)*(c18_0 f x s v w))


def c20_1 (f x s v w : ℝ) : ℝ := ((c19_1 f x s v w)*(c18_0 f x s v w))


def p20 (a E f x y z s v w : ℝ) : ℝ := (c20_0 f x s v w)*(y) + (c20_1 f x s v w)*(a*y)


def b21 (f x s v w : ℝ) : ℝ := (b11 f x s v w) * (b8 f x s v w)


def b22 (f x s v w : ℝ) : ℝ := (b21 f x s v w) * (b16 f x s v w)


def n23 (a E f x y z s v w : ℝ) : ℝ := (b22 f x s v w) * (n13 a E f x y z s v w)


def c23_0 (f x s v w : ℝ) : ℝ := ((b22 f x s v w)*(c13_0 f x s v w))


def c23_1 (f x s v w : ℝ) : ℝ := ((b22 f x s v w)*(c13_1 f x s v w))


def p23 (a E f x y z s v w : ℝ) : ℝ := (c23_0 f x s v w)*(1) + (c23_1 f x s v w)*(y)


def n24 (a E f x y z s v w : ℝ) : ℝ := (n23 a E f x y z s v w) * (b14 f x s v w)


def c24_0 (f x s v w : ℝ) : ℝ := ((c23_0 f x s v w)*(b14 f x s v w))


def c24_1 (f x s v w : ℝ) : ℝ := ((c23_1 f x s v w)*(b14 f x s v w))


def p24 (a E f x y z s v w : ℝ) : ℝ := (c24_0 f x s v w)*(1) + (c24_1 f x s v w)*(y)


def n25 (a E f x y z s v w : ℝ) : ℝ := (n20 a E f x y z s v w) + (n24 a E f x y z s v w)


def c25_0 (f x s v w : ℝ) : ℝ := (c24_0 f x s v w)


def c25_1 (f x s v w : ℝ) : ℝ := (c20_0 f x s v w) + (c24_1 f x s v w)


def c25_2 (f x s v w : ℝ) : ℝ := (c20_1 f x s v w)


def p25 (a E f x y z s v w : ℝ) : ℝ := (c25_0 f x s v w)*(1) + (c25_1 f x s v w)*(y) + (c25_2 f x s v w)*(a*y)


def n26 (a E f x y z s v w : ℝ) : ℝ := (n10 a E f x y z s v w) * (n25 a E f x y z s v w)


def c26_0 (f x s v w : ℝ) : ℝ := ((c10_0 f x s v w)*(c25_0 f x s v w))


def c26_1 (f x s v w : ℝ) : ℝ := ((c10_0 f x s v w)*(c25_1 f x s v w))


def c26_2 (f x s v w : ℝ) : ℝ := ((c10_1 f x s v w)*(c25_0 f x s v w))


def c26_3 (f x s v w : ℝ) : ℝ := ((c10_1 f x s v w)*(c25_1 f x s v w))


def c26_4 (f x s v w : ℝ) : ℝ := ((c10_0 f x s v w)*(c25_2 f x s v w))


def c26_5 (f x s v w : ℝ) : ℝ := ((c10_1 f x s v w)*(c25_2 f x s v w))


def p26 (a E f x y z s v w : ℝ) : ℝ := (c26_0 f x s v w)*(1) + (c26_1 f x s v w)*(y) + (c26_2 f x s v w)*(E) + (c26_3 f x s v w)*(E*y) + (c26_4 f x s v w)*(a*y) + (c26_5 f x s v w)*(a*E*y)


def n27 (a E f x y z s v w : ℝ) : ℝ := (n5 a E f x y z s v w) * (n18 a E f x y z s v w)


def c27_0 (f x s v w : ℝ) : ℝ := ((c5_0 f x s v w)*(c18_0 f x s v w))


def p27 (a E f x y z s v w : ℝ) : ℝ := (c27_0 f x s v w)*(z*y)


def n28 (a E f x y z s v w : ℝ) : ℝ := (n27 a E f x y z s v w) * (b15 f x s v w)


def c28_0 (f x s v w : ℝ) : ℝ := ((c27_0 f x s v w)*(b15 f x s v w))


def p28 (a E f x y z s v w : ℝ) : ℝ := (c28_0 f x s v w)*(z*y)


def n29 (a E f x y z s v w : ℝ) : ℝ := (n28 a E f x y z s v w) * (b14 f x s v w)


def c29_0 (f x s v w : ℝ) : ℝ := ((c28_0 f x s v w)*(b14 f x s v w))


def p29 (a E f x y z s v w : ℝ) : ℝ := (c29_0 f x s v w)*(z*y)


def n30 (a E f x y z s v w : ℝ) : ℝ := (n26 a E f x y z s v w) + (n29 a E f x y z s v w)


def c30_0 (f x s v w : ℝ) : ℝ := (c26_0 f x s v w)


def c30_1 (f x s v w : ℝ) : ℝ := (c26_1 f x s v w)


def c30_2 (f x s v w : ℝ) : ℝ := (c26_2 f x s v w)


def c30_3 (f x s v w : ℝ) : ℝ := (c26_3 f x s v w)


def c30_4 (f x s v w : ℝ) : ℝ := (c29_0 f x s v w)


def c30_5 (f x s v w : ℝ) : ℝ := (c26_4 f x s v w)


def c30_6 (f x s v w : ℝ) : ℝ := (c26_5 f x s v w)


def p30 (a E f x y z s v w : ℝ) : ℝ := (c30_0 f x s v w)*(1) + (c30_1 f x s v w)*(y) + (c30_2 f x s v w)*(E) + (c30_3 f x s v w)*(E*y) + (c30_4 f x s v w)*(z*y) + (c30_5 f x s v w)*(a*y) + (c30_6 f x s v w)*(a*E*y)


def n31 (a E f x y z s v w : ℝ) : ℝ := (n13 a E f x y z s v w) * (n30 a E f x y z s v w)


def c31_0 (f x s v w : ℝ) : ℝ := ((c13_0 f x s v w)*(c30_0 f x s v w))


def c31_1 (f x s v w : ℝ) : ℝ := ((c13_0 f x s v w)*(c30_1 f x s v w)) + ((c13_1 f x s v w)*(c30_0 f x s v w))


def c31_2 (f x s v w : ℝ) : ℝ := ((c13_1 f x s v w)*(c30_1 f x s v w))


def c31_3 (f x s v w : ℝ) : ℝ := ((c13_0 f x s v w)*(c30_2 f x s v w))


def c31_4 (f x s v w : ℝ) : ℝ := ((c13_0 f x s v w)*(c30_3 f x s v w)) + ((c13_1 f x s v w)*(c30_2 f x s v w))


def c31_5 (f x s v w : ℝ) : ℝ := ((c13_1 f x s v w)*(c30_3 f x s v w))


def c31_6 (f x s v w : ℝ) : ℝ := ((c13_0 f x s v w)*(c30_4 f x s v w))


def c31_7 (f x s v w : ℝ) : ℝ := ((c13_1 f x s v w)*(c30_4 f x s v w))


def c31_8 (f x s v w : ℝ) : ℝ := ((c13_0 f x s v w)*(c30_5 f x s v w))


def c31_9 (f x s v w : ℝ) : ℝ := ((c13_1 f x s v w)*(c30_5 f x s v w))


def c31_10 (f x s v w : ℝ) : ℝ := ((c13_0 f x s v w)*(c30_6 f x s v w))


def c31_11 (f x s v w : ℝ) : ℝ := ((c13_1 f x s v w)*(c30_6 f x s v w))


def p31 (a E f x y z s v w : ℝ) : ℝ := (c31_0 f x s v w)*(1) + (c31_1 f x s v w)*(y) + (c31_2 f x s v w)*(y^2) + (c31_3 f x s v w)*(E) + (c31_4 f x s v w)*(E*y) + (c31_5 f x s v w)*(E*y^2) + (c31_6 f x s v w)*(z*y) + (c31_7 f x s v w)*(z*y^2) + (c31_8 f x s v w)*(a*y) + (c31_9 f x s v w)*(a*y^2) + (c31_10 f x s v w)*(a*E*y) + (c31_11 f x s v w)*(a*E*y^2)


def n32 (a E f x y z s v w : ℝ) : ℝ := (n18 a E f x y z s v w) * (b15 f x s v w)


def c32_0 (f x s v w : ℝ) : ℝ := ((c18_0 f x s v w)*(b15 f x s v w))


def p32 (a E f x y z s v w : ℝ) : ℝ := (c32_0 f x s v w)*(y)


def n33 (a E f x y z s v w : ℝ) : ℝ := (n32 a E f x y z s v w) * (b14 f x s v w)


def c33_0 (f x s v w : ℝ) : ℝ := ((c32_0 f x s v w)*(b14 f x s v w))


def p33 (a E f x y z s v w : ℝ) : ℝ := (c33_0 f x s v w)*(y)


def n34 (a E f x y z s v w : ℝ) : ℝ := (-(n33 a E f x y z s v w))


def c34_0 (f x s v w : ℝ) : ℝ := (-(c33_0 f x s v w))


def p34 (a E f x y z s v w : ℝ) : ℝ := (c34_0 f x s v w)*(y)


def n35 (a E f x y z s v w : ℝ) : ℝ := (n31 a E f x y z s v w) + (n34 a E f x y z s v w)


def c35_0 (f x s v w : ℝ) : ℝ := (c31_0 f x s v w)


def c35_1 (f x s v w : ℝ) : ℝ := (c31_1 f x s v w) + (c34_0 f x s v w)


def c35_2 (f x s v w : ℝ) : ℝ := (c31_2 f x s v w)


def c35_3 (f x s v w : ℝ) : ℝ := (c31_3 f x s v w)


def c35_4 (f x s v w : ℝ) : ℝ := (c31_4 f x s v w)


def c35_5 (f x s v w : ℝ) : ℝ := (c31_5 f x s v w)


def c35_6 (f x s v w : ℝ) : ℝ := (c31_6 f x s v w)


def c35_7 (f x s v w : ℝ) : ℝ := (c31_7 f x s v w)


def c35_8 (f x s v w : ℝ) : ℝ := (c31_8 f x s v w)


def c35_9 (f x s v w : ℝ) : ℝ := (c31_9 f x s v w)


def c35_10 (f x s v w : ℝ) : ℝ := (c31_10 f x s v w)


def c35_11 (f x s v w : ℝ) : ℝ := (c31_11 f x s v w)


def p35 (a E f x y z s v w : ℝ) : ℝ := (c35_0 f x s v w)*(1) + (c35_1 f x s v w)*(y) + (c35_2 f x s v w)*(y^2) + (c35_3 f x s v w)*(E) + (c35_4 f x s v w)*(E*y) + (c35_5 f x s v w)*(E*y^2) + (c35_6 f x s v w)*(z*y) + (c35_7 f x s v w)*(z*y^2) + (c35_8 f x s v w)*(a*y) + (c35_9 f x s v w)*(a*y^2) + (c35_10 f x s v w)*(a*E*y) + (c35_11 f x s v w)*(a*E*y^2)


def n36 (a E f x y z s v w : ℝ) : ℝ := (b12 f x s v w) * (n10 a E f x y z s v w)


def c36_0 (f x s v w : ℝ) : ℝ := ((b12 f x s v w)*(c10_0 f x s v w))


def c36_1 (f x s v w : ℝ) : ℝ := ((b12 f x s v w)*(c10_1 f x s v w))


def p36 (a E f x y z s v w : ℝ) : ℝ := (c36_0 f x s v w)*(1) + (c36_1 f x s v w)*(E)


def n37 (a E f x y z s v w : ℝ) : ℝ := (n36 a E f x y z s v w) * (n25 a E f x y z s v w)


def c37_0 (f x s v w : ℝ) : ℝ := ((c36_0 f x s v w)*(c25_0 f x s v w))


def c37_1 (f x s v w : ℝ) : ℝ := ((c36_0 f x s v w)*(c25_1 f x s v w))


def c37_2 (f x s v w : ℝ) : ℝ := ((c36_1 f x s v w)*(c25_0 f x s v w))


def c37_3 (f x s v w : ℝ) : ℝ := ((c36_1 f x s v w)*(c25_1 f x s v w))


def c37_4 (f x s v w : ℝ) : ℝ := ((c36_0 f x s v w)*(c25_2 f x s v w))


def c37_5 (f x s v w : ℝ) : ℝ := ((c36_1 f x s v w)*(c25_2 f x s v w))


def p37 (a E f x y z s v w : ℝ) : ℝ := (c37_0 f x s v w)*(1) + (c37_1 f x s v w)*(y) + (c37_2 f x s v w)*(E) + (c37_3 f x s v w)*(E*y) + (c37_4 f x s v w)*(a*y) + (c37_5 f x s v w)*(a*E*y)


def n38 (a E f x y z s v w : ℝ) : ℝ := (b3 f x s v w) * (n5 a E f x y z s v w)


def c38_0 (f x s v w : ℝ) : ℝ := ((b3 f x s v w)*(c5_0 f x s v w))


def p38 (a E f x y z s v w : ℝ) : ℝ := (c38_0 f x s v w)*(z)


def n39 (a E f x y z s v w : ℝ) : ℝ := (n38 a E f x y z s v w) * (n18 a E f x y z s v w)


def c39_0 (f x s v w : ℝ) : ℝ := ((c38_0 f x s v w)*(c18_0 f x s v w))


def p39 (a E f x y z s v w : ℝ) : ℝ := (c39_0 f x s v w)*(z*y)


def n40 (a E f x y z s v w : ℝ) : ℝ := (n39 a E f x y z s v w) * (b15 f x s v w)


def c40_0 (f x s v w : ℝ) : ℝ := ((c39_0 f x s v w)*(b15 f x s v w))


def p40 (a E f x y z s v w : ℝ) : ℝ := (c40_0 f x s v w)*(z*y)


def n41 (a E f x y z s v w : ℝ) : ℝ := (n40 a E f x y z s v w) * (b14 f x s v w)


def c41_0 (f x s v w : ℝ) : ℝ := ((c40_0 f x s v w)*(b14 f x s v w))


def p41 (a E f x y z s v w : ℝ) : ℝ := (c41_0 f x s v w)*(z*y)


def n42 (a E f x y z s v w : ℝ) : ℝ := (n37 a E f x y z s v w) + (n41 a E f x y z s v w)


def c42_0 (f x s v w : ℝ) : ℝ := (c37_0 f x s v w)


def c42_1 (f x s v w : ℝ) : ℝ := (c37_1 f x s v w)


def c42_2 (f x s v w : ℝ) : ℝ := (c37_2 f x s v w)


def c42_3 (f x s v w : ℝ) : ℝ := (c37_3 f x s v w)


def c42_4 (f x s v w : ℝ) : ℝ := (c41_0 f x s v w)


def c42_5 (f x s v w : ℝ) : ℝ := (c37_4 f x s v w)


def c42_6 (f x s v w : ℝ) : ℝ := (c37_5 f x s v w)


def p42 (a E f x y z s v w : ℝ) : ℝ := (c42_0 f x s v w)*(1) + (c42_1 f x s v w)*(y) + (c42_2 f x s v w)*(E) + (c42_3 f x s v w)*(E*y) + (c42_4 f x s v w)*(z*y) + (c42_5 f x s v w)*(a*y) + (c42_6 f x s v w)*(a*E*y)


def n43 (a E f x y z s v w : ℝ) : ℝ := (n13 a E f x y z s v w) * (b16 f x s v w)


def c43_0 (f x s v w : ℝ) : ℝ := ((c13_0 f x s v w)*(b16 f x s v w))


def c43_1 (f x s v w : ℝ) : ℝ := ((c13_1 f x s v w)*(b16 f x s v w))


def p43 (a E f x y z s v w : ℝ) : ℝ := (c43_0 f x s v w)*(1) + (c43_1 f x s v w)*(y)


def n44 (a E f x y z s v w : ℝ) : ℝ := (b2 f x s v w) * (n42 a E f x y z s v w)


def c44_0 (f x s v w : ℝ) : ℝ := ((b2 f x s v w)*(c42_0 f x s v w))


def c44_1 (f x s v w : ℝ) : ℝ := ((b2 f x s v w)*(c42_1 f x s v w))


def c44_2 (f x s v w : ℝ) : ℝ := ((b2 f x s v w)*(c42_2 f x s v w))


def c44_3 (f x s v w : ℝ) : ℝ := ((b2 f x s v w)*(c42_3 f x s v w))


def c44_4 (f x s v w : ℝ) : ℝ := ((b2 f x s v w)*(c42_4 f x s v w))


def c44_5 (f x s v w : ℝ) : ℝ := ((b2 f x s v w)*(c42_5 f x s v w))


def c44_6 (f x s v w : ℝ) : ℝ := ((b2 f x s v w)*(c42_6 f x s v w))


def p44 (a E f x y z s v w : ℝ) : ℝ := (c44_0 f x s v w)*(1) + (c44_1 f x s v w)*(y) + (c44_2 f x s v w)*(E) + (c44_3 f x s v w)*(E*y) + (c44_4 f x s v w)*(z*y) + (c44_5 f x s v w)*(a*y) + (c44_6 f x s v w)*(a*E*y)


def n45 (a E f x y z s v w : ℝ) : ℝ := (n31 a E f x y z s v w) + (n44 a E f x y z s v w)


def c45_0 (f x s v w : ℝ) : ℝ := (c31_0 f x s v w) + (c44_0 f x s v w)


def c45_1 (f x s v w : ℝ) : ℝ := (c31_1 f x s v w) + (c44_1 f x s v w)


def c45_2 (f x s v w : ℝ) : ℝ := (c31_2 f x s v w)


def c45_3 (f x s v w : ℝ) : ℝ := (c31_3 f x s v w) + (c44_2 f x s v w)


def c45_4 (f x s v w : ℝ) : ℝ := (c31_4 f x s v w) + (c44_3 f x s v w)


def c45_5 (f x s v w : ℝ) : ℝ := (c31_5 f x s v w)


def c45_6 (f x s v w : ℝ) : ℝ := (c31_6 f x s v w) + (c44_4 f x s v w)


def c45_7 (f x s v w : ℝ) : ℝ := (c31_7 f x s v w)


def c45_8 (f x s v w : ℝ) : ℝ := (c31_8 f x s v w) + (c44_5 f x s v w)


def c45_9 (f x s v w : ℝ) : ℝ := (c31_9 f x s v w)


def c45_10 (f x s v w : ℝ) : ℝ := (c31_10 f x s v w) + (c44_6 f x s v w)


def c45_11 (f x s v w : ℝ) : ℝ := (c31_11 f x s v w)


def p45 (a E f x y z s v w : ℝ) : ℝ := (c45_0 f x s v w)*(1) + (c45_1 f x s v w)*(y) + (c45_2 f x s v w)*(y^2) + (c45_3 f x s v w)*(E) + (c45_4 f x s v w)*(E*y) + (c45_5 f x s v w)*(E*y^2) + (c45_6 f x s v w)*(z*y) + (c45_7 f x s v w)*(z*y^2) + (c45_8 f x s v w)*(a*y) + (c45_9 f x s v w)*(a*y^2) + (c45_10 f x s v w)*(a*E*y) + (c45_11 f x s v w)*(a*E*y^2)


def n46 (a E f x y z s v w : ℝ) : ℝ := (n43 a E f x y z s v w) * (n45 a E f x y z s v w)


def c46_0 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_0 f x s v w))


def c46_1 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_1 f x s v w)) + ((c43_1 f x s v w)*(c45_0 f x s v w))


def c46_2 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_2 f x s v w)) + ((c43_1 f x s v w)*(c45_1 f x s v w))


def c46_3 (f x s v w : ℝ) : ℝ := ((c43_1 f x s v w)*(c45_2 f x s v w))


def c46_4 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_3 f x s v w))


def c46_5 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_4 f x s v w)) + ((c43_1 f x s v w)*(c45_3 f x s v w))


def c46_6 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_5 f x s v w)) + ((c43_1 f x s v w)*(c45_4 f x s v w))


def c46_7 (f x s v w : ℝ) : ℝ := ((c43_1 f x s v w)*(c45_5 f x s v w))


def c46_8 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_6 f x s v w))


def c46_9 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_7 f x s v w)) + ((c43_1 f x s v w)*(c45_6 f x s v w))


def c46_10 (f x s v w : ℝ) : ℝ := ((c43_1 f x s v w)*(c45_7 f x s v w))


def c46_11 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_8 f x s v w))


def c46_12 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_9 f x s v w)) + ((c43_1 f x s v w)*(c45_8 f x s v w))


def c46_13 (f x s v w : ℝ) : ℝ := ((c43_1 f x s v w)*(c45_9 f x s v w))


def c46_14 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_10 f x s v w))


def c46_15 (f x s v w : ℝ) : ℝ := ((c43_0 f x s v w)*(c45_11 f x s v w)) + ((c43_1 f x s v w)*(c45_10 f x s v w))


def c46_16 (f x s v w : ℝ) : ℝ := ((c43_1 f x s v w)*(c45_11 f x s v w))


def p46 (a E f x y z s v w : ℝ) : ℝ := (c46_0 f x s v w)*(1) + (c46_1 f x s v w)*(y) + (c46_2 f x s v w)*(y^2) + (c46_3 f x s v w)*(y^3) + (c46_4 f x s v w)*(E) + (c46_5 f x s v w)*(E*y) + (c46_6 f x s v w)*(E*y^2) + (c46_7 f x s v w)*(E*y^3) + (c46_8 f x s v w)*(z*y) + (c46_9 f x s v w)*(z*y^2) + (c46_10 f x s v w)*(z*y^3) + (c46_11 f x s v w)*(a*y) + (c46_12 f x s v w)*(a*y^2) + (c46_13 f x s v w)*(a*y^3) + (c46_14 f x s v w)*(a*E*y) + (c46_15 f x s v w)*(a*E*y^2) + (c46_16 f x s v w)*(a*E*y^3)


def n47 (a E f x y z s v w : ℝ) : ℝ := (n17 a E f x y z s v w) * (n25 a E f x y z s v w)


def c47_0 (f x s v w : ℝ) : ℝ := ((c17_0 f x s v w)*(c25_0 f x s v w))


def c47_1 (f x s v w : ℝ) : ℝ := ((c17_0 f x s v w)*(c25_1 f x s v w))


def c47_2 (f x s v w : ℝ) : ℝ := ((c17_0 f x s v w)*(c25_2 f x s v w))


def p47 (a E f x y z s v w : ℝ) : ℝ := (c47_0 f x s v w)*(y) + (c47_1 f x s v w)*(y^2) + (c47_2 f x s v w)*(a*y^2)


def n48 (a E f x y z s v w : ℝ) : ℝ := (n46 a E f x y z s v w) + (n47 a E f x y z s v w)


def c48_0 (f x s v w : ℝ) : ℝ := (c46_0 f x s v w)


def c48_1 (f x s v w : ℝ) : ℝ := (c46_1 f x s v w) + (c47_0 f x s v w)


def c48_2 (f x s v w : ℝ) : ℝ := (c46_2 f x s v w) + (c47_1 f x s v w)


def c48_3 (f x s v w : ℝ) : ℝ := (c46_3 f x s v w)


def c48_4 (f x s v w : ℝ) : ℝ := (c46_4 f x s v w)


def c48_5 (f x s v w : ℝ) : ℝ := (c46_5 f x s v w)


def c48_6 (f x s v w : ℝ) : ℝ := (c46_6 f x s v w)


def c48_7 (f x s v w : ℝ) : ℝ := (c46_7 f x s v w)


def c48_8 (f x s v w : ℝ) : ℝ := (c46_8 f x s v w)


def c48_9 (f x s v w : ℝ) : ℝ := (c46_9 f x s v w)


def c48_10 (f x s v w : ℝ) : ℝ := (c46_10 f x s v w)


def c48_11 (f x s v w : ℝ) : ℝ := (c46_11 f x s v w)


def c48_12 (f x s v w : ℝ) : ℝ := (c46_12 f x s v w) + (c47_2 f x s v w)


def c48_13 (f x s v w : ℝ) : ℝ := (c46_13 f x s v w)


def c48_14 (f x s v w : ℝ) : ℝ := (c46_14 f x s v w)


def c48_15 (f x s v w : ℝ) : ℝ := (c46_15 f x s v w)


def c48_16 (f x s v w : ℝ) : ℝ := (c46_16 f x s v w)


def p48 (a E f x y z s v w : ℝ) : ℝ := (c48_0 f x s v w)*(1) + (c48_1 f x s v w)*(y) + (c48_2 f x s v w)*(y^2) + (c48_3 f x s v w)*(y^3) + (c48_4 f x s v w)*(E) + (c48_5 f x s v w)*(E*y) + (c48_6 f x s v w)*(E*y^2) + (c48_7 f x s v w)*(E*y^3) + (c48_8 f x s v w)*(z*y) + (c48_9 f x s v w)*(z*y^2) + (c48_10 f x s v w)*(z*y^3) + (c48_11 f x s v w)*(a*y) + (c48_12 f x s v w)*(a*y^2) + (c48_13 f x s v w)*(a*y^3) + (c48_14 f x s v w)*(a*E*y) + (c48_15 f x s v w)*(a*E*y^2) + (c48_16 f x s v w)*(a*E*y^3)


def n49 (a E f x y z s v w : ℝ) : ℝ := (n4 a E f x y z s v w) * (b7 f x s v w)


def c49_0 (f x s v w : ℝ) : ℝ := ((c4_0 f x s v w)*(b7 f x s v w))


def p49 (a E f x y z s v w : ℝ) : ℝ := (c49_0 f x s v w)*(y)


def n50 (a E f x y z s v w : ℝ) : ℝ := (n49 a E f x y z s v w) * (b15 f x s v w)


def c50_0 (f x s v w : ℝ) : ℝ := ((c49_0 f x s v w)*(b15 f x s v w))


def p50 (a E f x y z s v w : ℝ) : ℝ := (c50_0 f x s v w)*(y)


def n51 (a E f x y z s v w : ℝ) : ℝ := (n10 a E f x y z s v w) * (b16 f x s v w)


def c51_0 (f x s v w : ℝ) : ℝ := ((c10_0 f x s v w)*(b16 f x s v w))


def c51_1 (f x s v w : ℝ) : ℝ := ((c10_1 f x s v w)*(b16 f x s v w))


def p51 (a E f x y z s v w : ℝ) : ℝ := (c51_0 f x s v w)*(1) + (c51_1 f x s v w)*(E)


def n52 (a E f x y z s v w : ℝ) : ℝ := (n51 a E f x y z s v w) * (n13 a E f x y z s v w)


def c52_0 (f x s v w : ℝ) : ℝ := ((c51_0 f x s v w)*(c13_0 f x s v w))


def c52_1 (f x s v w : ℝ) : ℝ := ((c51_0 f x s v w)*(c13_1 f x s v w))


def c52_2 (f x s v w : ℝ) : ℝ := ((c51_1 f x s v w)*(c13_0 f x s v w))


def c52_3 (f x s v w : ℝ) : ℝ := ((c51_1 f x s v w)*(c13_1 f x s v w))


def p52 (a E f x y z s v w : ℝ) : ℝ := (c52_0 f x s v w)*(1) + (c52_1 f x s v w)*(y) + (c52_2 f x s v w)*(E) + (c52_3 f x s v w)*(E*y)


def n53 (a E f x y z s v w : ℝ) : ℝ := (n52 a E f x y z s v w) + (n4 a E f x y z s v w)


def c53_0 (f x s v w : ℝ) : ℝ := (c52_0 f x s v w)


def c53_1 (f x s v w : ℝ) : ℝ := (c52_1 f x s v w) + (c4_0 f x s v w)


def c53_2 (f x s v w : ℝ) : ℝ := (c52_2 f x s v w)


def c53_3 (f x s v w : ℝ) : ℝ := (c52_3 f x s v w)


def p53 (a E f x y z s v w : ℝ) : ℝ := (c53_0 f x s v w)*(1) + (c53_1 f x s v w)*(y) + (c53_2 f x s v w)*(E) + (c53_3 f x s v w)*(E*y)


def n54 (a E f x y z s v w : ℝ) : ℝ := (b21 f x s v w) * (n53 a E f x y z s v w)


def c54_0 (f x s v w : ℝ) : ℝ := ((b21 f x s v w)*(c53_0 f x s v w))


def c54_1 (f x s v w : ℝ) : ℝ := ((b21 f x s v w)*(c53_1 f x s v w))


def c54_2 (f x s v w : ℝ) : ℝ := ((b21 f x s v w)*(c53_2 f x s v w))


def c54_3 (f x s v w : ℝ) : ℝ := ((b21 f x s v w)*(c53_3 f x s v w))


def p54 (a E f x y z s v w : ℝ) : ℝ := (c54_0 f x s v w)*(1) + (c54_1 f x s v w)*(y) + (c54_2 f x s v w)*(E) + (c54_3 f x s v w)*(E*y)


def n55 (a E f x y z s v w : ℝ) : ℝ := (n50 a E f x y z s v w) + (n54 a E f x y z s v w)


def c55_0 (f x s v w : ℝ) : ℝ := (c54_0 f x s v w)


def c55_1 (f x s v w : ℝ) : ℝ := (c50_0 f x s v w) + (c54_1 f x s v w)


def c55_2 (f x s v w : ℝ) : ℝ := (c54_2 f x s v w)


def c55_3 (f x s v w : ℝ) : ℝ := (c54_3 f x s v w)


def p55 (a E f x y z s v w : ℝ) : ℝ := (c55_0 f x s v w)*(1) + (c55_1 f x s v w)*(y) + (c55_2 f x s v w)*(E) + (c55_3 f x s v w)*(E*y)


def b56 (f x s v w : ℝ) : ℝ := (-(b9 f x s v w))


def n57 (a E f x y z s v w : ℝ) : ℝ := (n0 a E f x y z s v w) + (b56 f x s v w)


def c57_0 (f x s v w : ℝ) : ℝ := (b56 f x s v w)


def c57_1 (f x s v w : ℝ) : ℝ := (c0_0 f x s v w)


def p57 (a E f x y z s v w : ℝ) : ℝ := (c57_0 f x s v w)*(1) + (c57_1 f x s v w)*(a)


def n58 (a E f x y z s v w : ℝ) : ℝ := (n57 a E f x y z s v w) * (n55 a E f x y z s v w)


def c58_0 (f x s v w : ℝ) : ℝ := ((c57_0 f x s v w)*(c55_0 f x s v w))


def c58_1 (f x s v w : ℝ) : ℝ := ((c57_0 f x s v w)*(c55_1 f x s v w))


def c58_2 (f x s v w : ℝ) : ℝ := ((c57_0 f x s v w)*(c55_2 f x s v w))


def c58_3 (f x s v w : ℝ) : ℝ := ((c57_0 f x s v w)*(c55_3 f x s v w))


def c58_4 (f x s v w : ℝ) : ℝ := ((c57_1 f x s v w)*(c55_0 f x s v w))


def c58_5 (f x s v w : ℝ) : ℝ := ((c57_1 f x s v w)*(c55_1 f x s v w))


def c58_6 (f x s v w : ℝ) : ℝ := ((c57_1 f x s v w)*(c55_2 f x s v w))


def c58_7 (f x s v w : ℝ) : ℝ := ((c57_1 f x s v w)*(c55_3 f x s v w))


def p58 (a E f x y z s v w : ℝ) : ℝ := (c58_0 f x s v w)*(1) + (c58_1 f x s v w)*(y) + (c58_2 f x s v w)*(E) + (c58_3 f x s v w)*(E*y) + (c58_4 f x s v w)*(a) + (c58_5 f x s v w)*(a*y) + (c58_6 f x s v w)*(a*E) + (c58_7 f x s v w)*(a*E*y)


def n59 (a E f x y z s v w : ℝ) : ℝ := (n58 a E f x y z s v w) * (n18 a E f x y z s v w)


def c59_0 (f x s v w : ℝ) : ℝ := ((c58_0 f x s v w)*(c18_0 f x s v w))


def c59_1 (f x s v w : ℝ) : ℝ := ((c58_1 f x s v w)*(c18_0 f x s v w))


def c59_2 (f x s v w : ℝ) : ℝ := ((c58_2 f x s v w)*(c18_0 f x s v w))


def c59_3 (f x s v w : ℝ) : ℝ := ((c58_3 f x s v w)*(c18_0 f x s v w))


def c59_4 (f x s v w : ℝ) : ℝ := ((c58_4 f x s v w)*(c18_0 f x s v w))


def c59_5 (f x s v w : ℝ) : ℝ := ((c58_5 f x s v w)*(c18_0 f x s v w))


def c59_6 (f x s v w : ℝ) : ℝ := ((c58_6 f x s v w)*(c18_0 f x s v w))


def c59_7 (f x s v w : ℝ) : ℝ := ((c58_7 f x s v w)*(c18_0 f x s v w))


def p59 (a E f x y z s v w : ℝ) : ℝ := (c59_0 f x s v w)*(y) + (c59_1 f x s v w)*(y^2) + (c59_2 f x s v w)*(E*y) + (c59_3 f x s v w)*(E*y^2) + (c59_4 f x s v w)*(a*y) + (c59_5 f x s v w)*(a*y^2) + (c59_6 f x s v w)*(a*E*y) + (c59_7 f x s v w)*(a*E*y^2)


def n60 (a E f x y z s v w : ℝ) : ℝ := (n35 a E f x y z s v w) * (b3 f x s v w)


def c60_0 (f x s v w : ℝ) : ℝ := ((c35_0 f x s v w)*(b3 f x s v w))


def c60_1 (f x s v w : ℝ) : ℝ := ((c35_1 f x s v w)*(b3 f x s v w))


def c60_2 (f x s v w : ℝ) : ℝ := ((c35_2 f x s v w)*(b3 f x s v w))


def c60_3 (f x s v w : ℝ) : ℝ := ((c35_3 f x s v w)*(b3 f x s v w))


def c60_4 (f x s v w : ℝ) : ℝ := ((c35_4 f x s v w)*(b3 f x s v w))


def c60_5 (f x s v w : ℝ) : ℝ := ((c35_5 f x s v w)*(b3 f x s v w))


def c60_6 (f x s v w : ℝ) : ℝ := ((c35_6 f x s v w)*(b3 f x s v w))


def c60_7 (f x s v w : ℝ) : ℝ := ((c35_7 f x s v w)*(b3 f x s v w))


def c60_8 (f x s v w : ℝ) : ℝ := ((c35_8 f x s v w)*(b3 f x s v w))


def c60_9 (f x s v w : ℝ) : ℝ := ((c35_9 f x s v w)*(b3 f x s v w))


def c60_10 (f x s v w : ℝ) : ℝ := ((c35_10 f x s v w)*(b3 f x s v w))


def c60_11 (f x s v w : ℝ) : ℝ := ((c35_11 f x s v w)*(b3 f x s v w))


def p60 (a E f x y z s v w : ℝ) : ℝ := (c60_0 f x s v w)*(1) + (c60_1 f x s v w)*(y) + (c60_2 f x s v w)*(y^2) + (c60_3 f x s v w)*(E) + (c60_4 f x s v w)*(E*y) + (c60_5 f x s v w)*(E*y^2) + (c60_6 f x s v w)*(z*y) + (c60_7 f x s v w)*(z*y^2) + (c60_8 f x s v w)*(a*y) + (c60_9 f x s v w)*(a*y^2) + (c60_10 f x s v w)*(a*E*y) + (c60_11 f x s v w)*(a*E*y^2)


def n61 (a E f x y z s v w : ℝ) : ℝ := (n60 a E f x y z s v w) * (b11 f x s v w)


def c61_0 (f x s v w : ℝ) : ℝ := ((c60_0 f x s v w)*(b11 f x s v w))


def c61_1 (f x s v w : ℝ) : ℝ := ((c60_1 f x s v w)*(b11 f x s v w))


def c61_2 (f x s v w : ℝ) : ℝ := ((c60_2 f x s v w)*(b11 f x s v w))


def c61_3 (f x s v w : ℝ) : ℝ := ((c60_3 f x s v w)*(b11 f x s v w))


def c61_4 (f x s v w : ℝ) : ℝ := ((c60_4 f x s v w)*(b11 f x s v w))


def c61_5 (f x s v w : ℝ) : ℝ := ((c60_5 f x s v w)*(b11 f x s v w))


def c61_6 (f x s v w : ℝ) : ℝ := ((c60_6 f x s v w)*(b11 f x s v w))


def c61_7 (f x s v w : ℝ) : ℝ := ((c60_7 f x s v w)*(b11 f x s v w))


def c61_8 (f x s v w : ℝ) : ℝ := ((c60_8 f x s v w)*(b11 f x s v w))


def c61_9 (f x s v w : ℝ) : ℝ := ((c60_9 f x s v w)*(b11 f x s v w))


def c61_10 (f x s v w : ℝ) : ℝ := ((c60_10 f x s v w)*(b11 f x s v w))


def c61_11 (f x s v w : ℝ) : ℝ := ((c60_11 f x s v w)*(b11 f x s v w))


def p61 (a E f x y z s v w : ℝ) : ℝ := (c61_0 f x s v w)*(1) + (c61_1 f x s v w)*(y) + (c61_2 f x s v w)*(y^2) + (c61_3 f x s v w)*(E) + (c61_4 f x s v w)*(E*y) + (c61_5 f x s v w)*(E*y^2) + (c61_6 f x s v w)*(z*y) + (c61_7 f x s v w)*(z*y^2) + (c61_8 f x s v w)*(a*y) + (c61_9 f x s v w)*(a*y^2) + (c61_10 f x s v w)*(a*E*y) + (c61_11 f x s v w)*(a*E*y^2)


def n62 (a E f x y z s v w : ℝ) : ℝ := (n61 a E f x y z s v w) * (b8 f x s v w)


def c62_0 (f x s v w : ℝ) : ℝ := ((c61_0 f x s v w)*(b8 f x s v w))


def c62_1 (f x s v w : ℝ) : ℝ := ((c61_1 f x s v w)*(b8 f x s v w))


def c62_2 (f x s v w : ℝ) : ℝ := ((c61_2 f x s v w)*(b8 f x s v w))


def c62_3 (f x s v w : ℝ) : ℝ := ((c61_3 f x s v w)*(b8 f x s v w))


def c62_4 (f x s v w : ℝ) : ℝ := ((c61_4 f x s v w)*(b8 f x s v w))


def c62_5 (f x s v w : ℝ) : ℝ := ((c61_5 f x s v w)*(b8 f x s v w))


def c62_6 (f x s v w : ℝ) : ℝ := ((c61_6 f x s v w)*(b8 f x s v w))


def c62_7 (f x s v w : ℝ) : ℝ := ((c61_7 f x s v w)*(b8 f x s v w))


def c62_8 (f x s v w : ℝ) : ℝ := ((c61_8 f x s v w)*(b8 f x s v w))


def c62_9 (f x s v w : ℝ) : ℝ := ((c61_9 f x s v w)*(b8 f x s v w))


def c62_10 (f x s v w : ℝ) : ℝ := ((c61_10 f x s v w)*(b8 f x s v w))


def c62_11 (f x s v w : ℝ) : ℝ := ((c61_11 f x s v w)*(b8 f x s v w))


def p62 (a E f x y z s v w : ℝ) : ℝ := (c62_0 f x s v w)*(1) + (c62_1 f x s v w)*(y) + (c62_2 f x s v w)*(y^2) + (c62_3 f x s v w)*(E) + (c62_4 f x s v w)*(E*y) + (c62_5 f x s v w)*(E*y^2) + (c62_6 f x s v w)*(z*y) + (c62_7 f x s v w)*(z*y^2) + (c62_8 f x s v w)*(a*y) + (c62_9 f x s v w)*(a*y^2) + (c62_10 f x s v w)*(a*E*y) + (c62_11 f x s v w)*(a*E*y^2)


def n63 (a E f x y z s v w : ℝ) : ℝ := (n62 a E f x y z s v w) * (b16 f x s v w)


def c63_0 (f x s v w : ℝ) : ℝ := ((c62_0 f x s v w)*(b16 f x s v w))


def c63_1 (f x s v w : ℝ) : ℝ := ((c62_1 f x s v w)*(b16 f x s v w))


def c63_2 (f x s v w : ℝ) : ℝ := ((c62_2 f x s v w)*(b16 f x s v w))


def c63_3 (f x s v w : ℝ) : ℝ := ((c62_3 f x s v w)*(b16 f x s v w))


def c63_4 (f x s v w : ℝ) : ℝ := ((c62_4 f x s v w)*(b16 f x s v w))


def c63_5 (f x s v w : ℝ) : ℝ := ((c62_5 f x s v w)*(b16 f x s v w))


def c63_6 (f x s v w : ℝ) : ℝ := ((c62_6 f x s v w)*(b16 f x s v w))


def c63_7 (f x s v w : ℝ) : ℝ := ((c62_7 f x s v w)*(b16 f x s v w))


def c63_8 (f x s v w : ℝ) : ℝ := ((c62_8 f x s v w)*(b16 f x s v w))


def c63_9 (f x s v w : ℝ) : ℝ := ((c62_9 f x s v w)*(b16 f x s v w))


def c63_10 (f x s v w : ℝ) : ℝ := ((c62_10 f x s v w)*(b16 f x s v w))


def c63_11 (f x s v w : ℝ) : ℝ := ((c62_11 f x s v w)*(b16 f x s v w))


def p63 (a E f x y z s v w : ℝ) : ℝ := (c63_0 f x s v w)*(1) + (c63_1 f x s v w)*(y) + (c63_2 f x s v w)*(y^2) + (c63_3 f x s v w)*(E) + (c63_4 f x s v w)*(E*y) + (c63_5 f x s v w)*(E*y^2) + (c63_6 f x s v w)*(z*y) + (c63_7 f x s v w)*(z*y^2) + (c63_8 f x s v w)*(a*y) + (c63_9 f x s v w)*(a*y^2) + (c63_10 f x s v w)*(a*E*y) + (c63_11 f x s v w)*(a*E*y^2)


def n64 (a E f x y z s v w : ℝ) : ℝ := (n59 a E f x y z s v w) + (n63 a E f x y z s v w)


def c64_0 (f x s v w : ℝ) : ℝ := (c63_0 f x s v w)


def c64_1 (f x s v w : ℝ) : ℝ := (c59_0 f x s v w) + (c63_1 f x s v w)


def c64_2 (f x s v w : ℝ) : ℝ := (c59_1 f x s v w) + (c63_2 f x s v w)


def c64_3 (f x s v w : ℝ) : ℝ := (c63_3 f x s v w)


def c64_4 (f x s v w : ℝ) : ℝ := (c59_2 f x s v w) + (c63_4 f x s v w)


def c64_5 (f x s v w : ℝ) : ℝ := (c59_3 f x s v w) + (c63_5 f x s v w)


def c64_6 (f x s v w : ℝ) : ℝ := (c63_6 f x s v w)


def c64_7 (f x s v w : ℝ) : ℝ := (c63_7 f x s v w)


def c64_8 (f x s v w : ℝ) : ℝ := (c59_4 f x s v w) + (c63_8 f x s v w)


def c64_9 (f x s v w : ℝ) : ℝ := (c59_5 f x s v w) + (c63_9 f x s v w)


def c64_10 (f x s v w : ℝ) : ℝ := (c59_6 f x s v w) + (c63_10 f x s v w)


def c64_11 (f x s v w : ℝ) : ℝ := (c59_7 f x s v w) + (c63_11 f x s v w)


def p64 (a E f x y z s v w : ℝ) : ℝ := (c64_0 f x s v w)*(1) + (c64_1 f x s v w)*(y) + (c64_2 f x s v w)*(y^2) + (c64_3 f x s v w)*(E) + (c64_4 f x s v w)*(E*y) + (c64_5 f x s v w)*(E*y^2) + (c64_6 f x s v w)*(z*y) + (c64_7 f x s v w)*(z*y^2) + (c64_8 f x s v w)*(a*y) + (c64_9 f x s v w)*(a*y^2) + (c64_10 f x s v w)*(a*E*y) + (c64_11 f x s v w)*(a*E*y^2)


def n65 (a E f x y z s v w : ℝ) : ℝ := (n35 a E f x y z s v w) * (n4 a E f x y z s v w)


def c65_0 (f x s v w : ℝ) : ℝ := ((c35_0 f x s v w)*(c4_0 f x s v w))


def c65_1 (f x s v w : ℝ) : ℝ := ((c35_1 f x s v w)*(c4_0 f x s v w))


def c65_2 (f x s v w : ℝ) : ℝ := ((c35_2 f x s v w)*(c4_0 f x s v w))


def c65_3 (f x s v w : ℝ) : ℝ := ((c35_3 f x s v w)*(c4_0 f x s v w))


def c65_4 (f x s v w : ℝ) : ℝ := ((c35_4 f x s v w)*(c4_0 f x s v w))


def c65_5 (f x s v w : ℝ) : ℝ := ((c35_5 f x s v w)*(c4_0 f x s v w))


def c65_6 (f x s v w : ℝ) : ℝ := ((c35_6 f x s v w)*(c4_0 f x s v w))


def c65_7 (f x s v w : ℝ) : ℝ := ((c35_7 f x s v w)*(c4_0 f x s v w))


def c65_8 (f x s v w : ℝ) : ℝ := ((c35_8 f x s v w)*(c4_0 f x s v w))


def c65_9 (f x s v w : ℝ) : ℝ := ((c35_9 f x s v w)*(c4_0 f x s v w))


def c65_10 (f x s v w : ℝ) : ℝ := ((c35_10 f x s v w)*(c4_0 f x s v w))


def c65_11 (f x s v w : ℝ) : ℝ := ((c35_11 f x s v w)*(c4_0 f x s v w))


def p65 (a E f x y z s v w : ℝ) : ℝ := (c65_0 f x s v w)*(y) + (c65_1 f x s v w)*(y^2) + (c65_2 f x s v w)*(y^3) + (c65_3 f x s v w)*(E*y) + (c65_4 f x s v w)*(E*y^2) + (c65_5 f x s v w)*(E*y^3) + (c65_6 f x s v w)*(z*y^2) + (c65_7 f x s v w)*(z*y^3) + (c65_8 f x s v w)*(a*y^2) + (c65_9 f x s v w)*(a*y^3) + (c65_10 f x s v w)*(a*E*y^2) + (c65_11 f x s v w)*(a*E*y^3)


def n66 (a E f x y z s v w : ℝ) : ℝ := (n65 a E f x y z s v w) * (b7 f x s v w)


def c66_0 (f x s v w : ℝ) : ℝ := ((c65_0 f x s v w)*(b7 f x s v w))


def c66_1 (f x s v w : ℝ) : ℝ := ((c65_1 f x s v w)*(b7 f x s v w))


def c66_2 (f x s v w : ℝ) : ℝ := ((c65_2 f x s v w)*(b7 f x s v w))


def c66_3 (f x s v w : ℝ) : ℝ := ((c65_3 f x s v w)*(b7 f x s v w))


def c66_4 (f x s v w : ℝ) : ℝ := ((c65_4 f x s v w)*(b7 f x s v w))


def c66_5 (f x s v w : ℝ) : ℝ := ((c65_5 f x s v w)*(b7 f x s v w))


def c66_6 (f x s v w : ℝ) : ℝ := ((c65_6 f x s v w)*(b7 f x s v w))


def c66_7 (f x s v w : ℝ) : ℝ := ((c65_7 f x s v w)*(b7 f x s v w))


def c66_8 (f x s v w : ℝ) : ℝ := ((c65_8 f x s v w)*(b7 f x s v w))


def c66_9 (f x s v w : ℝ) : ℝ := ((c65_9 f x s v w)*(b7 f x s v w))


def c66_10 (f x s v w : ℝ) : ℝ := ((c65_10 f x s v w)*(b7 f x s v w))


def c66_11 (f x s v w : ℝ) : ℝ := ((c65_11 f x s v w)*(b7 f x s v w))


def p66 (a E f x y z s v w : ℝ) : ℝ := (c66_0 f x s v w)*(y) + (c66_1 f x s v w)*(y^2) + (c66_2 f x s v w)*(y^3) + (c66_3 f x s v w)*(E*y) + (c66_4 f x s v w)*(E*y^2) + (c66_5 f x s v w)*(E*y^3) + (c66_6 f x s v w)*(z*y^2) + (c66_7 f x s v w)*(z*y^3) + (c66_8 f x s v w)*(a*y^2) + (c66_9 f x s v w)*(a*y^3) + (c66_10 f x s v w)*(a*E*y^2) + (c66_11 f x s v w)*(a*E*y^3)


def n67 (a E f x y z s v w : ℝ) : ℝ := (-(n66 a E f x y z s v w))


def c67_0 (f x s v w : ℝ) : ℝ := (-(c66_0 f x s v w))


def c67_1 (f x s v w : ℝ) : ℝ := (-(c66_1 f x s v w))


def c67_2 (f x s v w : ℝ) : ℝ := (-(c66_2 f x s v w))


def c67_3 (f x s v w : ℝ) : ℝ := (-(c66_3 f x s v w))


def c67_4 (f x s v w : ℝ) : ℝ := (-(c66_4 f x s v w))


def c67_5 (f x s v w : ℝ) : ℝ := (-(c66_5 f x s v w))


def c67_6 (f x s v w : ℝ) : ℝ := (-(c66_6 f x s v w))


def c67_7 (f x s v w : ℝ) : ℝ := (-(c66_7 f x s v w))


def c67_8 (f x s v w : ℝ) : ℝ := (-(c66_8 f x s v w))


def c67_9 (f x s v w : ℝ) : ℝ := (-(c66_9 f x s v w))


def c67_10 (f x s v w : ℝ) : ℝ := (-(c66_10 f x s v w))


def c67_11 (f x s v w : ℝ) : ℝ := (-(c66_11 f x s v w))


def p67 (a E f x y z s v w : ℝ) : ℝ := (c67_0 f x s v w)*(y) + (c67_1 f x s v w)*(y^2) + (c67_2 f x s v w)*(y^3) + (c67_3 f x s v w)*(E*y) + (c67_4 f x s v w)*(E*y^2) + (c67_5 f x s v w)*(E*y^3) + (c67_6 f x s v w)*(z*y^2) + (c67_7 f x s v w)*(z*y^3) + (c67_8 f x s v w)*(a*y^2) + (c67_9 f x s v w)*(a*y^3) + (c67_10 f x s v w)*(a*E*y^2) + (c67_11 f x s v w)*(a*E*y^3)


def n68 (a E f x y z s v w : ℝ) : ℝ := (n64 a E f x y z s v w) + (n67 a E f x y z s v w)


def c68_0 (f x s v w : ℝ) : ℝ := (c64_0 f x s v w)


def c68_1 (f x s v w : ℝ) : ℝ := (c64_1 f x s v w) + (c67_0 f x s v w)


def c68_2 (f x s v w : ℝ) : ℝ := (c64_2 f x s v w) + (c67_1 f x s v w)


def c68_3 (f x s v w : ℝ) : ℝ := (c67_2 f x s v w)


def c68_4 (f x s v w : ℝ) : ℝ := (c64_3 f x s v w)


def c68_5 (f x s v w : ℝ) : ℝ := (c64_4 f x s v w) + (c67_3 f x s v w)


def c68_6 (f x s v w : ℝ) : ℝ := (c64_5 f x s v w) + (c67_4 f x s v w)


def c68_7 (f x s v w : ℝ) : ℝ := (c67_5 f x s v w)


def c68_8 (f x s v w : ℝ) : ℝ := (c64_6 f x s v w)


def c68_9 (f x s v w : ℝ) : ℝ := (c64_7 f x s v w) + (c67_6 f x s v w)


def c68_10 (f x s v w : ℝ) : ℝ := (c67_7 f x s v w)


def c68_11 (f x s v w : ℝ) : ℝ := (c64_8 f x s v w)


def c68_12 (f x s v w : ℝ) : ℝ := (c64_9 f x s v w) + (c67_8 f x s v w)


def c68_13 (f x s v w : ℝ) : ℝ := (c67_9 f x s v w)


def c68_14 (f x s v w : ℝ) : ℝ := (c64_10 f x s v w)


def c68_15 (f x s v w : ℝ) : ℝ := (c64_11 f x s v w) + (c67_10 f x s v w)


def c68_16 (f x s v w : ℝ) : ℝ := (c67_11 f x s v w)


def p68 (a E f x y z s v w : ℝ) : ℝ := (c68_0 f x s v w)*(1) + (c68_1 f x s v w)*(y) + (c68_2 f x s v w)*(y^2) + (c68_3 f x s v w)*(y^3) + (c68_4 f x s v w)*(E) + (c68_5 f x s v w)*(E*y) + (c68_6 f x s v w)*(E*y^2) + (c68_7 f x s v w)*(E*y^3) + (c68_8 f x s v w)*(z*y) + (c68_9 f x s v w)*(z*y^2) + (c68_10 f x s v w)*(z*y^3) + (c68_11 f x s v w)*(a*y) + (c68_12 f x s v w)*(a*y^2) + (c68_13 f x s v w)*(a*y^3) + (c68_14 f x s v w)*(a*E*y) + (c68_15 f x s v w)*(a*E*y^2) + (c68_16 f x s v w)*(a*E*y^3)


def b69 (f x s v w : ℝ) : ℝ := (b3 f x s v w) * (b16 f x s v w)


def b70 (f x s v w : ℝ) : ℝ := (b69 f x s v w) * (b11 f x s v w)


def b71 (f x s v w : ℝ) : ℝ := (b7 f x s v w) * (b15 f x s v w)


def b72 (f x s v w : ℝ) : ℝ := (b71 f x s v w) + (b8 f x s v w)


def b73 (f x s v w : ℝ) : ℝ := (b70 f x s v w) * (b72 f x s v w)


def n74 (a E f x y z s v w : ℝ) : ℝ := (n10 a E f x y z s v w) * (n13 a E f x y z s v w)


def c74_0 (f x s v w : ℝ) : ℝ := ((c10_0 f x s v w)*(c13_0 f x s v w))


def c74_1 (f x s v w : ℝ) : ℝ := ((c10_0 f x s v w)*(c13_1 f x s v w))


def c74_2 (f x s v w : ℝ) : ℝ := ((c10_1 f x s v w)*(c13_0 f x s v w))


def c74_3 (f x s v w : ℝ) : ℝ := ((c10_1 f x s v w)*(c13_1 f x s v w))


def p74 (a E f x y z s v w : ℝ) : ℝ := (c74_0 f x s v w)*(1) + (c74_1 f x s v w)*(y) + (c74_2 f x s v w)*(E) + (c74_3 f x s v w)*(E*y)


def n75 (a E f x y z s v w : ℝ) : ℝ := (n74 a E f x y z s v w) * (b16 f x s v w)


def c75_0 (f x s v w : ℝ) : ℝ := ((c74_0 f x s v w)*(b16 f x s v w))


def c75_1 (f x s v w : ℝ) : ℝ := ((c74_1 f x s v w)*(b16 f x s v w))


def c75_2 (f x s v w : ℝ) : ℝ := ((c74_2 f x s v w)*(b16 f x s v w))


def c75_3 (f x s v w : ℝ) : ℝ := ((c74_3 f x s v w)*(b16 f x s v w))


def p75 (a E f x y z s v w : ℝ) : ℝ := (c75_0 f x s v w)*(1) + (c75_1 f x s v w)*(y) + (c75_2 f x s v w)*(E) + (c75_3 f x s v w)*(E*y)


def n76 (a E f x y z s v w : ℝ) : ℝ := (n75 a E f x y z s v w) * (b7 f x s v w)


def c76_0 (f x s v w : ℝ) : ℝ := ((c75_0 f x s v w)*(b7 f x s v w))


def c76_1 (f x s v w : ℝ) : ℝ := ((c75_1 f x s v w)*(b7 f x s v w))


def c76_2 (f x s v w : ℝ) : ℝ := ((c75_2 f x s v w)*(b7 f x s v w))


def c76_3 (f x s v w : ℝ) : ℝ := ((c75_3 f x s v w)*(b7 f x s v w))


def p76 (a E f x y z s v w : ℝ) : ℝ := (c76_0 f x s v w)*(1) + (c76_1 f x s v w)*(y) + (c76_2 f x s v w)*(E) + (c76_3 f x s v w)*(E*y)


def n77 (a E f x y z s v w : ℝ) : ℝ := (n76 a E f x y z s v w) * (b11 f x s v w)


def c77_0 (f x s v w : ℝ) : ℝ := ((c76_0 f x s v w)*(b11 f x s v w))


def c77_1 (f x s v w : ℝ) : ℝ := ((c76_1 f x s v w)*(b11 f x s v w))


def c77_2 (f x s v w : ℝ) : ℝ := ((c76_2 f x s v w)*(b11 f x s v w))


def c77_3 (f x s v w : ℝ) : ℝ := ((c76_3 f x s v w)*(b11 f x s v w))


def p77 (a E f x y z s v w : ℝ) : ℝ := (c77_0 f x s v w)*(1) + (c77_1 f x s v w)*(y) + (c77_2 f x s v w)*(E) + (c77_3 f x s v w)*(E*y)


def n78 (a E f x y z s v w : ℝ) : ℝ := (b73 f x s v w) + (n77 a E f x y z s v w)


def c78_0 (f x s v w : ℝ) : ℝ := (b73 f x s v w) + (c77_0 f x s v w)


def c78_1 (f x s v w : ℝ) : ℝ := (c77_1 f x s v w)


def c78_2 (f x s v w : ℝ) : ℝ := (c77_2 f x s v w)


def c78_3 (f x s v w : ℝ) : ℝ := (c77_3 f x s v w)


def p78 (a E f x y z s v w : ℝ) : ℝ := (c78_0 f x s v w)*(1) + (c78_1 f x s v w)*(y) + (c78_2 f x s v w)*(E) + (c78_3 f x s v w)*(E*y)


def n79 (a E f x y z s v w : ℝ) : ℝ := (n78 a E f x y z s v w) + (n18 a E f x y z s v w)


def c79_0 (f x s v w : ℝ) : ℝ := (c78_0 f x s v w)


def c79_1 (f x s v w : ℝ) : ℝ := (c78_1 f x s v w) + (c18_0 f x s v w)


def c79_2 (f x s v w : ℝ) : ℝ := (c78_2 f x s v w)


def c79_3 (f x s v w : ℝ) : ℝ := (c78_3 f x s v w)


def p79 (a E f x y z s v w : ℝ) : ℝ := (c79_0 f x s v w)*(1) + (c79_1 f x s v w)*(y) + (c79_2 f x s v w)*(E) + (c79_3 f x s v w)*(E*y)


def n80 (a E f x y z s v w : ℝ) : ℝ := (b16 f x s v w) * (n55 a E f x y z s v w)


def c80_0 (f x s v w : ℝ) : ℝ := ((b16 f x s v w)*(c55_0 f x s v w))


def c80_1 (f x s v w : ℝ) : ℝ := ((b16 f x s v w)*(c55_1 f x s v w))


def c80_2 (f x s v w : ℝ) : ℝ := ((b16 f x s v w)*(c55_2 f x s v w))


def c80_3 (f x s v w : ℝ) : ℝ := ((b16 f x s v w)*(c55_3 f x s v w))


def p80 (a E f x y z s v w : ℝ) : ℝ := (c80_0 f x s v w)*(1) + (c80_1 f x s v w)*(y) + (c80_2 f x s v w)*(E) + (c80_3 f x s v w)*(E*y)


def n81 (a E f x y z s v w : ℝ) : ℝ := (n79 a E f x y z s v w) + (n80 a E f x y z s v w)


def c81_0 (f x s v w : ℝ) : ℝ := (c79_0 f x s v w) + (c80_0 f x s v w)


def c81_1 (f x s v w : ℝ) : ℝ := (c79_1 f x s v w) + (c80_1 f x s v w)


def c81_2 (f x s v w : ℝ) : ℝ := (c79_2 f x s v w) + (c80_2 f x s v w)


def c81_3 (f x s v w : ℝ) : ℝ := (c79_3 f x s v w) + (c80_3 f x s v w)


def p81 (a E f x y z s v w : ℝ) : ℝ := (c81_0 f x s v w)*(1) + (c81_1 f x s v w)*(y) + (c81_2 f x s v w)*(E) + (c81_3 f x s v w)*(E*y)


def n82 (a E f x y z s v w : ℝ) : ℝ := (n10 a E f x y z s v w) * (n18 a E f x y z s v w)


def c82_0 (f x s v w : ℝ) : ℝ := ((c10_0 f x s v w)*(c18_0 f x s v w))


def c82_1 (f x s v w : ℝ) : ℝ := ((c10_1 f x s v w)*(c18_0 f x s v w))


def p82 (a E f x y z s v w : ℝ) : ℝ := (c82_0 f x s v w)*(y) + (c82_1 f x s v w)*(E*y)


def n83 (a E f x y z s v w : ℝ) : ℝ := (n82 a E f x y z s v w) + (n35 a E f x y z s v w)


def c83_0 (f x s v w : ℝ) : ℝ := (c35_0 f x s v w)


def c83_1 (f x s v w : ℝ) : ℝ := (c82_0 f x s v w) + (c35_1 f x s v w)


def c83_2 (f x s v w : ℝ) : ℝ := (c35_2 f x s v w)


def c83_3 (f x s v w : ℝ) : ℝ := (c35_3 f x s v w)


def c83_4 (f x s v w : ℝ) : ℝ := (c82_1 f x s v w) + (c35_4 f x s v w)


def c83_5 (f x s v w : ℝ) : ℝ := (c35_5 f x s v w)


def c83_6 (f x s v w : ℝ) : ℝ := (c35_6 f x s v w)


def c83_7 (f x s v w : ℝ) : ℝ := (c35_7 f x s v w)


def c83_8 (f x s v w : ℝ) : ℝ := (c35_8 f x s v w)


def c83_9 (f x s v w : ℝ) : ℝ := (c35_9 f x s v w)


def c83_10 (f x s v w : ℝ) : ℝ := (c35_10 f x s v w)


def c83_11 (f x s v w : ℝ) : ℝ := (c35_11 f x s v w)


def p83 (a E f x y z s v w : ℝ) : ℝ := (c83_0 f x s v w)*(1) + (c83_1 f x s v w)*(y) + (c83_2 f x s v w)*(y^2) + (c83_3 f x s v w)*(E) + (c83_4 f x s v w)*(E*y) + (c83_5 f x s v w)*(E*y^2) + (c83_6 f x s v w)*(z*y) + (c83_7 f x s v w)*(z*y^2) + (c83_8 f x s v w)*(a*y) + (c83_9 f x s v w)*(a*y^2) + (c83_10 f x s v w)*(a*E*y) + (c83_11 f x s v w)*(a*E*y^2)


def n84 (a E f x y z s v w : ℝ) : ℝ := (n83 a E f x y z s v w) * (n48 a E f x y z s v w)


def c84_0 (f x s v w : ℝ) : ℝ := ((c83_0 f x s v w)*(c48_0 f x s v w))


def c84_1 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_0 f x s v w)) + ((c83_0 f x s v w)*(c48_1 f x s v w))


def c84_2 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_1 f x s v w)) + ((c83_0 f x s v w)*(c48_2 f x s v w)) + ((c83_2 f x s v w)*(c48_0 f x s v w))


def c84_3 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_2 f x s v w)) + ((c83_0 f x s v w)*(c48_3 f x s v w)) + ((c83_2 f x s v w)*(c48_1 f x s v w))


def c84_4 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_3 f x s v w)) + ((c83_2 f x s v w)*(c48_2 f x s v w))


def c84_5 (f x s v w : ℝ) : ℝ := ((c83_2 f x s v w)*(c48_3 f x s v w))


def c84_6 (f x s v w : ℝ) : ℝ := ((c83_0 f x s v w)*(c48_4 f x s v w)) + ((c83_3 f x s v w)*(c48_0 f x s v w))


def c84_7 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_4 f x s v w)) + ((c83_4 f x s v w)*(c48_0 f x s v w)) + ((c83_0 f x s v w)*(c48_5 f x s v w)) + ((c83_3 f x s v w)*(c48_1 f x s v w))


def c84_8 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_5 f x s v w)) + ((c83_4 f x s v w)*(c48_1 f x s v w)) + ((c83_0 f x s v w)*(c48_6 f x s v w)) + ((c83_3 f x s v w)*(c48_2 f x s v w)) + ((c83_2 f x s v w)*(c48_4 f x s v w)) + ((c83_5 f x s v w)*(c48_0 f x s v w))


def c84_9 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_6 f x s v w)) + ((c83_4 f x s v w)*(c48_2 f x s v w)) + ((c83_0 f x s v w)*(c48_7 f x s v w)) + ((c83_3 f x s v w)*(c48_3 f x s v w)) + ((c83_2 f x s v w)*(c48_5 f x s v w)) + ((c83_5 f x s v w)*(c48_1 f x s v w))


def c84_10 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_7 f x s v w)) + ((c83_4 f x s v w)*(c48_3 f x s v w)) + ((c83_2 f x s v w)*(c48_6 f x s v w)) + ((c83_5 f x s v w)*(c48_2 f x s v w))


def c84_11 (f x s v w : ℝ) : ℝ := ((c83_2 f x s v w)*(c48_7 f x s v w)) + ((c83_5 f x s v w)*(c48_3 f x s v w))


def c84_12 (f x s v w : ℝ) : ℝ := ((c83_3 f x s v w)*(c48_4 f x s v w))


def c84_13 (f x s v w : ℝ) : ℝ := ((c83_4 f x s v w)*(c48_4 f x s v w)) + ((c83_3 f x s v w)*(c48_5 f x s v w))


def c84_14 (f x s v w : ℝ) : ℝ := ((c83_4 f x s v w)*(c48_5 f x s v w)) + ((c83_3 f x s v w)*(c48_6 f x s v w)) + ((c83_5 f x s v w)*(c48_4 f x s v w))


def c84_15 (f x s v w : ℝ) : ℝ := ((c83_4 f x s v w)*(c48_6 f x s v w)) + ((c83_3 f x s v w)*(c48_7 f x s v w)) + ((c83_5 f x s v w)*(c48_5 f x s v w))


def c84_16 (f x s v w : ℝ) : ℝ := ((c83_4 f x s v w)*(c48_7 f x s v w)) + ((c83_5 f x s v w)*(c48_6 f x s v w))


def c84_17 (f x s v w : ℝ) : ℝ := ((c83_5 f x s v w)*(c48_7 f x s v w))


def c84_18 (f x s v w : ℝ) : ℝ := ((c83_0 f x s v w)*(c48_8 f x s v w)) + ((c83_6 f x s v w)*(c48_0 f x s v w))


def c84_19 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_8 f x s v w)) + ((c83_0 f x s v w)*(c48_9 f x s v w)) + ((c83_6 f x s v w)*(c48_1 f x s v w)) + ((c83_7 f x s v w)*(c48_0 f x s v w))


def c84_20 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_9 f x s v w)) + ((c83_0 f x s v w)*(c48_10 f x s v w)) + ((c83_6 f x s v w)*(c48_2 f x s v w)) + ((c83_2 f x s v w)*(c48_8 f x s v w)) + ((c83_7 f x s v w)*(c48_1 f x s v w))


def c84_21 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_10 f x s v w)) + ((c83_6 f x s v w)*(c48_3 f x s v w)) + ((c83_2 f x s v w)*(c48_9 f x s v w)) + ((c83_7 f x s v w)*(c48_2 f x s v w))


def c84_22 (f x s v w : ℝ) : ℝ := ((c83_2 f x s v w)*(c48_10 f x s v w)) + ((c83_7 f x s v w)*(c48_3 f x s v w))


def c84_23 (f x s v w : ℝ) : ℝ := ((c83_3 f x s v w)*(c48_8 f x s v w)) + ((c83_6 f x s v w)*(c48_4 f x s v w))


def c84_24 (f x s v w : ℝ) : ℝ := ((c83_4 f x s v w)*(c48_8 f x s v w)) + ((c83_3 f x s v w)*(c48_9 f x s v w)) + ((c83_6 f x s v w)*(c48_5 f x s v w)) + ((c83_7 f x s v w)*(c48_4 f x s v w))


def c84_25 (f x s v w : ℝ) : ℝ := ((c83_4 f x s v w)*(c48_9 f x s v w)) + ((c83_3 f x s v w)*(c48_10 f x s v w)) + ((c83_6 f x s v w)*(c48_6 f x s v w)) + ((c83_5 f x s v w)*(c48_8 f x s v w)) + ((c83_7 f x s v w)*(c48_5 f x s v w))


def c84_26 (f x s v w : ℝ) : ℝ := ((c83_4 f x s v w)*(c48_10 f x s v w)) + ((c83_6 f x s v w)*(c48_7 f x s v w)) + ((c83_5 f x s v w)*(c48_9 f x s v w)) + ((c83_7 f x s v w)*(c48_6 f x s v w))


def c84_27 (f x s v w : ℝ) : ℝ := ((c83_5 f x s v w)*(c48_10 f x s v w)) + ((c83_7 f x s v w)*(c48_7 f x s v w))


def c84_28 (f x s v w : ℝ) : ℝ := ((c83_6 f x s v w)*(c48_8 f x s v w))


def c84_29 (f x s v w : ℝ) : ℝ := ((c83_6 f x s v w)*(c48_9 f x s v w)) + ((c83_7 f x s v w)*(c48_8 f x s v w))


def c84_30 (f x s v w : ℝ) : ℝ := ((c83_6 f x s v w)*(c48_10 f x s v w)) + ((c83_7 f x s v w)*(c48_9 f x s v w))


def c84_31 (f x s v w : ℝ) : ℝ := ((c83_7 f x s v w)*(c48_10 f x s v w))


def c84_32 (f x s v w : ℝ) : ℝ := ((c83_8 f x s v w)*(c48_0 f x s v w)) + ((c83_0 f x s v w)*(c48_11 f x s v w))


def c84_33 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_11 f x s v w)) + ((c83_8 f x s v w)*(c48_1 f x s v w)) + ((c83_0 f x s v w)*(c48_12 f x s v w)) + ((c83_9 f x s v w)*(c48_0 f x s v w))


def c84_34 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_12 f x s v w)) + ((c83_8 f x s v w)*(c48_2 f x s v w)) + ((c83_0 f x s v w)*(c48_13 f x s v w)) + ((c83_9 f x s v w)*(c48_1 f x s v w)) + ((c83_2 f x s v w)*(c48_11 f x s v w))


def c84_35 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_13 f x s v w)) + ((c83_8 f x s v w)*(c48_3 f x s v w)) + ((c83_9 f x s v w)*(c48_2 f x s v w)) + ((c83_2 f x s v w)*(c48_12 f x s v w))


def c84_36 (f x s v w : ℝ) : ℝ := ((c83_9 f x s v w)*(c48_3 f x s v w)) + ((c83_2 f x s v w)*(c48_13 f x s v w))


def c84_37 (f x s v w : ℝ) : ℝ := ((c83_8 f x s v w)*(c48_4 f x s v w)) + ((c83_0 f x s v w)*(c48_14 f x s v w)) + ((c83_10 f x s v w)*(c48_0 f x s v w)) + ((c83_3 f x s v w)*(c48_11 f x s v w))


def c84_38 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_14 f x s v w)) + ((c83_4 f x s v w)*(c48_11 f x s v w)) + ((c83_8 f x s v w)*(c48_5 f x s v w)) + ((c83_0 f x s v w)*(c48_15 f x s v w)) + ((c83_10 f x s v w)*(c48_1 f x s v w)) + ((c83_3 f x s v w)*(c48_12 f x s v w)) + ((c83_9 f x s v w)*(c48_4 f x s v w)) + ((c83_11 f x s v w)*(c48_0 f x s v w))


def c84_39 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_15 f x s v w)) + ((c83_4 f x s v w)*(c48_12 f x s v w)) + ((c83_8 f x s v w)*(c48_6 f x s v w)) + ((c83_0 f x s v w)*(c48_16 f x s v w)) + ((c83_10 f x s v w)*(c48_2 f x s v w)) + ((c83_3 f x s v w)*(c48_13 f x s v w)) + ((c83_9 f x s v w)*(c48_5 f x s v w)) + ((c83_2 f x s v w)*(c48_14 f x s v w)) + ((c83_11 f x s v w)*(c48_1 f x s v w)) + ((c83_5 f x s v w)*(c48_11 f x s v w))


def c84_40 (f x s v w : ℝ) : ℝ := ((c83_1 f x s v w)*(c48_16 f x s v w)) + ((c83_4 f x s v w)*(c48_13 f x s v w)) + ((c83_8 f x s v w)*(c48_7 f x s v w)) + ((c83_10 f x s v w)*(c48_3 f x s v w)) + ((c83_9 f x s v w)*(c48_6 f x s v w)) + ((c83_2 f x s v w)*(c48_15 f x s v w)) + ((c83_11 f x s v w)*(c48_2 f x s v w)) + ((c83_5 f x s v w)*(c48_12 f x s v w))


def c84_41 (f x s v w : ℝ) : ℝ := ((c83_9 f x s v w)*(c48_7 f x s v w)) + ((c83_2 f x s v w)*(c48_16 f x s v w)) + ((c83_11 f x s v w)*(c48_3 f x s v w)) + ((c83_5 f x s v w)*(c48_13 f x s v w))


def c84_42 (f x s v w : ℝ) : ℝ := ((c83_10 f x s v w)*(c48_4 f x s v w)) + ((c83_3 f x s v w)*(c48_14 f x s v w))


def c84_43 (f x s v w : ℝ) : ℝ := ((c83_4 f x s v w)*(c48_14 f x s v w)) + ((c83_10 f x s v w)*(c48_5 f x s v w)) + ((c83_3 f x s v w)*(c48_15 f x s v w)) + ((c83_11 f x s v w)*(c48_4 f x s v w))


def c84_44 (f x s v w : ℝ) : ℝ := ((c83_4 f x s v w)*(c48_15 f x s v w)) + ((c83_10 f x s v w)*(c48_6 f x s v w)) + ((c83_3 f x s v w)*(c48_16 f x s v w)) + ((c83_11 f x s v w)*(c48_5 f x s v w)) + ((c83_5 f x s v w)*(c48_14 f x s v w))


def c84_45 (f x s v w : ℝ) : ℝ := ((c83_4 f x s v w)*(c48_16 f x s v w)) + ((c83_10 f x s v w)*(c48_7 f x s v w)) + ((c83_11 f x s v w)*(c48_6 f x s v w)) + ((c83_5 f x s v w)*(c48_15 f x s v w))


def c84_46 (f x s v w : ℝ) : ℝ := ((c83_11 f x s v w)*(c48_7 f x s v w)) + ((c83_5 f x s v w)*(c48_16 f x s v w))


def c84_47 (f x s v w : ℝ) : ℝ := ((c83_8 f x s v w)*(c48_8 f x s v w)) + ((c83_6 f x s v w)*(c48_11 f x s v w))


def c84_48 (f x s v w : ℝ) : ℝ := ((c83_8 f x s v w)*(c48_9 f x s v w)) + ((c83_6 f x s v w)*(c48_12 f x s v w)) + ((c83_9 f x s v w)*(c48_8 f x s v w)) + ((c83_7 f x s v w)*(c48_11 f x s v w))


def c84_49 (f x s v w : ℝ) : ℝ := ((c83_8 f x s v w)*(c48_10 f x s v w)) + ((c83_6 f x s v w)*(c48_13 f x s v w)) + ((c83_9 f x s v w)*(c48_9 f x s v w)) + ((c83_7 f x s v w)*(c48_12 f x s v w))


def c84_50 (f x s v w : ℝ) : ℝ := ((c83_9 f x s v w)*(c48_10 f x s v w)) + ((c83_7 f x s v w)*(c48_13 f x s v w))


def c84_51 (f x s v w : ℝ) : ℝ := ((c83_10 f x s v w)*(c48_8 f x s v w)) + ((c83_6 f x s v w)*(c48_14 f x s v w))


def c84_52 (f x s v w : ℝ) : ℝ := ((c83_10 f x s v w)*(c48_9 f x s v w)) + ((c83_6 f x s v w)*(c48_15 f x s v w)) + ((c83_11 f x s v w)*(c48_8 f x s v w)) + ((c83_7 f x s v w)*(c48_14 f x s v w))


def c84_53 (f x s v w : ℝ) : ℝ := ((c83_10 f x s v w)*(c48_10 f x s v w)) + ((c83_6 f x s v w)*(c48_16 f x s v w)) + ((c83_11 f x s v w)*(c48_9 f x s v w)) + ((c83_7 f x s v w)*(c48_15 f x s v w))


def c84_54 (f x s v w : ℝ) : ℝ := ((c83_11 f x s v w)*(c48_10 f x s v w)) + ((c83_7 f x s v w)*(c48_16 f x s v w))


def c84_55 (f x s v w : ℝ) : ℝ := ((c83_8 f x s v w)*(c48_11 f x s v w))


def c84_56 (f x s v w : ℝ) : ℝ := ((c83_8 f x s v w)*(c48_12 f x s v w)) + ((c83_9 f x s v w)*(c48_11 f x s v w))


def c84_57 (f x s v w : ℝ) : ℝ := ((c83_8 f x s v w)*(c48_13 f x s v w)) + ((c83_9 f x s v w)*(c48_12 f x s v w))


def c84_58 (f x s v w : ℝ) : ℝ := ((c83_9 f x s v w)*(c48_13 f x s v w))


def c84_59 (f x s v w : ℝ) : ℝ := ((c83_8 f x s v w)*(c48_14 f x s v w)) + ((c83_10 f x s v w)*(c48_11 f x s v w))


def c84_60 (f x s v w : ℝ) : ℝ := ((c83_8 f x s v w)*(c48_15 f x s v w)) + ((c83_10 f x s v w)*(c48_12 f x s v w)) + ((c83_9 f x s v w)*(c48_14 f x s v w)) + ((c83_11 f x s v w)*(c48_11 f x s v w))


def c84_61 (f x s v w : ℝ) : ℝ := ((c83_8 f x s v w)*(c48_16 f x s v w)) + ((c83_10 f x s v w)*(c48_13 f x s v w)) + ((c83_9 f x s v w)*(c48_15 f x s v w)) + ((c83_11 f x s v w)*(c48_12 f x s v w))


def c84_62 (f x s v w : ℝ) : ℝ := ((c83_9 f x s v w)*(c48_16 f x s v w)) + ((c83_11 f x s v w)*(c48_13 f x s v w))


def c84_63 (f x s v w : ℝ) : ℝ := ((c83_10 f x s v w)*(c48_14 f x s v w))


def c84_64 (f x s v w : ℝ) : ℝ := ((c83_10 f x s v w)*(c48_15 f x s v w)) + ((c83_11 f x s v w)*(c48_14 f x s v w))


def c84_65 (f x s v w : ℝ) : ℝ := ((c83_10 f x s v w)*(c48_16 f x s v w)) + ((c83_11 f x s v w)*(c48_15 f x s v w))


def c84_66 (f x s v w : ℝ) : ℝ := ((c83_11 f x s v w)*(c48_16 f x s v w))


def p84 (a E f x y z s v w : ℝ) : ℝ := (c84_0 f x s v w)*(1) + (c84_1 f x s v w)*(y) + (c84_2 f x s v w)*(y^2) + (c84_3 f x s v w)*(y^3) + (c84_4 f x s v w)*(y^4) + (c84_5 f x s v w)*(y^5) + (c84_6 f x s v w)*(E) + (c84_7 f x s v w)*(E*y) + (c84_8 f x s v w)*(E*y^2) + (c84_9 f x s v w)*(E*y^3) + (c84_10 f x s v w)*(E*y^4) + (c84_11 f x s v w)*(E*y^5) + (c84_12 f x s v w)*(E^2) + (c84_13 f x s v w)*(E^2*y) + (c84_14 f x s v w)*(E^2*y^2) + (c84_15 f x s v w)*(E^2*y^3) + (c84_16 f x s v w)*(E^2*y^4) + (c84_17 f x s v w)*(E^2*y^5) + (c84_18 f x s v w)*(z*y) + (c84_19 f x s v w)*(z*y^2) + (c84_20 f x s v w)*(z*y^3) + (c84_21 f x s v w)*(z*y^4) + (c84_22 f x s v w)*(z*y^5) + (c84_23 f x s v w)*(z*E*y) + (c84_24 f x s v w)*(z*E*y^2) + (c84_25 f x s v w)*(z*E*y^3) + (c84_26 f x s v w)*(z*E*y^4) + (c84_27 f x s v w)*(z*E*y^5) + (c84_28 f x s v w)*(z^2*y^2) + (c84_29 f x s v w)*(z^2*y^3) + (c84_30 f x s v w)*(z^2*y^4) + (c84_31 f x s v w)*(z^2*y^5) + (c84_32 f x s v w)*(a*y) + (c84_33 f x s v w)*(a*y^2) + (c84_34 f x s v w)*(a*y^3) + (c84_35 f x s v w)*(a*y^4) + (c84_36 f x s v w)*(a*y^5) + (c84_37 f x s v w)*(a*E*y) + (c84_38 f x s v w)*(a*E*y^2) + (c84_39 f x s v w)*(a*E*y^3) + (c84_40 f x s v w)*(a*E*y^4) + (c84_41 f x s v w)*(a*E*y^5) + (c84_42 f x s v w)*(a*E^2*y) + (c84_43 f x s v w)*(a*E^2*y^2) + (c84_44 f x s v w)*(a*E^2*y^3) + (c84_45 f x s v w)*(a*E^2*y^4) + (c84_46 f x s v w)*(a*E^2*y^5) + (c84_47 f x s v w)*(a*z*y^2) + (c84_48 f x s v w)*(a*z*y^3) + (c84_49 f x s v w)*(a*z*y^4) + (c84_50 f x s v w)*(a*z*y^5) + (c84_51 f x s v w)*(a*z*E*y^2) + (c84_52 f x s v w)*(a*z*E*y^3) + (c84_53 f x s v w)*(a*z*E*y^4) + (c84_54 f x s v w)*(a*z*E*y^5) + (c84_55 f x s v w)*(a^2*y^2) + (c84_56 f x s v w)*(a^2*y^3) + (c84_57 f x s v w)*(a^2*y^4) + (c84_58 f x s v w)*(a^2*y^5) + (c84_59 f x s v w)*(a^2*E*y^2) + (c84_60 f x s v w)*(a^2*E*y^3) + (c84_61 f x s v w)*(a^2*E*y^4) + (c84_62 f x s v w)*(a^2*E*y^5) + (c84_63 f x s v w)*(a^2*E^2*y^2) + (c84_64 f x s v w)*(a^2*E^2*y^3) + (c84_65 f x s v w)*(a^2*E^2*y^4) + (c84_66 f x s v w)*(a^2*E^2*y^5)


def n85 (a E f x y z s v w : ℝ) : ℝ := (n84 a E f x y z s v w) * (n81 a E f x y z s v w)


def c85_0 (f x s v w : ℝ) : ℝ := ((c84_0 f x s v w)*(c81_0 f x s v w))


def c85_1 (f x s v w : ℝ) : ℝ := ((c84_1 f x s v w)*(c81_0 f x s v w)) + ((c84_0 f x s v w)*(c81_1 f x s v w))


def c85_2 (f x s v w : ℝ) : ℝ := ((c84_2 f x s v w)*(c81_0 f x s v w)) + ((c84_1 f x s v w)*(c81_1 f x s v w))


def c85_3 (f x s v w : ℝ) : ℝ := ((c84_2 f x s v w)*(c81_1 f x s v w)) + ((c84_3 f x s v w)*(c81_0 f x s v w))


def c85_4 (f x s v w : ℝ) : ℝ := ((c84_3 f x s v w)*(c81_1 f x s v w)) + ((c84_4 f x s v w)*(c81_0 f x s v w))


def c85_5 (f x s v w : ℝ) : ℝ := ((c84_4 f x s v w)*(c81_1 f x s v w)) + ((c84_5 f x s v w)*(c81_0 f x s v w))


def c85_6 (f x s v w : ℝ) : ℝ := ((c84_5 f x s v w)*(c81_1 f x s v w))


def c85_7 (f x s v w : ℝ) : ℝ := ((c84_0 f x s v w)*(c81_2 f x s v w)) + ((c84_6 f x s v w)*(c81_0 f x s v w))


def c85_8 (f x s v w : ℝ) : ℝ := ((c84_1 f x s v w)*(c81_2 f x s v w)) + ((c84_7 f x s v w)*(c81_0 f x s v w)) + ((c84_0 f x s v w)*(c81_3 f x s v w)) + ((c84_6 f x s v w)*(c81_1 f x s v w))


def c85_9 (f x s v w : ℝ) : ℝ := ((c84_2 f x s v w)*(c81_2 f x s v w)) + ((c84_1 f x s v w)*(c81_3 f x s v w)) + ((c84_8 f x s v w)*(c81_0 f x s v w)) + ((c84_7 f x s v w)*(c81_1 f x s v w))


def c85_10 (f x s v w : ℝ) : ℝ := ((c84_2 f x s v w)*(c81_3 f x s v w)) + ((c84_8 f x s v w)*(c81_1 f x s v w)) + ((c84_3 f x s v w)*(c81_2 f x s v w)) + ((c84_9 f x s v w)*(c81_0 f x s v w))


def c85_11 (f x s v w : ℝ) : ℝ := ((c84_3 f x s v w)*(c81_3 f x s v w)) + ((c84_9 f x s v w)*(c81_1 f x s v w)) + ((c84_4 f x s v w)*(c81_2 f x s v w)) + ((c84_10 f x s v w)*(c81_0 f x s v w))


def c85_12 (f x s v w : ℝ) : ℝ := ((c84_4 f x s v w)*(c81_3 f x s v w)) + ((c84_10 f x s v w)*(c81_1 f x s v w)) + ((c84_5 f x s v w)*(c81_2 f x s v w)) + ((c84_11 f x s v w)*(c81_0 f x s v w))


def c85_13 (f x s v w : ℝ) : ℝ := ((c84_5 f x s v w)*(c81_3 f x s v w)) + ((c84_11 f x s v w)*(c81_1 f x s v w))


def c85_14 (f x s v w : ℝ) : ℝ := ((c84_6 f x s v w)*(c81_2 f x s v w)) + ((c84_12 f x s v w)*(c81_0 f x s v w))


def c85_15 (f x s v w : ℝ) : ℝ := ((c84_7 f x s v w)*(c81_2 f x s v w)) + ((c84_13 f x s v w)*(c81_0 f x s v w)) + ((c84_6 f x s v w)*(c81_3 f x s v w)) + ((c84_12 f x s v w)*(c81_1 f x s v w))


def c85_16 (f x s v w : ℝ) : ℝ := ((c84_8 f x s v w)*(c81_2 f x s v w)) + ((c84_7 f x s v w)*(c81_3 f x s v w)) + ((c84_14 f x s v w)*(c81_0 f x s v w)) + ((c84_13 f x s v w)*(c81_1 f x s v w))


def c85_17 (f x s v w : ℝ) : ℝ := ((c84_8 f x s v w)*(c81_3 f x s v w)) + ((c84_9 f x s v w)*(c81_2 f x s v w)) + ((c84_14 f x s v w)*(c81_1 f x s v w)) + ((c84_15 f x s v w)*(c81_0 f x s v w))


def c85_18 (f x s v w : ℝ) : ℝ := ((c84_9 f x s v w)*(c81_3 f x s v w)) + ((c84_10 f x s v w)*(c81_2 f x s v w)) + ((c84_15 f x s v w)*(c81_1 f x s v w)) + ((c84_16 f x s v w)*(c81_0 f x s v w))


def c85_19 (f x s v w : ℝ) : ℝ := ((c84_10 f x s v w)*(c81_3 f x s v w)) + ((c84_16 f x s v w)*(c81_1 f x s v w)) + ((c84_11 f x s v w)*(c81_2 f x s v w)) + ((c84_17 f x s v w)*(c81_0 f x s v w))


def c85_20 (f x s v w : ℝ) : ℝ := ((c84_11 f x s v w)*(c81_3 f x s v w)) + ((c84_17 f x s v w)*(c81_1 f x s v w))


def c85_21 (f x s v w : ℝ) : ℝ := ((c84_12 f x s v w)*(c81_2 f x s v w))


def c85_22 (f x s v w : ℝ) : ℝ := ((c84_13 f x s v w)*(c81_2 f x s v w)) + ((c84_12 f x s v w)*(c81_3 f x s v w))


def c85_23 (f x s v w : ℝ) : ℝ := ((c84_14 f x s v w)*(c81_2 f x s v w)) + ((c84_13 f x s v w)*(c81_3 f x s v w))


def c85_24 (f x s v w : ℝ) : ℝ := ((c84_14 f x s v w)*(c81_3 f x s v w)) + ((c84_15 f x s v w)*(c81_2 f x s v w))


def c85_25 (f x s v w : ℝ) : ℝ := ((c84_15 f x s v w)*(c81_3 f x s v w)) + ((c84_16 f x s v w)*(c81_2 f x s v w))


def c85_26 (f x s v w : ℝ) : ℝ := ((c84_16 f x s v w)*(c81_3 f x s v w)) + ((c84_17 f x s v w)*(c81_2 f x s v w))


def c85_27 (f x s v w : ℝ) : ℝ := ((c84_17 f x s v w)*(c81_3 f x s v w))


def c85_28 (f x s v w : ℝ) : ℝ := ((c84_18 f x s v w)*(c81_0 f x s v w))


def c85_29 (f x s v w : ℝ) : ℝ := ((c84_19 f x s v w)*(c81_0 f x s v w)) + ((c84_18 f x s v w)*(c81_1 f x s v w))


def c85_30 (f x s v w : ℝ) : ℝ := ((c84_19 f x s v w)*(c81_1 f x s v w)) + ((c84_20 f x s v w)*(c81_0 f x s v w))


def c85_31 (f x s v w : ℝ) : ℝ := ((c84_20 f x s v w)*(c81_1 f x s v w)) + ((c84_21 f x s v w)*(c81_0 f x s v w))


def c85_32 (f x s v w : ℝ) : ℝ := ((c84_21 f x s v w)*(c81_1 f x s v w)) + ((c84_22 f x s v w)*(c81_0 f x s v w))


def c85_33 (f x s v w : ℝ) : ℝ := ((c84_22 f x s v w)*(c81_1 f x s v w))


def c85_34 (f x s v w : ℝ) : ℝ := ((c84_18 f x s v w)*(c81_2 f x s v w)) + ((c84_23 f x s v w)*(c81_0 f x s v w))


def c85_35 (f x s v w : ℝ) : ℝ := ((c84_19 f x s v w)*(c81_2 f x s v w)) + ((c84_24 f x s v w)*(c81_0 f x s v w)) + ((c84_18 f x s v w)*(c81_3 f x s v w)) + ((c84_23 f x s v w)*(c81_1 f x s v w))


def c85_36 (f x s v w : ℝ) : ℝ := ((c84_19 f x s v w)*(c81_3 f x s v w)) + ((c84_20 f x s v w)*(c81_2 f x s v w)) + ((c84_24 f x s v w)*(c81_1 f x s v w)) + ((c84_25 f x s v w)*(c81_0 f x s v w))


def c85_37 (f x s v w : ℝ) : ℝ := ((c84_20 f x s v w)*(c81_3 f x s v w)) + ((c84_21 f x s v w)*(c81_2 f x s v w)) + ((c84_25 f x s v w)*(c81_1 f x s v w)) + ((c84_26 f x s v w)*(c81_0 f x s v w))


def c85_38 (f x s v w : ℝ) : ℝ := ((c84_21 f x s v w)*(c81_3 f x s v w)) + ((c84_26 f x s v w)*(c81_1 f x s v w)) + ((c84_22 f x s v w)*(c81_2 f x s v w)) + ((c84_27 f x s v w)*(c81_0 f x s v w))


def c85_39 (f x s v w : ℝ) : ℝ := ((c84_22 f x s v w)*(c81_3 f x s v w)) + ((c84_27 f x s v w)*(c81_1 f x s v w))


def c85_40 (f x s v w : ℝ) : ℝ := ((c84_23 f x s v w)*(c81_2 f x s v w))


def c85_41 (f x s v w : ℝ) : ℝ := ((c84_24 f x s v w)*(c81_2 f x s v w)) + ((c84_23 f x s v w)*(c81_3 f x s v w))


def c85_42 (f x s v w : ℝ) : ℝ := ((c84_24 f x s v w)*(c81_3 f x s v w)) + ((c84_25 f x s v w)*(c81_2 f x s v w))


def c85_43 (f x s v w : ℝ) : ℝ := ((c84_25 f x s v w)*(c81_3 f x s v w)) + ((c84_26 f x s v w)*(c81_2 f x s v w))


def c85_44 (f x s v w : ℝ) : ℝ := ((c84_26 f x s v w)*(c81_3 f x s v w)) + ((c84_27 f x s v w)*(c81_2 f x s v w))


def c85_45 (f x s v w : ℝ) : ℝ := ((c84_27 f x s v w)*(c81_3 f x s v w))


def c85_46 (f x s v w : ℝ) : ℝ := ((c84_28 f x s v w)*(c81_0 f x s v w))


def c85_47 (f x s v w : ℝ) : ℝ := ((c84_28 f x s v w)*(c81_1 f x s v w)) + ((c84_29 f x s v w)*(c81_0 f x s v w))


def c85_48 (f x s v w : ℝ) : ℝ := ((c84_29 f x s v w)*(c81_1 f x s v w)) + ((c84_30 f x s v w)*(c81_0 f x s v w))


def c85_49 (f x s v w : ℝ) : ℝ := ((c84_30 f x s v w)*(c81_1 f x s v w)) + ((c84_31 f x s v w)*(c81_0 f x s v w))


def c85_50 (f x s v w : ℝ) : ℝ := ((c84_31 f x s v w)*(c81_1 f x s v w))


def c85_51 (f x s v w : ℝ) : ℝ := ((c84_28 f x s v w)*(c81_2 f x s v w))


def c85_52 (f x s v w : ℝ) : ℝ := ((c84_28 f x s v w)*(c81_3 f x s v w)) + ((c84_29 f x s v w)*(c81_2 f x s v w))


def c85_53 (f x s v w : ℝ) : ℝ := ((c84_29 f x s v w)*(c81_3 f x s v w)) + ((c84_30 f x s v w)*(c81_2 f x s v w))


def c85_54 (f x s v w : ℝ) : ℝ := ((c84_30 f x s v w)*(c81_3 f x s v w)) + ((c84_31 f x s v w)*(c81_2 f x s v w))


def c85_55 (f x s v w : ℝ) : ℝ := ((c84_31 f x s v w)*(c81_3 f x s v w))


def c85_56 (f x s v w : ℝ) : ℝ := ((c84_32 f x s v w)*(c81_0 f x s v w))


def c85_57 (f x s v w : ℝ) : ℝ := ((c84_33 f x s v w)*(c81_0 f x s v w)) + ((c84_32 f x s v w)*(c81_1 f x s v w))


def c85_58 (f x s v w : ℝ) : ℝ := ((c84_33 f x s v w)*(c81_1 f x s v w)) + ((c84_34 f x s v w)*(c81_0 f x s v w))


def c85_59 (f x s v w : ℝ) : ℝ := ((c84_34 f x s v w)*(c81_1 f x s v w)) + ((c84_35 f x s v w)*(c81_0 f x s v w))


def c85_60 (f x s v w : ℝ) : ℝ := ((c84_35 f x s v w)*(c81_1 f x s v w)) + ((c84_36 f x s v w)*(c81_0 f x s v w))


def c85_61 (f x s v w : ℝ) : ℝ := ((c84_36 f x s v w)*(c81_1 f x s v w))


def c85_62 (f x s v w : ℝ) : ℝ := ((c84_32 f x s v w)*(c81_2 f x s v w)) + ((c84_37 f x s v w)*(c81_0 f x s v w))


def c85_63 (f x s v w : ℝ) : ℝ := ((c84_33 f x s v w)*(c81_2 f x s v w)) + ((c84_38 f x s v w)*(c81_0 f x s v w)) + ((c84_32 f x s v w)*(c81_3 f x s v w)) + ((c84_37 f x s v w)*(c81_1 f x s v w))


def c85_64 (f x s v w : ℝ) : ℝ := ((c84_33 f x s v w)*(c81_3 f x s v w)) + ((c84_38 f x s v w)*(c81_1 f x s v w)) + ((c84_34 f x s v w)*(c81_2 f x s v w)) + ((c84_39 f x s v w)*(c81_0 f x s v w))


def c85_65 (f x s v w : ℝ) : ℝ := ((c84_34 f x s v w)*(c81_3 f x s v w)) + ((c84_39 f x s v w)*(c81_1 f x s v w)) + ((c84_35 f x s v w)*(c81_2 f x s v w)) + ((c84_40 f x s v w)*(c81_0 f x s v w))


def c85_66 (f x s v w : ℝ) : ℝ := ((c84_35 f x s v w)*(c81_3 f x s v w)) + ((c84_40 f x s v w)*(c81_1 f x s v w)) + ((c84_36 f x s v w)*(c81_2 f x s v w)) + ((c84_41 f x s v w)*(c81_0 f x s v w))


def c85_67 (f x s v w : ℝ) : ℝ := ((c84_36 f x s v w)*(c81_3 f x s v w)) + ((c84_41 f x s v w)*(c81_1 f x s v w))


def c85_68 (f x s v w : ℝ) : ℝ := ((c84_37 f x s v w)*(c81_2 f x s v w)) + ((c84_42 f x s v w)*(c81_0 f x s v w))


def c85_69 (f x s v w : ℝ) : ℝ := ((c84_38 f x s v w)*(c81_2 f x s v w)) + ((c84_43 f x s v w)*(c81_0 f x s v w)) + ((c84_37 f x s v w)*(c81_3 f x s v w)) + ((c84_42 f x s v w)*(c81_1 f x s v w))


def c85_70 (f x s v w : ℝ) : ℝ := ((c84_38 f x s v w)*(c81_3 f x s v w)) + ((c84_39 f x s v w)*(c81_2 f x s v w)) + ((c84_43 f x s v w)*(c81_1 f x s v w)) + ((c84_44 f x s v w)*(c81_0 f x s v w))


def c85_71 (f x s v w : ℝ) : ℝ := ((c84_39 f x s v w)*(c81_3 f x s v w)) + ((c84_40 f x s v w)*(c81_2 f x s v w)) + ((c84_44 f x s v w)*(c81_1 f x s v w)) + ((c84_45 f x s v w)*(c81_0 f x s v w))


def c85_72 (f x s v w : ℝ) : ℝ := ((c84_40 f x s v w)*(c81_3 f x s v w)) + ((c84_45 f x s v w)*(c81_1 f x s v w)) + ((c84_41 f x s v w)*(c81_2 f x s v w)) + ((c84_46 f x s v w)*(c81_0 f x s v w))


def c85_73 (f x s v w : ℝ) : ℝ := ((c84_41 f x s v w)*(c81_3 f x s v w)) + ((c84_46 f x s v w)*(c81_1 f x s v w))


def c85_74 (f x s v w : ℝ) : ℝ := ((c84_42 f x s v w)*(c81_2 f x s v w))


def c85_75 (f x s v w : ℝ) : ℝ := ((c84_43 f x s v w)*(c81_2 f x s v w)) + ((c84_42 f x s v w)*(c81_3 f x s v w))


def c85_76 (f x s v w : ℝ) : ℝ := ((c84_43 f x s v w)*(c81_3 f x s v w)) + ((c84_44 f x s v w)*(c81_2 f x s v w))


def c85_77 (f x s v w : ℝ) : ℝ := ((c84_44 f x s v w)*(c81_3 f x s v w)) + ((c84_45 f x s v w)*(c81_2 f x s v w))


def c85_78 (f x s v w : ℝ) : ℝ := ((c84_45 f x s v w)*(c81_3 f x s v w)) + ((c84_46 f x s v w)*(c81_2 f x s v w))


def c85_79 (f x s v w : ℝ) : ℝ := ((c84_46 f x s v w)*(c81_3 f x s v w))


def c85_80 (f x s v w : ℝ) : ℝ := ((c84_47 f x s v w)*(c81_0 f x s v w))


def c85_81 (f x s v w : ℝ) : ℝ := ((c84_47 f x s v w)*(c81_1 f x s v w)) + ((c84_48 f x s v w)*(c81_0 f x s v w))


def c85_82 (f x s v w : ℝ) : ℝ := ((c84_48 f x s v w)*(c81_1 f x s v w)) + ((c84_49 f x s v w)*(c81_0 f x s v w))


def c85_83 (f x s v w : ℝ) : ℝ := ((c84_49 f x s v w)*(c81_1 f x s v w)) + ((c84_50 f x s v w)*(c81_0 f x s v w))


def c85_84 (f x s v w : ℝ) : ℝ := ((c84_50 f x s v w)*(c81_1 f x s v w))


def c85_85 (f x s v w : ℝ) : ℝ := ((c84_47 f x s v w)*(c81_2 f x s v w)) + ((c84_51 f x s v w)*(c81_0 f x s v w))


def c85_86 (f x s v w : ℝ) : ℝ := ((c84_47 f x s v w)*(c81_3 f x s v w)) + ((c84_48 f x s v w)*(c81_2 f x s v w)) + ((c84_51 f x s v w)*(c81_1 f x s v w)) + ((c84_52 f x s v w)*(c81_0 f x s v w))


def c85_87 (f x s v w : ℝ) : ℝ := ((c84_48 f x s v w)*(c81_3 f x s v w)) + ((c84_49 f x s v w)*(c81_2 f x s v w)) + ((c84_52 f x s v w)*(c81_1 f x s v w)) + ((c84_53 f x s v w)*(c81_0 f x s v w))


def c85_88 (f x s v w : ℝ) : ℝ := ((c84_49 f x s v w)*(c81_3 f x s v w)) + ((c84_53 f x s v w)*(c81_1 f x s v w)) + ((c84_50 f x s v w)*(c81_2 f x s v w)) + ((c84_54 f x s v w)*(c81_0 f x s v w))


def c85_89 (f x s v w : ℝ) : ℝ := ((c84_50 f x s v w)*(c81_3 f x s v w)) + ((c84_54 f x s v w)*(c81_1 f x s v w))


def c85_90 (f x s v w : ℝ) : ℝ := ((c84_51 f x s v w)*(c81_2 f x s v w))


def c85_91 (f x s v w : ℝ) : ℝ := ((c84_51 f x s v w)*(c81_3 f x s v w)) + ((c84_52 f x s v w)*(c81_2 f x s v w))


def c85_92 (f x s v w : ℝ) : ℝ := ((c84_52 f x s v w)*(c81_3 f x s v w)) + ((c84_53 f x s v w)*(c81_2 f x s v w))


def c85_93 (f x s v w : ℝ) : ℝ := ((c84_53 f x s v w)*(c81_3 f x s v w)) + ((c84_54 f x s v w)*(c81_2 f x s v w))


def c85_94 (f x s v w : ℝ) : ℝ := ((c84_54 f x s v w)*(c81_3 f x s v w))


def c85_95 (f x s v w : ℝ) : ℝ := ((c84_55 f x s v w)*(c81_0 f x s v w))


def c85_96 (f x s v w : ℝ) : ℝ := ((c84_55 f x s v w)*(c81_1 f x s v w)) + ((c84_56 f x s v w)*(c81_0 f x s v w))


def c85_97 (f x s v w : ℝ) : ℝ := ((c84_56 f x s v w)*(c81_1 f x s v w)) + ((c84_57 f x s v w)*(c81_0 f x s v w))


def c85_98 (f x s v w : ℝ) : ℝ := ((c84_57 f x s v w)*(c81_1 f x s v w)) + ((c84_58 f x s v w)*(c81_0 f x s v w))


def c85_99 (f x s v w : ℝ) : ℝ := ((c84_58 f x s v w)*(c81_1 f x s v w))


def c85_100 (f x s v w : ℝ) : ℝ := ((c84_55 f x s v w)*(c81_2 f x s v w)) + ((c84_59 f x s v w)*(c81_0 f x s v w))


def c85_101 (f x s v w : ℝ) : ℝ := ((c84_55 f x s v w)*(c81_3 f x s v w)) + ((c84_59 f x s v w)*(c81_1 f x s v w)) + ((c84_56 f x s v w)*(c81_2 f x s v w)) + ((c84_60 f x s v w)*(c81_0 f x s v w))


def c85_102 (f x s v w : ℝ) : ℝ := ((c84_56 f x s v w)*(c81_3 f x s v w)) + ((c84_60 f x s v w)*(c81_1 f x s v w)) + ((c84_57 f x s v w)*(c81_2 f x s v w)) + ((c84_61 f x s v w)*(c81_0 f x s v w))


def c85_103 (f x s v w : ℝ) : ℝ := ((c84_57 f x s v w)*(c81_3 f x s v w)) + ((c84_61 f x s v w)*(c81_1 f x s v w)) + ((c84_58 f x s v w)*(c81_2 f x s v w)) + ((c84_62 f x s v w)*(c81_0 f x s v w))


def c85_104 (f x s v w : ℝ) : ℝ := ((c84_58 f x s v w)*(c81_3 f x s v w)) + ((c84_62 f x s v w)*(c81_1 f x s v w))


def c85_105 (f x s v w : ℝ) : ℝ := ((c84_59 f x s v w)*(c81_2 f x s v w)) + ((c84_63 f x s v w)*(c81_0 f x s v w))


def c85_106 (f x s v w : ℝ) : ℝ := ((c84_59 f x s v w)*(c81_3 f x s v w)) + ((c84_60 f x s v w)*(c81_2 f x s v w)) + ((c84_63 f x s v w)*(c81_1 f x s v w)) + ((c84_64 f x s v w)*(c81_0 f x s v w))


def c85_107 (f x s v w : ℝ) : ℝ := ((c84_60 f x s v w)*(c81_3 f x s v w)) + ((c84_61 f x s v w)*(c81_2 f x s v w)) + ((c84_64 f x s v w)*(c81_1 f x s v w)) + ((c84_65 f x s v w)*(c81_0 f x s v w))


def c85_108 (f x s v w : ℝ) : ℝ := ((c84_61 f x s v w)*(c81_3 f x s v w)) + ((c84_65 f x s v w)*(c81_1 f x s v w)) + ((c84_62 f x s v w)*(c81_2 f x s v w)) + ((c84_66 f x s v w)*(c81_0 f x s v w))


def c85_109 (f x s v w : ℝ) : ℝ := ((c84_62 f x s v w)*(c81_3 f x s v w)) + ((c84_66 f x s v w)*(c81_1 f x s v w))


def c85_110 (f x s v w : ℝ) : ℝ := ((c84_63 f x s v w)*(c81_2 f x s v w))


def c85_111 (f x s v w : ℝ) : ℝ := ((c84_63 f x s v w)*(c81_3 f x s v w)) + ((c84_64 f x s v w)*(c81_2 f x s v w))


def c85_112 (f x s v w : ℝ) : ℝ := ((c84_64 f x s v w)*(c81_3 f x s v w)) + ((c84_65 f x s v w)*(c81_2 f x s v w))


def c85_113 (f x s v w : ℝ) : ℝ := ((c84_65 f x s v w)*(c81_3 f x s v w)) + ((c84_66 f x s v w)*(c81_2 f x s v w))


def c85_114 (f x s v w : ℝ) : ℝ := ((c84_66 f x s v w)*(c81_3 f x s v w))


def p85 (a E f x y z s v w : ℝ) : ℝ := (c85_0 f x s v w)*(1) + (c85_1 f x s v w)*(y) + (c85_2 f x s v w)*(y^2) + (c85_3 f x s v w)*(y^3) + (c85_4 f x s v w)*(y^4) + (c85_5 f x s v w)*(y^5) + (c85_6 f x s v w)*(y^6) + (c85_7 f x s v w)*(E) + (c85_8 f x s v w)*(E*y) + (c85_9 f x s v w)*(E*y^2) + (c85_10 f x s v w)*(E*y^3) + (c85_11 f x s v w)*(E*y^4) + (c85_12 f x s v w)*(E*y^5) + (c85_13 f x s v w)*(E*y^6) + (c85_14 f x s v w)*(E^2) + (c85_15 f x s v w)*(E^2*y) + (c85_16 f x s v w)*(E^2*y^2) + (c85_17 f x s v w)*(E^2*y^3) + (c85_18 f x s v w)*(E^2*y^4) + (c85_19 f x s v w)*(E^2*y^5) + (c85_20 f x s v w)*(E^2*y^6) + (c85_21 f x s v w)*(E^3) + (c85_22 f x s v w)*(E^3*y) + (c85_23 f x s v w)*(E^3*y^2) + (c85_24 f x s v w)*(E^3*y^3) + (c85_25 f x s v w)*(E^3*y^4) + (c85_26 f x s v w)*(E^3*y^5) + (c85_27 f x s v w)*(E^3*y^6) + (c85_28 f x s v w)*(z*y) + (c85_29 f x s v w)*(z*y^2) + (c85_30 f x s v w)*(z*y^3) + (c85_31 f x s v w)*(z*y^4) + (c85_32 f x s v w)*(z*y^5) + (c85_33 f x s v w)*(z*y^6) + (c85_34 f x s v w)*(z*E*y) + (c85_35 f x s v w)*(z*E*y^2) + (c85_36 f x s v w)*(z*E*y^3) + (c85_37 f x s v w)*(z*E*y^4) + (c85_38 f x s v w)*(z*E*y^5) + (c85_39 f x s v w)*(z*E*y^6) + (c85_40 f x s v w)*(z*E^2*y) + (c85_41 f x s v w)*(z*E^2*y^2) + (c85_42 f x s v w)*(z*E^2*y^3) + (c85_43 f x s v w)*(z*E^2*y^4) + (c85_44 f x s v w)*(z*E^2*y^5) + (c85_45 f x s v w)*(z*E^2*y^6) + (c85_46 f x s v w)*(z^2*y^2) + (c85_47 f x s v w)*(z^2*y^3) + (c85_48 f x s v w)*(z^2*y^4) + (c85_49 f x s v w)*(z^2*y^5) + (c85_50 f x s v w)*(z^2*y^6) + (c85_51 f x s v w)*(z^2*E*y^2) + (c85_52 f x s v w)*(z^2*E*y^3) + (c85_53 f x s v w)*(z^2*E*y^4) + (c85_54 f x s v w)*(z^2*E*y^5) + (c85_55 f x s v w)*(z^2*E*y^6) + (c85_56 f x s v w)*(a*y) + (c85_57 f x s v w)*(a*y^2) + (c85_58 f x s v w)*(a*y^3) + (c85_59 f x s v w)*(a*y^4) + (c85_60 f x s v w)*(a*y^5) + (c85_61 f x s v w)*(a*y^6) + (c85_62 f x s v w)*(a*E*y) + (c85_63 f x s v w)*(a*E*y^2) + (c85_64 f x s v w)*(a*E*y^3) + (c85_65 f x s v w)*(a*E*y^4) + (c85_66 f x s v w)*(a*E*y^5) + (c85_67 f x s v w)*(a*E*y^6) + (c85_68 f x s v w)*(a*E^2*y) + (c85_69 f x s v w)*(a*E^2*y^2) + (c85_70 f x s v w)*(a*E^2*y^3) + (c85_71 f x s v w)*(a*E^2*y^4) + (c85_72 f x s v w)*(a*E^2*y^5) + (c85_73 f x s v w)*(a*E^2*y^6) + (c85_74 f x s v w)*(a*E^3*y) + (c85_75 f x s v w)*(a*E^3*y^2) + (c85_76 f x s v w)*(a*E^3*y^3) + (c85_77 f x s v w)*(a*E^3*y^4) + (c85_78 f x s v w)*(a*E^3*y^5) + (c85_79 f x s v w)*(a*E^3*y^6) + (c85_80 f x s v w)*(a*z*y^2) + (c85_81 f x s v w)*(a*z*y^3) + (c85_82 f x s v w)*(a*z*y^4) + (c85_83 f x s v w)*(a*z*y^5) + (c85_84 f x s v w)*(a*z*y^6) + (c85_85 f x s v w)*(a*z*E*y^2) + (c85_86 f x s v w)*(a*z*E*y^3) + (c85_87 f x s v w)*(a*z*E*y^4) + (c85_88 f x s v w)*(a*z*E*y^5) + (c85_89 f x s v w)*(a*z*E*y^6) + (c85_90 f x s v w)*(a*z*E^2*y^2) + (c85_91 f x s v w)*(a*z*E^2*y^3) + (c85_92 f x s v w)*(a*z*E^2*y^4) + (c85_93 f x s v w)*(a*z*E^2*y^5) + (c85_94 f x s v w)*(a*z*E^2*y^6) + (c85_95 f x s v w)*(a^2*y^2) + (c85_96 f x s v w)*(a^2*y^3) + (c85_97 f x s v w)*(a^2*y^4) + (c85_98 f x s v w)*(a^2*y^5) + (c85_99 f x s v w)*(a^2*y^6) + (c85_100 f x s v w)*(a^2*E*y^2) + (c85_101 f x s v w)*(a^2*E*y^3) + (c85_102 f x s v w)*(a^2*E*y^4) + (c85_103 f x s v w)*(a^2*E*y^5) + (c85_104 f x s v w)*(a^2*E*y^6) + (c85_105 f x s v w)*(a^2*E^2*y^2) + (c85_106 f x s v w)*(a^2*E^2*y^3) + (c85_107 f x s v w)*(a^2*E^2*y^4) + (c85_108 f x s v w)*(a^2*E^2*y^5) + (c85_109 f x s v w)*(a^2*E^2*y^6) + (c85_110 f x s v w)*(a^2*E^3*y^2) + (c85_111 f x s v w)*(a^2*E^3*y^3) + (c85_112 f x s v w)*(a^2*E^3*y^4) + (c85_113 f x s v w)*(a^2*E^3*y^5) + (c85_114 f x s v w)*(a^2*E^3*y^6)


def b86 (f x s v w : ℝ) : ℝ := (b2 f x s v w) * (b2 f x s v w)


def n87 (a E f x y z s v w : ℝ) : ℝ := (b86 f x s v w) * (n4 a E f x y z s v w)


def c87_0 (f x s v w : ℝ) : ℝ := ((b86 f x s v w)*(c4_0 f x s v w))


def p87 (a E f x y z s v w : ℝ) : ℝ := (c87_0 f x s v w)*(y)


def n88 (a E f x y z s v w : ℝ) : ℝ := (n87 a E f x y z s v w) * (n13 a E f x y z s v w)


def c88_0 (f x s v w : ℝ) : ℝ := ((c87_0 f x s v w)*(c13_0 f x s v w))


def c88_1 (f x s v w : ℝ) : ℝ := ((c87_0 f x s v w)*(c13_1 f x s v w))


def p88 (a E f x y z s v w : ℝ) : ℝ := (c88_0 f x s v w)*(y) + (c88_1 f x s v w)*(y^2)


def n89 (a E f x y z s v w : ℝ) : ℝ := (n88 a E f x y z s v w) * (b16 f x s v w)


def c89_0 (f x s v w : ℝ) : ℝ := ((c88_0 f x s v w)*(b16 f x s v w))


def c89_1 (f x s v w : ℝ) : ℝ := ((c88_1 f x s v w)*(b16 f x s v w))


def p89 (a E f x y z s v w : ℝ) : ℝ := (c89_0 f x s v w)*(y) + (c89_1 f x s v w)*(y^2)


def n90 (a E f x y z s v w : ℝ) : ℝ := (n89 a E f x y z s v w) * (b7 f x s v w)


def c90_0 (f x s v w : ℝ) : ℝ := ((c89_0 f x s v w)*(b7 f x s v w))


def c90_1 (f x s v w : ℝ) : ℝ := ((c89_1 f x s v w)*(b7 f x s v w))


def p90 (a E f x y z s v w : ℝ) : ℝ := (c90_0 f x s v w)*(y) + (c90_1 f x s v w)*(y^2)


def n91 (a E f x y z s v w : ℝ) : ℝ := (n90 a E f x y z s v w) * (b15 f x s v w)


def c91_0 (f x s v w : ℝ) : ℝ := ((c90_0 f x s v w)*(b15 f x s v w))


def c91_1 (f x s v w : ℝ) : ℝ := ((c90_1 f x s v w)*(b15 f x s v w))


def p91 (a E f x y z s v w : ℝ) : ℝ := (c91_0 f x s v w)*(y) + (c91_1 f x s v w)*(y^2)


def n92 (a E f x y z s v w : ℝ) : ℝ := (n91 a E f x y z s v w) * (b14 f x s v w)


def c92_0 (f x s v w : ℝ) : ℝ := ((c91_0 f x s v w)*(b14 f x s v w))


def c92_1 (f x s v w : ℝ) : ℝ := ((c91_1 f x s v w)*(b14 f x s v w))


def p92 (a E f x y z s v w : ℝ) : ℝ := (c92_0 f x s v w)*(y) + (c92_1 f x s v w)*(y^2)


def n93 (a E f x y z s v w : ℝ) : ℝ := (n92 a E f x y z s v w) * (n1 a E f x y z s v w)


def c93_0 (f x s v w : ℝ) : ℝ := ((c92_0 f x s v w)*(c1_0 f x s v w))


def c93_1 (f x s v w : ℝ) : ℝ := ((c92_1 f x s v w)*(c1_0 f x s v w))


def p93 (a E f x y z s v w : ℝ) : ℝ := (c93_0 f x s v w)*(E*y) + (c93_1 f x s v w)*(E*y^2)


def n94 (a E f x y z s v w : ℝ) : ℝ := (n93 a E f x y z s v w) * (n5 a E f x y z s v w)


def c94_0 (f x s v w : ℝ) : ℝ := ((c93_0 f x s v w)*(c5_0 f x s v w))


def c94_1 (f x s v w : ℝ) : ℝ := ((c93_1 f x s v w)*(c5_0 f x s v w))


def p94 (a E f x y z s v w : ℝ) : ℝ := (c94_0 f x s v w)*(z*E*y) + (c94_1 f x s v w)*(z*E*y^2)


def n95 (a E f x y z s v w : ℝ) : ℝ := (n94 a E f x y z s v w) * (n68 a E f x y z s v w)


def c95_0 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_0 f x s v w))


def c95_1 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_1 f x s v w)) + ((c94_1 f x s v w)*(c68_0 f x s v w))


def c95_2 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_2 f x s v w)) + ((c94_1 f x s v w)*(c68_1 f x s v w))


def c95_3 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_3 f x s v w)) + ((c94_1 f x s v w)*(c68_2 f x s v w))


def c95_4 (f x s v w : ℝ) : ℝ := ((c94_1 f x s v w)*(c68_3 f x s v w))


def c95_5 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_4 f x s v w))


def c95_6 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_5 f x s v w)) + ((c94_1 f x s v w)*(c68_4 f x s v w))


def c95_7 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_6 f x s v w)) + ((c94_1 f x s v w)*(c68_5 f x s v w))


def c95_8 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_7 f x s v w)) + ((c94_1 f x s v w)*(c68_6 f x s v w))


def c95_9 (f x s v w : ℝ) : ℝ := ((c94_1 f x s v w)*(c68_7 f x s v w))


def c95_10 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_8 f x s v w))


def c95_11 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_9 f x s v w)) + ((c94_1 f x s v w)*(c68_8 f x s v w))


def c95_12 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_10 f x s v w)) + ((c94_1 f x s v w)*(c68_9 f x s v w))


def c95_13 (f x s v w : ℝ) : ℝ := ((c94_1 f x s v w)*(c68_10 f x s v w))


def c95_14 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_11 f x s v w))


def c95_15 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_12 f x s v w)) + ((c94_1 f x s v w)*(c68_11 f x s v w))


def c95_16 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_13 f x s v w)) + ((c94_1 f x s v w)*(c68_12 f x s v w))


def c95_17 (f x s v w : ℝ) : ℝ := ((c94_1 f x s v w)*(c68_13 f x s v w))


def c95_18 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_14 f x s v w))


def c95_19 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_15 f x s v w)) + ((c94_1 f x s v w)*(c68_14 f x s v w))


def c95_20 (f x s v w : ℝ) : ℝ := ((c94_0 f x s v w)*(c68_16 f x s v w)) + ((c94_1 f x s v w)*(c68_15 f x s v w))


def c95_21 (f x s v w : ℝ) : ℝ := ((c94_1 f x s v w)*(c68_16 f x s v w))


def p95 (a E f x y z s v w : ℝ) : ℝ := (c95_0 f x s v w)*(z*E*y) + (c95_1 f x s v w)*(z*E*y^2) + (c95_2 f x s v w)*(z*E*y^3) + (c95_3 f x s v w)*(z*E*y^4) + (c95_4 f x s v w)*(z*E*y^5) + (c95_5 f x s v w)*(z*E^2*y) + (c95_6 f x s v w)*(z*E^2*y^2) + (c95_7 f x s v w)*(z*E^2*y^3) + (c95_8 f x s v w)*(z*E^2*y^4) + (c95_9 f x s v w)*(z*E^2*y^5) + (c95_10 f x s v w)*(z^2*E*y^2) + (c95_11 f x s v w)*(z^2*E*y^3) + (c95_12 f x s v w)*(z^2*E*y^4) + (c95_13 f x s v w)*(z^2*E*y^5) + (c95_14 f x s v w)*(a*z*E*y^2) + (c95_15 f x s v w)*(a*z*E*y^3) + (c95_16 f x s v w)*(a*z*E*y^4) + (c95_17 f x s v w)*(a*z*E*y^5) + (c95_18 f x s v w)*(a*z*E^2*y^2) + (c95_19 f x s v w)*(a*z*E^2*y^3) + (c95_20 f x s v w)*(a*z*E^2*y^4) + (c95_21 f x s v w)*(a*z*E^2*y^5)


def n96 (a E f x y z s v w : ℝ) : ℝ := (-(n95 a E f x y z s v w))


def c96_0 (f x s v w : ℝ) : ℝ := (-(c95_0 f x s v w))


def c96_1 (f x s v w : ℝ) : ℝ := (-(c95_1 f x s v w))


def c96_2 (f x s v w : ℝ) : ℝ := (-(c95_2 f x s v w))


def c96_3 (f x s v w : ℝ) : ℝ := (-(c95_3 f x s v w))


def c96_4 (f x s v w : ℝ) : ℝ := (-(c95_4 f x s v w))


def c96_5 (f x s v w : ℝ) : ℝ := (-(c95_5 f x s v w))


def c96_6 (f x s v w : ℝ) : ℝ := (-(c95_6 f x s v w))


def c96_7 (f x s v w : ℝ) : ℝ := (-(c95_7 f x s v w))


def c96_8 (f x s v w : ℝ) : ℝ := (-(c95_8 f x s v w))


def c96_9 (f x s v w : ℝ) : ℝ := (-(c95_9 f x s v w))


def c96_10 (f x s v w : ℝ) : ℝ := (-(c95_10 f x s v w))


def c96_11 (f x s v w : ℝ) : ℝ := (-(c95_11 f x s v w))


def c96_12 (f x s v w : ℝ) : ℝ := (-(c95_12 f x s v w))


def c96_13 (f x s v w : ℝ) : ℝ := (-(c95_13 f x s v w))


def c96_14 (f x s v w : ℝ) : ℝ := (-(c95_14 f x s v w))


def c96_15 (f x s v w : ℝ) : ℝ := (-(c95_15 f x s v w))


def c96_16 (f x s v w : ℝ) : ℝ := (-(c95_16 f x s v w))


def c96_17 (f x s v w : ℝ) : ℝ := (-(c95_17 f x s v w))


def c96_18 (f x s v w : ℝ) : ℝ := (-(c95_18 f x s v w))


def c96_19 (f x s v w : ℝ) : ℝ := (-(c95_19 f x s v w))


def c96_20 (f x s v w : ℝ) : ℝ := (-(c95_20 f x s v w))


def c96_21 (f x s v w : ℝ) : ℝ := (-(c95_21 f x s v w))


def p96 (a E f x y z s v w : ℝ) : ℝ := (c96_0 f x s v w)*(z*E*y) + (c96_1 f x s v w)*(z*E*y^2) + (c96_2 f x s v w)*(z*E*y^3) + (c96_3 f x s v w)*(z*E*y^4) + (c96_4 f x s v w)*(z*E*y^5) + (c96_5 f x s v w)*(z*E^2*y) + (c96_6 f x s v w)*(z*E^2*y^2) + (c96_7 f x s v w)*(z*E^2*y^3) + (c96_8 f x s v w)*(z*E^2*y^4) + (c96_9 f x s v w)*(z*E^2*y^5) + (c96_10 f x s v w)*(z^2*E*y^2) + (c96_11 f x s v w)*(z^2*E*y^3) + (c96_12 f x s v w)*(z^2*E*y^4) + (c96_13 f x s v w)*(z^2*E*y^5) + (c96_14 f x s v w)*(a*z*E*y^2) + (c96_15 f x s v w)*(a*z*E*y^3) + (c96_16 f x s v w)*(a*z*E*y^4) + (c96_17 f x s v w)*(a*z*E*y^5) + (c96_18 f x s v w)*(a*z*E^2*y^2) + (c96_19 f x s v w)*(a*z*E^2*y^3) + (c96_20 f x s v w)*(a*z*E^2*y^4) + (c96_21 f x s v w)*(a*z*E^2*y^5)


def n97 (a E f x y z s v w : ℝ) : ℝ := (n85 a E f x y z s v w) + (n96 a E f x y z s v w)


def c97_0 (f x s v w : ℝ) : ℝ := (c85_0 f x s v w)


def c97_1 (f x s v w : ℝ) : ℝ := (c85_1 f x s v w)


def c97_2 (f x s v w : ℝ) : ℝ := (c85_2 f x s v w)


def c97_3 (f x s v w : ℝ) : ℝ := (c85_3 f x s v w)


def c97_4 (f x s v w : ℝ) : ℝ := (c85_4 f x s v w)


def c97_5 (f x s v w : ℝ) : ℝ := (c85_5 f x s v w)


def c97_6 (f x s v w : ℝ) : ℝ := (c85_6 f x s v w)


def c97_7 (f x s v w : ℝ) : ℝ := (c85_7 f x s v w)


def c97_8 (f x s v w : ℝ) : ℝ := (c85_8 f x s v w)


def c97_9 (f x s v w : ℝ) : ℝ := (c85_9 f x s v w)


def c97_10 (f x s v w : ℝ) : ℝ := (c85_10 f x s v w)


def c97_11 (f x s v w : ℝ) : ℝ := (c85_11 f x s v w)


def c97_12 (f x s v w : ℝ) : ℝ := (c85_12 f x s v w)


def c97_13 (f x s v w : ℝ) : ℝ := (c85_13 f x s v w)


def c97_14 (f x s v w : ℝ) : ℝ := (c85_14 f x s v w)


def c97_15 (f x s v w : ℝ) : ℝ := (c85_15 f x s v w)


def c97_16 (f x s v w : ℝ) : ℝ := (c85_16 f x s v w)


def c97_17 (f x s v w : ℝ) : ℝ := (c85_17 f x s v w)


def c97_18 (f x s v w : ℝ) : ℝ := (c85_18 f x s v w)


def c97_19 (f x s v w : ℝ) : ℝ := (c85_19 f x s v w)


def c97_20 (f x s v w : ℝ) : ℝ := (c85_20 f x s v w)


def c97_21 (f x s v w : ℝ) : ℝ := (c85_21 f x s v w)


def c97_22 (f x s v w : ℝ) : ℝ := (c85_22 f x s v w)


def c97_23 (f x s v w : ℝ) : ℝ := (c85_23 f x s v w)


def c97_24 (f x s v w : ℝ) : ℝ := (c85_24 f x s v w)


def c97_25 (f x s v w : ℝ) : ℝ := (c85_25 f x s v w)


def c97_26 (f x s v w : ℝ) : ℝ := (c85_26 f x s v w)


def c97_27 (f x s v w : ℝ) : ℝ := (c85_27 f x s v w)


def c97_28 (f x s v w : ℝ) : ℝ := (c85_28 f x s v w)


def c97_29 (f x s v w : ℝ) : ℝ := (c85_29 f x s v w)


def c97_30 (f x s v w : ℝ) : ℝ := (c85_30 f x s v w)


def c97_31 (f x s v w : ℝ) : ℝ := (c85_31 f x s v w)


def c97_32 (f x s v w : ℝ) : ℝ := (c85_32 f x s v w)


def c97_33 (f x s v w : ℝ) : ℝ := (c85_33 f x s v w)


def c97_34 (f x s v w : ℝ) : ℝ := (c85_34 f x s v w) + (c96_0 f x s v w)


def c97_35 (f x s v w : ℝ) : ℝ := (c85_35 f x s v w) + (c96_1 f x s v w)


def c97_36 (f x s v w : ℝ) : ℝ := (c85_36 f x s v w) + (c96_2 f x s v w)


def c97_37 (f x s v w : ℝ) : ℝ := (c85_37 f x s v w) + (c96_3 f x s v w)


def c97_38 (f x s v w : ℝ) : ℝ := (c85_38 f x s v w) + (c96_4 f x s v w)


def c97_39 (f x s v w : ℝ) : ℝ := (c85_39 f x s v w)


def c97_40 (f x s v w : ℝ) : ℝ := (c85_40 f x s v w) + (c96_5 f x s v w)


def c97_41 (f x s v w : ℝ) : ℝ := (c85_41 f x s v w) + (c96_6 f x s v w)


def c97_42 (f x s v w : ℝ) : ℝ := (c85_42 f x s v w) + (c96_7 f x s v w)


def c97_43 (f x s v w : ℝ) : ℝ := (c85_43 f x s v w) + (c96_8 f x s v w)


def c97_44 (f x s v w : ℝ) : ℝ := (c85_44 f x s v w) + (c96_9 f x s v w)


def c97_45 (f x s v w : ℝ) : ℝ := (c85_45 f x s v w)


def c97_46 (f x s v w : ℝ) : ℝ := (c85_46 f x s v w)


def c97_47 (f x s v w : ℝ) : ℝ := (c85_47 f x s v w)


def c97_48 (f x s v w : ℝ) : ℝ := (c85_48 f x s v w)


def c97_49 (f x s v w : ℝ) : ℝ := (c85_49 f x s v w)


def c97_50 (f x s v w : ℝ) : ℝ := (c85_50 f x s v w)


def c97_51 (f x s v w : ℝ) : ℝ := (c85_51 f x s v w) + (c96_10 f x s v w)


def c97_52 (f x s v w : ℝ) : ℝ := (c85_52 f x s v w) + (c96_11 f x s v w)


def c97_53 (f x s v w : ℝ) : ℝ := (c85_53 f x s v w) + (c96_12 f x s v w)


def c97_54 (f x s v w : ℝ) : ℝ := (c85_54 f x s v w) + (c96_13 f x s v w)


def c97_55 (f x s v w : ℝ) : ℝ := (c85_55 f x s v w)


def c97_56 (f x s v w : ℝ) : ℝ := (c85_56 f x s v w)


def c97_57 (f x s v w : ℝ) : ℝ := (c85_57 f x s v w)


def c97_58 (f x s v w : ℝ) : ℝ := (c85_58 f x s v w)


def c97_59 (f x s v w : ℝ) : ℝ := (c85_59 f x s v w)


def c97_60 (f x s v w : ℝ) : ℝ := (c85_60 f x s v w)


def c97_61 (f x s v w : ℝ) : ℝ := (c85_61 f x s v w)


def c97_62 (f x s v w : ℝ) : ℝ := (c85_62 f x s v w)


def c97_63 (f x s v w : ℝ) : ℝ := (c85_63 f x s v w)


def c97_64 (f x s v w : ℝ) : ℝ := (c85_64 f x s v w)


def c97_65 (f x s v w : ℝ) : ℝ := (c85_65 f x s v w)


def c97_66 (f x s v w : ℝ) : ℝ := (c85_66 f x s v w)


def c97_67 (f x s v w : ℝ) : ℝ := (c85_67 f x s v w)


def c97_68 (f x s v w : ℝ) : ℝ := (c85_68 f x s v w)


def c97_69 (f x s v w : ℝ) : ℝ := (c85_69 f x s v w)


def c97_70 (f x s v w : ℝ) : ℝ := (c85_70 f x s v w)


def c97_71 (f x s v w : ℝ) : ℝ := (c85_71 f x s v w)


def c97_72 (f x s v w : ℝ) : ℝ := (c85_72 f x s v w)


def c97_73 (f x s v w : ℝ) : ℝ := (c85_73 f x s v w)


def c97_74 (f x s v w : ℝ) : ℝ := (c85_74 f x s v w)


def c97_75 (f x s v w : ℝ) : ℝ := (c85_75 f x s v w)


def c97_76 (f x s v w : ℝ) : ℝ := (c85_76 f x s v w)


def c97_77 (f x s v w : ℝ) : ℝ := (c85_77 f x s v w)


def c97_78 (f x s v w : ℝ) : ℝ := (c85_78 f x s v w)


def c97_79 (f x s v w : ℝ) : ℝ := (c85_79 f x s v w)


def c97_80 (f x s v w : ℝ) : ℝ := (c85_80 f x s v w)


def c97_81 (f x s v w : ℝ) : ℝ := (c85_81 f x s v w)


def c97_82 (f x s v w : ℝ) : ℝ := (c85_82 f x s v w)


def c97_83 (f x s v w : ℝ) : ℝ := (c85_83 f x s v w)


def c97_84 (f x s v w : ℝ) : ℝ := (c85_84 f x s v w)


def c97_85 (f x s v w : ℝ) : ℝ := (c85_85 f x s v w) + (c96_14 f x s v w)


def c97_86 (f x s v w : ℝ) : ℝ := (c85_86 f x s v w) + (c96_15 f x s v w)


def c97_87 (f x s v w : ℝ) : ℝ := (c85_87 f x s v w) + (c96_16 f x s v w)


def c97_88 (f x s v w : ℝ) : ℝ := (c85_88 f x s v w) + (c96_17 f x s v w)


def c97_89 (f x s v w : ℝ) : ℝ := (c85_89 f x s v w)


def c97_90 (f x s v w : ℝ) : ℝ := (c85_90 f x s v w) + (c96_18 f x s v w)


def c97_91 (f x s v w : ℝ) : ℝ := (c85_91 f x s v w) + (c96_19 f x s v w)


def c97_92 (f x s v w : ℝ) : ℝ := (c85_92 f x s v w) + (c96_20 f x s v w)


def c97_93 (f x s v w : ℝ) : ℝ := (c85_93 f x s v w) + (c96_21 f x s v w)


def c97_94 (f x s v w : ℝ) : ℝ := (c85_94 f x s v w)


def c97_95 (f x s v w : ℝ) : ℝ := (c85_95 f x s v w)


def c97_96 (f x s v w : ℝ) : ℝ := (c85_96 f x s v w)


def c97_97 (f x s v w : ℝ) : ℝ := (c85_97 f x s v w)


def c97_98 (f x s v w : ℝ) : ℝ := (c85_98 f x s v w)


def c97_99 (f x s v w : ℝ) : ℝ := (c85_99 f x s v w)


def c97_100 (f x s v w : ℝ) : ℝ := (c85_100 f x s v w)


def c97_101 (f x s v w : ℝ) : ℝ := (c85_101 f x s v w)


def c97_102 (f x s v w : ℝ) : ℝ := (c85_102 f x s v w)


def c97_103 (f x s v w : ℝ) : ℝ := (c85_103 f x s v w)


def c97_104 (f x s v w : ℝ) : ℝ := (c85_104 f x s v w)


def c97_105 (f x s v w : ℝ) : ℝ := (c85_105 f x s v w)


def c97_106 (f x s v w : ℝ) : ℝ := (c85_106 f x s v w)


def c97_107 (f x s v w : ℝ) : ℝ := (c85_107 f x s v w)


def c97_108 (f x s v w : ℝ) : ℝ := (c85_108 f x s v w)


def c97_109 (f x s v w : ℝ) : ℝ := (c85_109 f x s v w)


def c97_110 (f x s v w : ℝ) : ℝ := (c85_110 f x s v w)


def c97_111 (f x s v w : ℝ) : ℝ := (c85_111 f x s v w)


def c97_112 (f x s v w : ℝ) : ℝ := (c85_112 f x s v w)


def c97_113 (f x s v w : ℝ) : ℝ := (c85_113 f x s v w)


def c97_114 (f x s v w : ℝ) : ℝ := (c85_114 f x s v w)


def p97 (a E f x y z s v w : ℝ) : ℝ := (c97_0 f x s v w)*(1) + (c97_1 f x s v w)*(y) + (c97_2 f x s v w)*(y^2) + (c97_3 f x s v w)*(y^3) + (c97_4 f x s v w)*(y^4) + (c97_5 f x s v w)*(y^5) + (c97_6 f x s v w)*(y^6) + (c97_7 f x s v w)*(E) + (c97_8 f x s v w)*(E*y) + (c97_9 f x s v w)*(E*y^2) + (c97_10 f x s v w)*(E*y^3) + (c97_11 f x s v w)*(E*y^4) + (c97_12 f x s v w)*(E*y^5) + (c97_13 f x s v w)*(E*y^6) + (c97_14 f x s v w)*(E^2) + (c97_15 f x s v w)*(E^2*y) + (c97_16 f x s v w)*(E^2*y^2) + (c97_17 f x s v w)*(E^2*y^3) + (c97_18 f x s v w)*(E^2*y^4) + (c97_19 f x s v w)*(E^2*y^5) + (c97_20 f x s v w)*(E^2*y^6) + (c97_21 f x s v w)*(E^3) + (c97_22 f x s v w)*(E^3*y) + (c97_23 f x s v w)*(E^3*y^2) + (c97_24 f x s v w)*(E^3*y^3) + (c97_25 f x s v w)*(E^3*y^4) + (c97_26 f x s v w)*(E^3*y^5) + (c97_27 f x s v w)*(E^3*y^6) + (c97_28 f x s v w)*(z*y) + (c97_29 f x s v w)*(z*y^2) + (c97_30 f x s v w)*(z*y^3) + (c97_31 f x s v w)*(z*y^4) + (c97_32 f x s v w)*(z*y^5) + (c97_33 f x s v w)*(z*y^6) + (c97_34 f x s v w)*(z*E*y) + (c97_35 f x s v w)*(z*E*y^2) + (c97_36 f x s v w)*(z*E*y^3) + (c97_37 f x s v w)*(z*E*y^4) + (c97_38 f x s v w)*(z*E*y^5) + (c97_39 f x s v w)*(z*E*y^6) + (c97_40 f x s v w)*(z*E^2*y) + (c97_41 f x s v w)*(z*E^2*y^2) + (c97_42 f x s v w)*(z*E^2*y^3) + (c97_43 f x s v w)*(z*E^2*y^4) + (c97_44 f x s v w)*(z*E^2*y^5) + (c97_45 f x s v w)*(z*E^2*y^6) + (c97_46 f x s v w)*(z^2*y^2) + (c97_47 f x s v w)*(z^2*y^3) + (c97_48 f x s v w)*(z^2*y^4) + (c97_49 f x s v w)*(z^2*y^5) + (c97_50 f x s v w)*(z^2*y^6) + (c97_51 f x s v w)*(z^2*E*y^2) + (c97_52 f x s v w)*(z^2*E*y^3) + (c97_53 f x s v w)*(z^2*E*y^4) + (c97_54 f x s v w)*(z^2*E*y^5) + (c97_55 f x s v w)*(z^2*E*y^6) + (c97_56 f x s v w)*(a*y) + (c97_57 f x s v w)*(a*y^2) + (c97_58 f x s v w)*(a*y^3) + (c97_59 f x s v w)*(a*y^4) + (c97_60 f x s v w)*(a*y^5) + (c97_61 f x s v w)*(a*y^6) + (c97_62 f x s v w)*(a*E*y) + (c97_63 f x s v w)*(a*E*y^2) + (c97_64 f x s v w)*(a*E*y^3) + (c97_65 f x s v w)*(a*E*y^4) + (c97_66 f x s v w)*(a*E*y^5) + (c97_67 f x s v w)*(a*E*y^6) + (c97_68 f x s v w)*(a*E^2*y) + (c97_69 f x s v w)*(a*E^2*y^2) + (c97_70 f x s v w)*(a*E^2*y^3) + (c97_71 f x s v w)*(a*E^2*y^4) + (c97_72 f x s v w)*(a*E^2*y^5) + (c97_73 f x s v w)*(a*E^2*y^6) + (c97_74 f x s v w)*(a*E^3*y) + (c97_75 f x s v w)*(a*E^3*y^2) + (c97_76 f x s v w)*(a*E^3*y^3) + (c97_77 f x s v w)*(a*E^3*y^4) + (c97_78 f x s v w)*(a*E^3*y^5) + (c97_79 f x s v w)*(a*E^3*y^6) + (c97_80 f x s v w)*(a*z*y^2) + (c97_81 f x s v w)*(a*z*y^3) + (c97_82 f x s v w)*(a*z*y^4) + (c97_83 f x s v w)*(a*z*y^5) + (c97_84 f x s v w)*(a*z*y^6) + (c97_85 f x s v w)*(a*z*E*y^2) + (c97_86 f x s v w)*(a*z*E*y^3) + (c97_87 f x s v w)*(a*z*E*y^4) + (c97_88 f x s v w)*(a*z*E*y^5) + (c97_89 f x s v w)*(a*z*E*y^6) + (c97_90 f x s v w)*(a*z*E^2*y^2) + (c97_91 f x s v w)*(a*z*E^2*y^3) + (c97_92 f x s v w)*(a*z*E^2*y^4) + (c97_93 f x s v w)*(a*z*E^2*y^5) + (c97_94 f x s v w)*(a*z*E^2*y^6) + (c97_95 f x s v w)*(a^2*y^2) + (c97_96 f x s v w)*(a^2*y^3) + (c97_97 f x s v w)*(a^2*y^4) + (c97_98 f x s v w)*(a^2*y^5) + (c97_99 f x s v w)*(a^2*y^6) + (c97_100 f x s v w)*(a^2*E*y^2) + (c97_101 f x s v w)*(a^2*E*y^3) + (c97_102 f x s v w)*(a^2*E*y^4) + (c97_103 f x s v w)*(a^2*E*y^5) + (c97_104 f x s v w)*(a^2*E*y^6) + (c97_105 f x s v w)*(a^2*E^2*y^2) + (c97_106 f x s v w)*(a^2*E^2*y^3) + (c97_107 f x s v w)*(a^2*E^2*y^4) + (c97_108 f x s v w)*(a^2*E^2*y^5) + (c97_109 f x s v w)*(a^2*E^2*y^6) + (c97_110 f x s v w)*(a^2*E^3*y^2) + (c97_111 f x s v w)*(a^2*E^3*y^3) + (c97_112 f x s v w)*(a^2*E^3*y^4) + (c97_113 f x s v w)*(a^2*E^3*y^5) + (c97_114 f x s v w)*(a^2*E^3*y^6)


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient
