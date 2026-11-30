import Maths.SixSpeciesClassification.BulkDistinctDefinitions

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

def n0 (a E f l x c s v t : ℝ) : ℝ := a


def c0_0 (f l x s v : ℝ) : ℝ := (1)


def p0 (a E f l x c s v t : ℝ) : ℝ := (c0_0 f l x s v)*(a)


def n1 (a E f l x c s v t : ℝ) : ℝ := E


def c1_0 (f l x s v : ℝ) : ℝ := (1)


def p1 (a E f l x c s v t : ℝ) : ℝ := (c1_0 f l x s v)*(E)


def b2 (f l x s v : ℝ) : ℝ := f


def b3 (f l x s v : ℝ) : ℝ := l


def b4 (f l x s v : ℝ) : ℝ := x


def n5 (a E f l x c s v t : ℝ) : ℝ := c


def c5_0 (f l x s v : ℝ) : ℝ := (1)


def p5 (a E f l x c s v t : ℝ) : ℝ := (c5_0 f l x s v)*(c)


def b6 (f l x s v : ℝ) : ℝ := s


def b7 (f l x s v : ℝ) : ℝ := v


def n8 (a E f l x c s v t : ℝ) : ℝ := t


def c8_0 (f l x s v : ℝ) : ℝ := (1)


def p8 (a E f l x c s v t : ℝ) : ℝ := (c8_0 f l x s v)*(t)


def b9 (f l x s v : ℝ) : ℝ := 1


def n10 (a E f l x c s v t : ℝ) : ℝ := (b9 f l x s v) + (n1 a E f l x c s v t)


def c10_0 (f l x s v : ℝ) : ℝ := (b9 f l x s v)


def c10_1 (f l x s v : ℝ) : ℝ := (c1_0 f l x s v)


def p10 (a E f l x c s v t : ℝ) : ℝ := (c10_0 f l x s v)*(1) + (c10_1 f l x s v)*(E)


def b11 (f l x s v : ℝ) : ℝ := (b9 f l x s v) + (b2 f l x s v)


def b12 (f l x s v : ℝ) : ℝ := (b9 f l x s v) + (b6 f l x s v)


def b13 (f l x s v : ℝ) : ℝ := (b9 f l x s v) + (b4 f l x s v)


def b14 (f l x s v : ℝ) : ℝ := (b3 f l x s v) * (b7 f l x s v)


def b15 (f l x s v : ℝ) : ℝ := (b11 f l x s v) + (b14 f l x s v)


def n16 (a E f l x c s v t : ℝ) : ℝ := (b2 f l x s v) * (n8 a E f l x c s v t)


def c16_0 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c8_0 f l x s v))


def p16 (a E f l x c s v t : ℝ) : ℝ := (c16_0 f l x s v)*(t)


def n17 (a E f l x c s v t : ℝ) : ℝ := (n16 a E f l x c s v t) + (b7 f l x s v)


def c17_0 (f l x s v : ℝ) : ℝ := (b7 f l x s v)


def c17_1 (f l x s v : ℝ) : ℝ := (c16_0 f l x s v)


def p17 (a E f l x c s v t : ℝ) : ℝ := (c17_0 f l x s v)*(1) + (c17_1 f l x s v)*(t)


def n18 (a E f l x c s v t : ℝ) : ℝ := (n0 a E f l x c s v t) + (b6 f l x s v)


def c18_0 (f l x s v : ℝ) : ℝ := (b6 f l x s v)


def c18_1 (f l x s v : ℝ) : ℝ := (c0_0 f l x s v)


def p18 (a E f l x c s v t : ℝ) : ℝ := (c18_0 f l x s v)*(1) + (c18_1 f l x s v)*(a)


def n19 (a E f l x c s v t : ℝ) : ℝ := (n18 a E f l x c s v t) * (b15 f l x s v)


def c19_0 (f l x s v : ℝ) : ℝ := ((c18_0 f l x s v)*(b15 f l x s v))


def c19_1 (f l x s v : ℝ) : ℝ := ((c18_1 f l x s v)*(b15 f l x s v))


def p19 (a E f l x c s v t : ℝ) : ℝ := (c19_0 f l x s v)*(1) + (c19_1 f l x s v)*(a)


def b20 (f l x s v : ℝ) : ℝ := (b3 f l x s v) * (b11 f l x s v)


def b21 (f l x s v : ℝ) : ℝ := (b20 f l x s v) * (b12 f l x s v)


def n22 (a E f l x c s v t : ℝ) : ℝ := (n19 a E f l x c s v t) + (b21 f l x s v)


def c22_0 (f l x s v : ℝ) : ℝ := (c19_0 f l x s v) + (b21 f l x s v)


def c22_1 (f l x s v : ℝ) : ℝ := (c19_1 f l x s v)


def p22 (a E f l x c s v t : ℝ) : ℝ := (c22_0 f l x s v)*(1) + (c22_1 f l x s v)*(a)


def n23 (a E f l x c s v t : ℝ) : ℝ := (n10 a E f l x c s v t) * (n22 a E f l x c s v t)


def c23_0 (f l x s v : ℝ) : ℝ := ((c10_0 f l x s v)*(c22_0 f l x s v))


def c23_1 (f l x s v : ℝ) : ℝ := ((c10_1 f l x s v)*(c22_0 f l x s v))


def c23_2 (f l x s v : ℝ) : ℝ := ((c10_0 f l x s v)*(c22_1 f l x s v))


def c23_3 (f l x s v : ℝ) : ℝ := ((c10_1 f l x s v)*(c22_1 f l x s v))


def p23 (a E f l x c s v t : ℝ) : ℝ := (c23_0 f l x s v)*(1) + (c23_1 f l x s v)*(E) + (c23_2 f l x s v)*(a) + (c23_3 f l x s v)*(a*E)


def n24 (a E f l x c s v t : ℝ) : ℝ := (n5 a E f l x c s v t) * (b11 f l x s v)


def c24_0 (f l x s v : ℝ) : ℝ := ((c5_0 f l x s v)*(b11 f l x s v))


def p24 (a E f l x c s v t : ℝ) : ℝ := (c24_0 f l x s v)*(c)


def n25 (a E f l x c s v t : ℝ) : ℝ := (n24 a E f l x c s v t) * (b12 f l x s v)


def c25_0 (f l x s v : ℝ) : ℝ := ((c24_0 f l x s v)*(b12 f l x s v))


def p25 (a E f l x c s v t : ℝ) : ℝ := (c25_0 f l x s v)*(c)


def n26 (a E f l x c s v t : ℝ) : ℝ := (n23 a E f l x c s v t) + (n25 a E f l x c s v t)


def c26_0 (f l x s v : ℝ) : ℝ := (c23_0 f l x s v)


def c26_1 (f l x s v : ℝ) : ℝ := (c23_1 f l x s v)


def c26_2 (f l x s v : ℝ) : ℝ := (c25_0 f l x s v)


def c26_3 (f l x s v : ℝ) : ℝ := (c23_2 f l x s v)


def c26_4 (f l x s v : ℝ) : ℝ := (c23_3 f l x s v)


def p26 (a E f l x c s v t : ℝ) : ℝ := (c26_0 f l x s v)*(1) + (c26_1 f l x s v)*(E) + (c26_2 f l x s v)*(c) + (c26_3 f l x s v)*(a) + (c26_4 f l x s v)*(a*E)


def n27 (a E f l x c s v t : ℝ) : ℝ := (b13 f l x s v) * (n26 a E f l x c s v t)


def c27_0 (f l x s v : ℝ) : ℝ := ((b13 f l x s v)*(c26_0 f l x s v))


def c27_1 (f l x s v : ℝ) : ℝ := ((b13 f l x s v)*(c26_1 f l x s v))


def c27_2 (f l x s v : ℝ) : ℝ := ((b13 f l x s v)*(c26_2 f l x s v))


def c27_3 (f l x s v : ℝ) : ℝ := ((b13 f l x s v)*(c26_3 f l x s v))


def c27_4 (f l x s v : ℝ) : ℝ := ((b13 f l x s v)*(c26_4 f l x s v))


def p27 (a E f l x c s v t : ℝ) : ℝ := (c27_0 f l x s v)*(1) + (c27_1 f l x s v)*(E) + (c27_2 f l x s v)*(c) + (c27_3 f l x s v)*(a) + (c27_4 f l x s v)*(a*E)


def b28 (f l x s v : ℝ) : ℝ := (b11 f l x s v) * (b12 f l x s v)


def b29 (f l x s v : ℝ) : ℝ := (-(b28 f l x s v))


def n30 (a E f l x c s v t : ℝ) : ℝ := (n27 a E f l x c s v t) + (b29 f l x s v)


def c30_0 (f l x s v : ℝ) : ℝ := (c27_0 f l x s v) + (b29 f l x s v)


def c30_1 (f l x s v : ℝ) : ℝ := (c27_1 f l x s v)


def c30_2 (f l x s v : ℝ) : ℝ := (c27_2 f l x s v)


def c30_3 (f l x s v : ℝ) : ℝ := (c27_3 f l x s v)


def c30_4 (f l x s v : ℝ) : ℝ := (c27_4 f l x s v)


def p30 (a E f l x c s v t : ℝ) : ℝ := (c30_0 f l x s v)*(1) + (c30_1 f l x s v)*(E) + (c30_2 f l x s v)*(c) + (c30_3 f l x s v)*(a) + (c30_4 f l x s v)*(a*E)


def n31 (a E f l x c s v t : ℝ) : ℝ := (b13 f l x s v) * (n10 a E f l x c s v t)


def c31_0 (f l x s v : ℝ) : ℝ := ((b13 f l x s v)*(c10_0 f l x s v))


def c31_1 (f l x s v : ℝ) : ℝ := ((b13 f l x s v)*(c10_1 f l x s v))


def p31 (a E f l x c s v t : ℝ) : ℝ := (c31_0 f l x s v)*(1) + (c31_1 f l x s v)*(E)


def n32 (a E f l x c s v t : ℝ) : ℝ := (n31 a E f l x c s v t) * (n22 a E f l x c s v t)


def c32_0 (f l x s v : ℝ) : ℝ := ((c31_0 f l x s v)*(c22_0 f l x s v))


def c32_1 (f l x s v : ℝ) : ℝ := ((c31_1 f l x s v)*(c22_0 f l x s v))


def c32_2 (f l x s v : ℝ) : ℝ := ((c31_0 f l x s v)*(c22_1 f l x s v))


def c32_3 (f l x s v : ℝ) : ℝ := ((c31_1 f l x s v)*(c22_1 f l x s v))


def p32 (a E f l x c s v t : ℝ) : ℝ := (c32_0 f l x s v)*(1) + (c32_1 f l x s v)*(E) + (c32_2 f l x s v)*(a) + (c32_3 f l x s v)*(a*E)


def n33 (a E f l x c s v t : ℝ) : ℝ := (b4 f l x s v) * (n5 a E f l x c s v t)


def c33_0 (f l x s v : ℝ) : ℝ := ((b4 f l x s v)*(c5_0 f l x s v))


def p33 (a E f l x c s v t : ℝ) : ℝ := (c33_0 f l x s v)*(c)


def n34 (a E f l x c s v t : ℝ) : ℝ := (n33 a E f l x c s v t) * (b11 f l x s v)


def c34_0 (f l x s v : ℝ) : ℝ := ((c33_0 f l x s v)*(b11 f l x s v))


def p34 (a E f l x c s v t : ℝ) : ℝ := (c34_0 f l x s v)*(c)


def n35 (a E f l x c s v t : ℝ) : ℝ := (n34 a E f l x c s v t) * (b12 f l x s v)


def c35_0 (f l x s v : ℝ) : ℝ := ((c34_0 f l x s v)*(b12 f l x s v))


def p35 (a E f l x c s v t : ℝ) : ℝ := (c35_0 f l x s v)*(c)


def n36 (a E f l x c s v t : ℝ) : ℝ := (n32 a E f l x c s v t) + (n35 a E f l x c s v t)


def c36_0 (f l x s v : ℝ) : ℝ := (c32_0 f l x s v)


def c36_1 (f l x s v : ℝ) : ℝ := (c32_1 f l x s v)


def c36_2 (f l x s v : ℝ) : ℝ := (c35_0 f l x s v)


def c36_3 (f l x s v : ℝ) : ℝ := (c32_2 f l x s v)


def c36_4 (f l x s v : ℝ) : ℝ := (c32_3 f l x s v)


def p36 (a E f l x c s v t : ℝ) : ℝ := (c36_0 f l x s v)*(1) + (c36_1 f l x s v)*(E) + (c36_2 f l x s v)*(c) + (c36_3 f l x s v)*(a) + (c36_4 f l x s v)*(a*E)


def n37 (a E f l x c s v t : ℝ) : ℝ := (b2 f l x s v) * (n36 a E f l x c s v t)


def c37_0 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c36_0 f l x s v))


def c37_1 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c36_1 f l x s v))


def c37_2 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c36_2 f l x s v))


def c37_3 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c36_3 f l x s v))


def c37_4 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c36_4 f l x s v))


def p37 (a E f l x c s v t : ℝ) : ℝ := (c37_0 f l x s v)*(1) + (c37_1 f l x s v)*(E) + (c37_2 f l x s v)*(c) + (c37_3 f l x s v)*(a) + (c37_4 f l x s v)*(a*E)


def n38 (a E f l x c s v t : ℝ) : ℝ := (n27 a E f l x c s v t) + (n37 a E f l x c s v t)


def c38_0 (f l x s v : ℝ) : ℝ := (c27_0 f l x s v) + (c37_0 f l x s v)


def c38_1 (f l x s v : ℝ) : ℝ := (c27_1 f l x s v) + (c37_1 f l x s v)


def c38_2 (f l x s v : ℝ) : ℝ := (c27_2 f l x s v) + (c37_2 f l x s v)


def c38_3 (f l x s v : ℝ) : ℝ := (c27_3 f l x s v) + (c37_3 f l x s v)


def c38_4 (f l x s v : ℝ) : ℝ := (c27_4 f l x s v) + (c37_4 f l x s v)


def p38 (a E f l x c s v t : ℝ) : ℝ := (c38_0 f l x s v)*(1) + (c38_1 f l x s v)*(E) + (c38_2 f l x s v)*(c) + (c38_3 f l x s v)*(a) + (c38_4 f l x s v)*(a*E)


def n39 (a E f l x c s v t : ℝ) : ℝ := (n17 a E f l x c s v t) * (n22 a E f l x c s v t)


def c39_0 (f l x s v : ℝ) : ℝ := ((c17_0 f l x s v)*(c22_0 f l x s v))


def c39_1 (f l x s v : ℝ) : ℝ := ((c17_1 f l x s v)*(c22_0 f l x s v))


def c39_2 (f l x s v : ℝ) : ℝ := ((c17_0 f l x s v)*(c22_1 f l x s v))


def c39_3 (f l x s v : ℝ) : ℝ := ((c17_1 f l x s v)*(c22_1 f l x s v))


def p39 (a E f l x c s v t : ℝ) : ℝ := (c39_0 f l x s v)*(1) + (c39_1 f l x s v)*(t) + (c39_2 f l x s v)*(a) + (c39_3 f l x s v)*(a*t)


def n40 (a E f l x c s v t : ℝ) : ℝ := (n38 a E f l x c s v t) + (n39 a E f l x c s v t)


def c40_0 (f l x s v : ℝ) : ℝ := (c38_0 f l x s v) + (c39_0 f l x s v)


def c40_1 (f l x s v : ℝ) : ℝ := (c39_1 f l x s v)


def c40_2 (f l x s v : ℝ) : ℝ := (c38_1 f l x s v)


def c40_3 (f l x s v : ℝ) : ℝ := (c38_2 f l x s v)


def c40_4 (f l x s v : ℝ) : ℝ := (c38_3 f l x s v) + (c39_2 f l x s v)


def c40_5 (f l x s v : ℝ) : ℝ := (c39_3 f l x s v)


def c40_6 (f l x s v : ℝ) : ℝ := (c38_4 f l x s v)


def p40 (a E f l x c s v t : ℝ) : ℝ := (c40_0 f l x s v)*(1) + (c40_1 f l x s v)*(t) + (c40_2 f l x s v)*(E) + (c40_3 f l x s v)*(c) + (c40_4 f l x s v)*(a) + (c40_5 f l x s v)*(a*t) + (c40_6 f l x s v)*(a*E)


def n41 (a E f l x c s v t : ℝ) : ℝ := (n10 a E f l x c s v t) * (b2 f l x s v)


def c41_0 (f l x s v : ℝ) : ℝ := ((c10_0 f l x s v)*(b2 f l x s v))


def c41_1 (f l x s v : ℝ) : ℝ := ((c10_1 f l x s v)*(b2 f l x s v))


def p41 (a E f l x c s v t : ℝ) : ℝ := (c41_0 f l x s v)*(1) + (c41_1 f l x s v)*(E)


def n42 (a E f l x c s v t : ℝ) : ℝ := (n41 a E f l x c s v t) + (n17 a E f l x c s v t)


def c42_0 (f l x s v : ℝ) : ℝ := (c41_0 f l x s v) + (c17_0 f l x s v)


def c42_1 (f l x s v : ℝ) : ℝ := (c17_1 f l x s v)


def c42_2 (f l x s v : ℝ) : ℝ := (c41_1 f l x s v)


def p42 (a E f l x c s v t : ℝ) : ℝ := (c42_0 f l x s v)*(1) + (c42_1 f l x s v)*(t) + (c42_2 f l x s v)*(E)


def n43 (a E f l x c s v t : ℝ) : ℝ := (b3 f l x s v) * (n42 a E f l x c s v t)


def c43_0 (f l x s v : ℝ) : ℝ := ((b3 f l x s v)*(c42_0 f l x s v))


def c43_1 (f l x s v : ℝ) : ℝ := ((b3 f l x s v)*(c42_1 f l x s v))


def c43_2 (f l x s v : ℝ) : ℝ := ((b3 f l x s v)*(c42_2 f l x s v))


def p43 (a E f l x c s v t : ℝ) : ℝ := (c43_0 f l x s v)*(1) + (c43_1 f l x s v)*(t) + (c43_2 f l x s v)*(E)


def n44 (a E f l x c s v t : ℝ) : ℝ := (b9 f l x s v) + (n43 a E f l x c s v t)


def c44_0 (f l x s v : ℝ) : ℝ := (b9 f l x s v) + (c43_0 f l x s v)


def c44_1 (f l x s v : ℝ) : ℝ := (c43_1 f l x s v)


def c44_2 (f l x s v : ℝ) : ℝ := (c43_2 f l x s v)


def p44 (a E f l x c s v t : ℝ) : ℝ := (c44_0 f l x s v)*(1) + (c44_1 f l x s v)*(t) + (c44_2 f l x s v)*(E)


def b45 (f l x s v : ℝ) : ℝ := (-(b9 f l x s v))


def n46 (a E f l x c s v t : ℝ) : ℝ := (n0 a E f l x c s v t) + (b45 f l x s v)


def c46_0 (f l x s v : ℝ) : ℝ := (b45 f l x s v)


def c46_1 (f l x s v : ℝ) : ℝ := (c0_0 f l x s v)


def p46 (a E f l x c s v t : ℝ) : ℝ := (c46_0 f l x s v)*(1) + (c46_1 f l x s v)*(a)


def n47 (a E f l x c s v t : ℝ) : ℝ := (n46 a E f l x c s v t) * (n44 a E f l x c s v t)


def c47_0 (f l x s v : ℝ) : ℝ := ((c46_0 f l x s v)*(c44_0 f l x s v))


def c47_1 (f l x s v : ℝ) : ℝ := ((c46_0 f l x s v)*(c44_1 f l x s v))


def c47_2 (f l x s v : ℝ) : ℝ := ((c46_0 f l x s v)*(c44_2 f l x s v))


def c47_3 (f l x s v : ℝ) : ℝ := ((c46_1 f l x s v)*(c44_0 f l x s v))


def c47_4 (f l x s v : ℝ) : ℝ := ((c46_1 f l x s v)*(c44_1 f l x s v))


def c47_5 (f l x s v : ℝ) : ℝ := ((c46_1 f l x s v)*(c44_2 f l x s v))


def p47 (a E f l x c s v t : ℝ) : ℝ := (c47_0 f l x s v)*(1) + (c47_1 f l x s v)*(t) + (c47_2 f l x s v)*(E) + (c47_3 f l x s v)*(a) + (c47_4 f l x s v)*(a*t) + (c47_5 f l x s v)*(a*E)


def n48 (a E f l x c s v t : ℝ) : ℝ := (n47 a E f l x c s v t) * (b15 f l x s v)


def c48_0 (f l x s v : ℝ) : ℝ := ((c47_0 f l x s v)*(b15 f l x s v))


def c48_1 (f l x s v : ℝ) : ℝ := ((c47_1 f l x s v)*(b15 f l x s v))


def c48_2 (f l x s v : ℝ) : ℝ := ((c47_2 f l x s v)*(b15 f l x s v))


def c48_3 (f l x s v : ℝ) : ℝ := ((c47_3 f l x s v)*(b15 f l x s v))


def c48_4 (f l x s v : ℝ) : ℝ := ((c47_4 f l x s v)*(b15 f l x s v))


def c48_5 (f l x s v : ℝ) : ℝ := ((c47_5 f l x s v)*(b15 f l x s v))


def p48 (a E f l x c s v t : ℝ) : ℝ := (c48_0 f l x s v)*(1) + (c48_1 f l x s v)*(t) + (c48_2 f l x s v)*(E) + (c48_3 f l x s v)*(a) + (c48_4 f l x s v)*(a*t) + (c48_5 f l x s v)*(a*E)


def n49 (a E f l x c s v t : ℝ) : ℝ := (n48 a E f l x c s v t) * (b13 f l x s v)


def c49_0 (f l x s v : ℝ) : ℝ := ((c48_0 f l x s v)*(b13 f l x s v))


def c49_1 (f l x s v : ℝ) : ℝ := ((c48_1 f l x s v)*(b13 f l x s v))


def c49_2 (f l x s v : ℝ) : ℝ := ((c48_2 f l x s v)*(b13 f l x s v))


def c49_3 (f l x s v : ℝ) : ℝ := ((c48_3 f l x s v)*(b13 f l x s v))


def c49_4 (f l x s v : ℝ) : ℝ := ((c48_4 f l x s v)*(b13 f l x s v))


def c49_5 (f l x s v : ℝ) : ℝ := ((c48_5 f l x s v)*(b13 f l x s v))


def p49 (a E f l x c s v t : ℝ) : ℝ := (c49_0 f l x s v)*(1) + (c49_1 f l x s v)*(t) + (c49_2 f l x s v)*(E) + (c49_3 f l x s v)*(a) + (c49_4 f l x s v)*(a*t) + (c49_5 f l x s v)*(a*E)


def n50 (a E f l x c s v t : ℝ) : ℝ := (n49 a E f l x c s v t) * (b11 f l x s v)


def c50_0 (f l x s v : ℝ) : ℝ := ((c49_0 f l x s v)*(b11 f l x s v))


def c50_1 (f l x s v : ℝ) : ℝ := ((c49_1 f l x s v)*(b11 f l x s v))


def c50_2 (f l x s v : ℝ) : ℝ := ((c49_2 f l x s v)*(b11 f l x s v))


def c50_3 (f l x s v : ℝ) : ℝ := ((c49_3 f l x s v)*(b11 f l x s v))


def c50_4 (f l x s v : ℝ) : ℝ := ((c49_4 f l x s v)*(b11 f l x s v))


def c50_5 (f l x s v : ℝ) : ℝ := ((c49_5 f l x s v)*(b11 f l x s v))


def p50 (a E f l x c s v t : ℝ) : ℝ := (c50_0 f l x s v)*(1) + (c50_1 f l x s v)*(t) + (c50_2 f l x s v)*(E) + (c50_3 f l x s v)*(a) + (c50_4 f l x s v)*(a*t) + (c50_5 f l x s v)*(a*E)


def b51 (f l x s v : ℝ) : ℝ := (b4 f l x s v) * (b3 f l x s v)


def b52 (f l x s v : ℝ) : ℝ := (b51 f l x s v) * (b2 f l x s v)


def b53 (f l x s v : ℝ) : ℝ := (b52 f l x s v) * (b11 f l x s v)


def b54 (f l x s v : ℝ) : ℝ := (b15 f l x s v) * (b13 f l x s v)


def b55 (f l x s v : ℝ) : ℝ := (-(b54 f l x s v))


def b56 (f l x s v : ℝ) : ℝ := (b53 f l x s v) + (b55 f l x s v)


def n57 (a E f l x c s v t : ℝ) : ℝ := (n30 a E f l x c s v t) * (b56 f l x s v)


def c57_0 (f l x s v : ℝ) : ℝ := ((c30_0 f l x s v)*(b56 f l x s v))


def c57_1 (f l x s v : ℝ) : ℝ := ((c30_1 f l x s v)*(b56 f l x s v))


def c57_2 (f l x s v : ℝ) : ℝ := ((c30_2 f l x s v)*(b56 f l x s v))


def c57_3 (f l x s v : ℝ) : ℝ := ((c30_3 f l x s v)*(b56 f l x s v))


def c57_4 (f l x s v : ℝ) : ℝ := ((c30_4 f l x s v)*(b56 f l x s v))


def p57 (a E f l x c s v t : ℝ) : ℝ := (c57_0 f l x s v)*(1) + (c57_1 f l x s v)*(E) + (c57_2 f l x s v)*(c) + (c57_3 f l x s v)*(a) + (c57_4 f l x s v)*(a*E)


def n58 (a E f l x c s v t : ℝ) : ℝ := (n50 a E f l x c s v t) + (n57 a E f l x c s v t)


def c58_0 (f l x s v : ℝ) : ℝ := (c50_0 f l x s v) + (c57_0 f l x s v)


def c58_1 (f l x s v : ℝ) : ℝ := (c50_1 f l x s v)


def c58_2 (f l x s v : ℝ) : ℝ := (c50_2 f l x s v) + (c57_1 f l x s v)


def c58_3 (f l x s v : ℝ) : ℝ := (c57_2 f l x s v)


def c58_4 (f l x s v : ℝ) : ℝ := (c50_3 f l x s v) + (c57_3 f l x s v)


def c58_5 (f l x s v : ℝ) : ℝ := (c50_4 f l x s v)


def c58_6 (f l x s v : ℝ) : ℝ := (c50_5 f l x s v) + (c57_4 f l x s v)


def p58 (a E f l x c s v t : ℝ) : ℝ := (c58_0 f l x s v)*(1) + (c58_1 f l x s v)*(t) + (c58_2 f l x s v)*(E) + (c58_3 f l x s v)*(c) + (c58_4 f l x s v)*(a) + (c58_5 f l x s v)*(a*t) + (c58_6 f l x s v)*(a*E)


def b59 (f l x s v : ℝ) : ℝ := (b4 f l x s v) * (b11 f l x s v)


def n60 (a E f l x c s v t : ℝ) : ℝ := (b3 f l x s v) * (n17 a E f l x c s v t)


def c60_0 (f l x s v : ℝ) : ℝ := ((b3 f l x s v)*(c17_0 f l x s v))


def c60_1 (f l x s v : ℝ) : ℝ := ((b3 f l x s v)*(c17_1 f l x s v))


def p60 (a E f l x c s v t : ℝ) : ℝ := (c60_0 f l x s v)*(1) + (c60_1 f l x s v)*(t)


def n61 (a E f l x c s v t : ℝ) : ℝ := (b9 f l x s v) + (n60 a E f l x c s v t)


def c61_0 (f l x s v : ℝ) : ℝ := (b9 f l x s v) + (c60_0 f l x s v)


def c61_1 (f l x s v : ℝ) : ℝ := (c60_1 f l x s v)


def p61 (a E f l x c s v t : ℝ) : ℝ := (c61_0 f l x s v)*(1) + (c61_1 f l x s v)*(t)


def n62 (a E f l x c s v t : ℝ) : ℝ := (b59 f l x s v) * (n61 a E f l x c s v t)


def c62_0 (f l x s v : ℝ) : ℝ := ((b59 f l x s v)*(c61_0 f l x s v))


def c62_1 (f l x s v : ℝ) : ℝ := ((b59 f l x s v)*(c61_1 f l x s v))


def p62 (a E f l x c s v t : ℝ) : ℝ := (c62_0 f l x s v)*(1) + (c62_1 f l x s v)*(t)


def n63 (a E f l x c s v t : ℝ) : ℝ := (n10 a E f l x c s v t) * (b15 f l x s v)


def c63_0 (f l x s v : ℝ) : ℝ := ((c10_0 f l x s v)*(b15 f l x s v))


def c63_1 (f l x s v : ℝ) : ℝ := ((c10_1 f l x s v)*(b15 f l x s v))


def p63 (a E f l x c s v t : ℝ) : ℝ := (c63_0 f l x s v)*(1) + (c63_1 f l x s v)*(E)


def n64 (a E f l x c s v t : ℝ) : ℝ := (n63 a E f l x c s v t) * (b13 f l x s v)


def c64_0 (f l x s v : ℝ) : ℝ := ((c63_0 f l x s v)*(b13 f l x s v))


def c64_1 (f l x s v : ℝ) : ℝ := ((c63_1 f l x s v)*(b13 f l x s v))


def p64 (a E f l x c s v t : ℝ) : ℝ := (c64_0 f l x s v)*(1) + (c64_1 f l x s v)*(E)


def n65 (a E f l x c s v t : ℝ) : ℝ := (n62 a E f l x c s v t) + (n64 a E f l x c s v t)


def c65_0 (f l x s v : ℝ) : ℝ := (c62_0 f l x s v) + (c64_0 f l x s v)


def c65_1 (f l x s v : ℝ) : ℝ := (c62_1 f l x s v)


def c65_2 (f l x s v : ℝ) : ℝ := (c64_1 f l x s v)


def p65 (a E f l x c s v t : ℝ) : ℝ := (c65_0 f l x s v)*(1) + (c65_1 f l x s v)*(t) + (c65_2 f l x s v)*(E)


def b66 (f l x s v : ℝ) : ℝ := (b2 f l x s v) * (b4 f l x s v)


def b67 (f l x s v : ℝ) : ℝ := (b66 f l x s v) * (b11 f l x s v)


def n68 (a E f l x c s v t : ℝ) : ℝ := (b2 f l x s v) * (n10 a E f l x c s v t)


def c68_0 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c10_0 f l x s v))


def c68_1 (f l x s v : ℝ) : ℝ := ((b2 f l x s v)*(c10_1 f l x s v))


def p68 (a E f l x c s v t : ℝ) : ℝ := (c68_0 f l x s v)*(1) + (c68_1 f l x s v)*(E)


def n69 (a E f l x c s v t : ℝ) : ℝ := (n68 a E f l x c s v t) * (b15 f l x s v)


def c69_0 (f l x s v : ℝ) : ℝ := ((c68_0 f l x s v)*(b15 f l x s v))


def c69_1 (f l x s v : ℝ) : ℝ := ((c68_1 f l x s v)*(b15 f l x s v))


def p69 (a E f l x c s v t : ℝ) : ℝ := (c69_0 f l x s v)*(1) + (c69_1 f l x s v)*(E)


def n70 (a E f l x c s v t : ℝ) : ℝ := (n69 a E f l x c s v t) * (b13 f l x s v)


def c70_0 (f l x s v : ℝ) : ℝ := ((c69_0 f l x s v)*(b13 f l x s v))


def c70_1 (f l x s v : ℝ) : ℝ := ((c69_1 f l x s v)*(b13 f l x s v))


def p70 (a E f l x c s v t : ℝ) : ℝ := (c70_0 f l x s v)*(1) + (c70_1 f l x s v)*(E)


def n71 (a E f l x c s v t : ℝ) : ℝ := (b67 f l x s v) + (n70 a E f l x c s v t)


def c71_0 (f l x s v : ℝ) : ℝ := (b67 f l x s v) + (c70_0 f l x s v)


def c71_1 (f l x s v : ℝ) : ℝ := (c70_1 f l x s v)


def p71 (a E f l x c s v t : ℝ) : ℝ := (c71_0 f l x s v)*(1) + (c71_1 f l x s v)*(E)


def n72 (a E f l x c s v t : ℝ) : ℝ := (n17 a E f l x c s v t) * (b15 f l x s v)


def c72_0 (f l x s v : ℝ) : ℝ := ((c17_0 f l x s v)*(b15 f l x s v))


def c72_1 (f l x s v : ℝ) : ℝ := ((c17_1 f l x s v)*(b15 f l x s v))


def p72 (a E f l x c s v t : ℝ) : ℝ := (c72_0 f l x s v)*(1) + (c72_1 f l x s v)*(t)


def n73 (a E f l x c s v t : ℝ) : ℝ := (n72 a E f l x c s v t) * (b13 f l x s v)


def c73_0 (f l x s v : ℝ) : ℝ := ((c72_0 f l x s v)*(b13 f l x s v))


def c73_1 (f l x s v : ℝ) : ℝ := ((c72_1 f l x s v)*(b13 f l x s v))


def p73 (a E f l x c s v t : ℝ) : ℝ := (c73_0 f l x s v)*(1) + (c73_1 f l x s v)*(t)


def n74 (a E f l x c s v t : ℝ) : ℝ := (n71 a E f l x c s v t) + (n73 a E f l x c s v t)


def c74_0 (f l x s v : ℝ) : ℝ := (c71_0 f l x s v) + (c73_0 f l x s v)


def c74_1 (f l x s v : ℝ) : ℝ := (c73_1 f l x s v)


def c74_2 (f l x s v : ℝ) : ℝ := (c71_1 f l x s v)


def p74 (a E f l x c s v t : ℝ) : ℝ := (c74_0 f l x s v)*(1) + (c74_1 f l x s v)*(t) + (c74_2 f l x s v)*(E)


def n75 (a E f l x c s v t : ℝ) : ℝ := (n8 a E f l x c s v t) * (b11 f l x s v)


def c75_0 (f l x s v : ℝ) : ℝ := ((c8_0 f l x s v)*(b11 f l x s v))


def p75 (a E f l x c s v t : ℝ) : ℝ := (c75_0 f l x s v)*(t)


def n76 (a E f l x c s v t : ℝ) : ℝ := (n63 a E f l x c s v t) + (n30 a E f l x c s v t)


def c76_0 (f l x s v : ℝ) : ℝ := (c63_0 f l x s v) + (c30_0 f l x s v)


def c76_1 (f l x s v : ℝ) : ℝ := (c63_1 f l x s v) + (c30_1 f l x s v)


def c76_2 (f l x s v : ℝ) : ℝ := (c30_2 f l x s v)


def c76_3 (f l x s v : ℝ) : ℝ := (c30_3 f l x s v)


def c76_4 (f l x s v : ℝ) : ℝ := (c30_4 f l x s v)


def p76 (a E f l x c s v t : ℝ) : ℝ := (c76_0 f l x s v)*(1) + (c76_1 f l x s v)*(E) + (c76_2 f l x s v)*(c) + (c76_3 f l x s v)*(a) + (c76_4 f l x s v)*(a*E)


def n77 (a E f l x c s v t : ℝ) : ℝ := (n75 a E f l x c s v t) * (n76 a E f l x c s v t)


def c77_0 (f l x s v : ℝ) : ℝ := ((c75_0 f l x s v)*(c76_0 f l x s v))


def c77_1 (f l x s v : ℝ) : ℝ := ((c75_0 f l x s v)*(c76_1 f l x s v))


def c77_2 (f l x s v : ℝ) : ℝ := ((c75_0 f l x s v)*(c76_2 f l x s v))


def c77_3 (f l x s v : ℝ) : ℝ := ((c75_0 f l x s v)*(c76_3 f l x s v))


def c77_4 (f l x s v : ℝ) : ℝ := ((c75_0 f l x s v)*(c76_4 f l x s v))


def p77 (a E f l x c s v t : ℝ) : ℝ := (c77_0 f l x s v)*(t) + (c77_1 f l x s v)*(E*t) + (c77_2 f l x s v)*(c*t) + (c77_3 f l x s v)*(a*t) + (c77_4 f l x s v)*(a*E*t)


def n78 (a E f l x c s v t : ℝ) : ℝ := (n77 a E f l x c s v t) * (n40 a E f l x c s v t)


def c78_0 (f l x s v : ℝ) : ℝ := ((c77_0 f l x s v)*(c40_0 f l x s v))


def c78_1 (f l x s v : ℝ) : ℝ := ((c77_0 f l x s v)*(c40_1 f l x s v))


def c78_2 (f l x s v : ℝ) : ℝ := ((c77_0 f l x s v)*(c40_2 f l x s v)) + ((c77_1 f l x s v)*(c40_0 f l x s v))


def c78_3 (f l x s v : ℝ) : ℝ := ((c77_1 f l x s v)*(c40_1 f l x s v))


def c78_4 (f l x s v : ℝ) : ℝ := ((c77_1 f l x s v)*(c40_2 f l x s v))


def c78_5 (f l x s v : ℝ) : ℝ := ((c77_0 f l x s v)*(c40_3 f l x s v)) + ((c77_2 f l x s v)*(c40_0 f l x s v))


def c78_6 (f l x s v : ℝ) : ℝ := ((c77_2 f l x s v)*(c40_1 f l x s v))


def c78_7 (f l x s v : ℝ) : ℝ := ((c77_1 f l x s v)*(c40_3 f l x s v)) + ((c77_2 f l x s v)*(c40_2 f l x s v))


def c78_8 (f l x s v : ℝ) : ℝ := ((c77_2 f l x s v)*(c40_3 f l x s v))


def c78_9 (f l x s v : ℝ) : ℝ := ((c77_0 f l x s v)*(c40_4 f l x s v)) + ((c77_3 f l x s v)*(c40_0 f l x s v))


def c78_10 (f l x s v : ℝ) : ℝ := ((c77_0 f l x s v)*(c40_5 f l x s v)) + ((c77_3 f l x s v)*(c40_1 f l x s v))


def c78_11 (f l x s v : ℝ) : ℝ := ((c77_0 f l x s v)*(c40_6 f l x s v)) + ((c77_1 f l x s v)*(c40_4 f l x s v)) + ((c77_3 f l x s v)*(c40_2 f l x s v)) + ((c77_4 f l x s v)*(c40_0 f l x s v))


def c78_12 (f l x s v : ℝ) : ℝ := ((c77_1 f l x s v)*(c40_5 f l x s v)) + ((c77_4 f l x s v)*(c40_1 f l x s v))


def c78_13 (f l x s v : ℝ) : ℝ := ((c77_1 f l x s v)*(c40_6 f l x s v)) + ((c77_4 f l x s v)*(c40_2 f l x s v))


def c78_14 (f l x s v : ℝ) : ℝ := ((c77_3 f l x s v)*(c40_3 f l x s v)) + ((c77_2 f l x s v)*(c40_4 f l x s v))


def c78_15 (f l x s v : ℝ) : ℝ := ((c77_2 f l x s v)*(c40_5 f l x s v))


def c78_16 (f l x s v : ℝ) : ℝ := ((c77_4 f l x s v)*(c40_3 f l x s v)) + ((c77_2 f l x s v)*(c40_6 f l x s v))


def c78_17 (f l x s v : ℝ) : ℝ := ((c77_3 f l x s v)*(c40_4 f l x s v))


def c78_18 (f l x s v : ℝ) : ℝ := ((c77_3 f l x s v)*(c40_5 f l x s v))


def c78_19 (f l x s v : ℝ) : ℝ := ((c77_3 f l x s v)*(c40_6 f l x s v)) + ((c77_4 f l x s v)*(c40_4 f l x s v))


def c78_20 (f l x s v : ℝ) : ℝ := ((c77_4 f l x s v)*(c40_5 f l x s v))


def c78_21 (f l x s v : ℝ) : ℝ := ((c77_4 f l x s v)*(c40_6 f l x s v))


def p78 (a E f l x c s v t : ℝ) : ℝ := (c78_0 f l x s v)*(t) + (c78_1 f l x s v)*(t^2) + (c78_2 f l x s v)*(E*t) + (c78_3 f l x s v)*(E*t^2) + (c78_4 f l x s v)*(E^2*t) + (c78_5 f l x s v)*(c*t) + (c78_6 f l x s v)*(c*t^2) + (c78_7 f l x s v)*(c*E*t) + (c78_8 f l x s v)*(c^2*t) + (c78_9 f l x s v)*(a*t) + (c78_10 f l x s v)*(a*t^2) + (c78_11 f l x s v)*(a*E*t) + (c78_12 f l x s v)*(a*E*t^2) + (c78_13 f l x s v)*(a*E^2*t) + (c78_14 f l x s v)*(a*c*t) + (c78_15 f l x s v)*(a*c*t^2) + (c78_16 f l x s v)*(a*c*E*t) + (c78_17 f l x s v)*(a^2*t) + (c78_18 f l x s v)*(a^2*t^2) + (c78_19 f l x s v)*(a^2*E*t) + (c78_20 f l x s v)*(a^2*E*t^2) + (c78_21 f l x s v)*(a^2*E^2*t)


def n79 (a E f l x c s v t : ℝ) : ℝ := (n44 a E f l x c s v t) * (b13 f l x s v)


def c79_0 (f l x s v : ℝ) : ℝ := ((c44_0 f l x s v)*(b13 f l x s v))


def c79_1 (f l x s v : ℝ) : ℝ := ((c44_1 f l x s v)*(b13 f l x s v))


def c79_2 (f l x s v : ℝ) : ℝ := ((c44_2 f l x s v)*(b13 f l x s v))


def p79 (a E f l x c s v t : ℝ) : ℝ := (c79_0 f l x s v)*(1) + (c79_1 f l x s v)*(t) + (c79_2 f l x s v)*(E)


def n80 (a E f l x c s v t : ℝ) : ℝ := (n79 a E f l x c s v t) * (b11 f l x s v)


def c80_0 (f l x s v : ℝ) : ℝ := ((c79_0 f l x s v)*(b11 f l x s v))


def c80_1 (f l x s v : ℝ) : ℝ := ((c79_1 f l x s v)*(b11 f l x s v))


def c80_2 (f l x s v : ℝ) : ℝ := ((c79_2 f l x s v)*(b11 f l x s v))


def p80 (a E f l x c s v t : ℝ) : ℝ := (c80_0 f l x s v)*(1) + (c80_1 f l x s v)*(t) + (c80_2 f l x s v)*(E)


def n81 (a E f l x c s v t : ℝ) : ℝ := (n80 a E f l x c s v t) + (n74 a E f l x c s v t)


def c81_0 (f l x s v : ℝ) : ℝ := (c80_0 f l x s v) + (c74_0 f l x s v)


def c81_1 (f l x s v : ℝ) : ℝ := (c80_1 f l x s v) + (c74_1 f l x s v)


def c81_2 (f l x s v : ℝ) : ℝ := (c80_2 f l x s v) + (c74_2 f l x s v)


def p81 (a E f l x c s v t : ℝ) : ℝ := (c81_0 f l x s v)*(1) + (c81_1 f l x s v)*(t) + (c81_2 f l x s v)*(E)


def n82 (a E f l x c s v t : ℝ) : ℝ := (n78 a E f l x c s v t) * (n81 a E f l x c s v t)


def c82_0 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c81_0 f l x s v))


def c82_1 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c81_1 f l x s v)) + ((c78_1 f l x s v)*(c81_0 f l x s v))


def c82_2 (f l x s v : ℝ) : ℝ := ((c78_1 f l x s v)*(c81_1 f l x s v))


def c82_3 (f l x s v : ℝ) : ℝ := ((c78_0 f l x s v)*(c81_2 f l x s v)) + ((c78_2 f l x s v)*(c81_0 f l x s v))


def c82_4 (f l x s v : ℝ) : ℝ := ((c78_2 f l x s v)*(c81_1 f l x s v)) + ((c78_1 f l x s v)*(c81_2 f l x s v)) + ((c78_3 f l x s v)*(c81_0 f l x s v))


def c82_5 (f l x s v : ℝ) : ℝ := ((c78_3 f l x s v)*(c81_1 f l x s v))


def c82_6 (f l x s v : ℝ) : ℝ := ((c78_2 f l x s v)*(c81_2 f l x s v)) + ((c78_4 f l x s v)*(c81_0 f l x s v))


def c82_7 (f l x s v : ℝ) : ℝ := ((c78_4 f l x s v)*(c81_1 f l x s v)) + ((c78_3 f l x s v)*(c81_2 f l x s v))


def c82_8 (f l x s v : ℝ) : ℝ := ((c78_4 f l x s v)*(c81_2 f l x s v))


def c82_9 (f l x s v : ℝ) : ℝ := ((c78_5 f l x s v)*(c81_0 f l x s v))


def c82_10 (f l x s v : ℝ) : ℝ := ((c78_5 f l x s v)*(c81_1 f l x s v)) + ((c78_6 f l x s v)*(c81_0 f l x s v))


def c82_11 (f l x s v : ℝ) : ℝ := ((c78_6 f l x s v)*(c81_1 f l x s v))


def c82_12 (f l x s v : ℝ) : ℝ := ((c78_5 f l x s v)*(c81_2 f l x s v)) + ((c78_7 f l x s v)*(c81_0 f l x s v))


def c82_13 (f l x s v : ℝ) : ℝ := ((c78_7 f l x s v)*(c81_1 f l x s v)) + ((c78_6 f l x s v)*(c81_2 f l x s v))


def c82_14 (f l x s v : ℝ) : ℝ := ((c78_7 f l x s v)*(c81_2 f l x s v))


def c82_15 (f l x s v : ℝ) : ℝ := ((c78_8 f l x s v)*(c81_0 f l x s v))


def c82_16 (f l x s v : ℝ) : ℝ := ((c78_8 f l x s v)*(c81_1 f l x s v))


def c82_17 (f l x s v : ℝ) : ℝ := ((c78_8 f l x s v)*(c81_2 f l x s v))


def c82_18 (f l x s v : ℝ) : ℝ := ((c78_9 f l x s v)*(c81_0 f l x s v))


def c82_19 (f l x s v : ℝ) : ℝ := ((c78_9 f l x s v)*(c81_1 f l x s v)) + ((c78_10 f l x s v)*(c81_0 f l x s v))


def c82_20 (f l x s v : ℝ) : ℝ := ((c78_10 f l x s v)*(c81_1 f l x s v))


def c82_21 (f l x s v : ℝ) : ℝ := ((c78_9 f l x s v)*(c81_2 f l x s v)) + ((c78_11 f l x s v)*(c81_0 f l x s v))


def c82_22 (f l x s v : ℝ) : ℝ := ((c78_11 f l x s v)*(c81_1 f l x s v)) + ((c78_10 f l x s v)*(c81_2 f l x s v)) + ((c78_12 f l x s v)*(c81_0 f l x s v))


def c82_23 (f l x s v : ℝ) : ℝ := ((c78_12 f l x s v)*(c81_1 f l x s v))


def c82_24 (f l x s v : ℝ) : ℝ := ((c78_11 f l x s v)*(c81_2 f l x s v)) + ((c78_13 f l x s v)*(c81_0 f l x s v))


def c82_25 (f l x s v : ℝ) : ℝ := ((c78_13 f l x s v)*(c81_1 f l x s v)) + ((c78_12 f l x s v)*(c81_2 f l x s v))


def c82_26 (f l x s v : ℝ) : ℝ := ((c78_13 f l x s v)*(c81_2 f l x s v))


def c82_27 (f l x s v : ℝ) : ℝ := ((c78_14 f l x s v)*(c81_0 f l x s v))


def c82_28 (f l x s v : ℝ) : ℝ := ((c78_14 f l x s v)*(c81_1 f l x s v)) + ((c78_15 f l x s v)*(c81_0 f l x s v))


def c82_29 (f l x s v : ℝ) : ℝ := ((c78_15 f l x s v)*(c81_1 f l x s v))


def c82_30 (f l x s v : ℝ) : ℝ := ((c78_14 f l x s v)*(c81_2 f l x s v)) + ((c78_16 f l x s v)*(c81_0 f l x s v))


def c82_31 (f l x s v : ℝ) : ℝ := ((c78_16 f l x s v)*(c81_1 f l x s v)) + ((c78_15 f l x s v)*(c81_2 f l x s v))


def c82_32 (f l x s v : ℝ) : ℝ := ((c78_16 f l x s v)*(c81_2 f l x s v))


def c82_33 (f l x s v : ℝ) : ℝ := ((c78_17 f l x s v)*(c81_0 f l x s v))


def c82_34 (f l x s v : ℝ) : ℝ := ((c78_17 f l x s v)*(c81_1 f l x s v)) + ((c78_18 f l x s v)*(c81_0 f l x s v))


def c82_35 (f l x s v : ℝ) : ℝ := ((c78_18 f l x s v)*(c81_1 f l x s v))


def c82_36 (f l x s v : ℝ) : ℝ := ((c78_17 f l x s v)*(c81_2 f l x s v)) + ((c78_19 f l x s v)*(c81_0 f l x s v))


def c82_37 (f l x s v : ℝ) : ℝ := ((c78_19 f l x s v)*(c81_1 f l x s v)) + ((c78_18 f l x s v)*(c81_2 f l x s v)) + ((c78_20 f l x s v)*(c81_0 f l x s v))


def c82_38 (f l x s v : ℝ) : ℝ := ((c78_20 f l x s v)*(c81_1 f l x s v))


def c82_39 (f l x s v : ℝ) : ℝ := ((c78_19 f l x s v)*(c81_2 f l x s v)) + ((c78_21 f l x s v)*(c81_0 f l x s v))


def c82_40 (f l x s v : ℝ) : ℝ := ((c78_21 f l x s v)*(c81_1 f l x s v)) + ((c78_20 f l x s v)*(c81_2 f l x s v))


def c82_41 (f l x s v : ℝ) : ℝ := ((c78_21 f l x s v)*(c81_2 f l x s v))


def p82 (a E f l x c s v t : ℝ) : ℝ := (c82_0 f l x s v)*(t) + (c82_1 f l x s v)*(t^2) + (c82_2 f l x s v)*(t^3) + (c82_3 f l x s v)*(E*t) + (c82_4 f l x s v)*(E*t^2) + (c82_5 f l x s v)*(E*t^3) + (c82_6 f l x s v)*(E^2*t) + (c82_7 f l x s v)*(E^2*t^2) + (c82_8 f l x s v)*(E^3*t) + (c82_9 f l x s v)*(c*t) + (c82_10 f l x s v)*(c*t^2) + (c82_11 f l x s v)*(c*t^3) + (c82_12 f l x s v)*(c*E*t) + (c82_13 f l x s v)*(c*E*t^2) + (c82_14 f l x s v)*(c*E^2*t) + (c82_15 f l x s v)*(c^2*t) + (c82_16 f l x s v)*(c^2*t^2) + (c82_17 f l x s v)*(c^2*E*t) + (c82_18 f l x s v)*(a*t) + (c82_19 f l x s v)*(a*t^2) + (c82_20 f l x s v)*(a*t^3) + (c82_21 f l x s v)*(a*E*t) + (c82_22 f l x s v)*(a*E*t^2) + (c82_23 f l x s v)*(a*E*t^3) + (c82_24 f l x s v)*(a*E^2*t) + (c82_25 f l x s v)*(a*E^2*t^2) + (c82_26 f l x s v)*(a*E^3*t) + (c82_27 f l x s v)*(a*c*t) + (c82_28 f l x s v)*(a*c*t^2) + (c82_29 f l x s v)*(a*c*t^3) + (c82_30 f l x s v)*(a*c*E*t) + (c82_31 f l x s v)*(a*c*E*t^2) + (c82_32 f l x s v)*(a*c*E^2*t) + (c82_33 f l x s v)*(a^2*t) + (c82_34 f l x s v)*(a^2*t^2) + (c82_35 f l x s v)*(a^2*t^3) + (c82_36 f l x s v)*(a^2*E*t) + (c82_37 f l x s v)*(a^2*E*t^2) + (c82_38 f l x s v)*(a^2*E*t^3) + (c82_39 f l x s v)*(a^2*E^2*t) + (c82_40 f l x s v)*(a^2*E^2*t^2) + (c82_41 f l x s v)*(a^2*E^3*t)


def b83 (f l x s v : ℝ) : ℝ := (b7 f l x s v) + (b11 f l x s v)


def n84 (a E f l x c s v t : ℝ) : ℝ := (n76 a E f l x c s v t) * (n40 a E f l x c s v t)


def c84_0 (f l x s v : ℝ) : ℝ := ((c76_0 f l x s v)*(c40_0 f l x s v))


def c84_1 (f l x s v : ℝ) : ℝ := ((c76_0 f l x s v)*(c40_1 f l x s v))


def c84_2 (f l x s v : ℝ) : ℝ := ((c76_0 f l x s v)*(c40_2 f l x s v)) + ((c76_1 f l x s v)*(c40_0 f l x s v))


def c84_3 (f l x s v : ℝ) : ℝ := ((c76_1 f l x s v)*(c40_1 f l x s v))


def c84_4 (f l x s v : ℝ) : ℝ := ((c76_1 f l x s v)*(c40_2 f l x s v))


def c84_5 (f l x s v : ℝ) : ℝ := ((c76_0 f l x s v)*(c40_3 f l x s v)) + ((c76_2 f l x s v)*(c40_0 f l x s v))


def c84_6 (f l x s v : ℝ) : ℝ := ((c76_2 f l x s v)*(c40_1 f l x s v))


def c84_7 (f l x s v : ℝ) : ℝ := ((c76_1 f l x s v)*(c40_3 f l x s v)) + ((c76_2 f l x s v)*(c40_2 f l x s v))


def c84_8 (f l x s v : ℝ) : ℝ := ((c76_2 f l x s v)*(c40_3 f l x s v))


def c84_9 (f l x s v : ℝ) : ℝ := ((c76_0 f l x s v)*(c40_4 f l x s v)) + ((c76_3 f l x s v)*(c40_0 f l x s v))


def c84_10 (f l x s v : ℝ) : ℝ := ((c76_0 f l x s v)*(c40_5 f l x s v)) + ((c76_3 f l x s v)*(c40_1 f l x s v))


def c84_11 (f l x s v : ℝ) : ℝ := ((c76_0 f l x s v)*(c40_6 f l x s v)) + ((c76_1 f l x s v)*(c40_4 f l x s v)) + ((c76_3 f l x s v)*(c40_2 f l x s v)) + ((c76_4 f l x s v)*(c40_0 f l x s v))


def c84_12 (f l x s v : ℝ) : ℝ := ((c76_1 f l x s v)*(c40_5 f l x s v)) + ((c76_4 f l x s v)*(c40_1 f l x s v))


def c84_13 (f l x s v : ℝ) : ℝ := ((c76_1 f l x s v)*(c40_6 f l x s v)) + ((c76_4 f l x s v)*(c40_2 f l x s v))


def c84_14 (f l x s v : ℝ) : ℝ := ((c76_3 f l x s v)*(c40_3 f l x s v)) + ((c76_2 f l x s v)*(c40_4 f l x s v))


def c84_15 (f l x s v : ℝ) : ℝ := ((c76_2 f l x s v)*(c40_5 f l x s v))


def c84_16 (f l x s v : ℝ) : ℝ := ((c76_4 f l x s v)*(c40_3 f l x s v)) + ((c76_2 f l x s v)*(c40_6 f l x s v))


def c84_17 (f l x s v : ℝ) : ℝ := ((c76_3 f l x s v)*(c40_4 f l x s v))


def c84_18 (f l x s v : ℝ) : ℝ := ((c76_3 f l x s v)*(c40_5 f l x s v))


def c84_19 (f l x s v : ℝ) : ℝ := ((c76_3 f l x s v)*(c40_6 f l x s v)) + ((c76_4 f l x s v)*(c40_4 f l x s v))


def c84_20 (f l x s v : ℝ) : ℝ := ((c76_4 f l x s v)*(c40_5 f l x s v))


def c84_21 (f l x s v : ℝ) : ℝ := ((c76_4 f l x s v)*(c40_6 f l x s v))


def p84 (a E f l x c s v t : ℝ) : ℝ := (c84_0 f l x s v)*(1) + (c84_1 f l x s v)*(t) + (c84_2 f l x s v)*(E) + (c84_3 f l x s v)*(E*t) + (c84_4 f l x s v)*(E^2) + (c84_5 f l x s v)*(c) + (c84_6 f l x s v)*(c*t) + (c84_7 f l x s v)*(c*E) + (c84_8 f l x s v)*(c^2) + (c84_9 f l x s v)*(a) + (c84_10 f l x s v)*(a*t) + (c84_11 f l x s v)*(a*E) + (c84_12 f l x s v)*(a*E*t) + (c84_13 f l x s v)*(a*E^2) + (c84_14 f l x s v)*(a*c) + (c84_15 f l x s v)*(a*c*t) + (c84_16 f l x s v)*(a*c*E) + (c84_17 f l x s v)*(a^2) + (c84_18 f l x s v)*(a^2*t) + (c84_19 f l x s v)*(a^2*E) + (c84_20 f l x s v)*(a^2*E*t) + (c84_21 f l x s v)*(a^2*E^2)


def n85 (a E f l x c s v t : ℝ) : ℝ := (n65 a E f l x c s v t) + (n74 a E f l x c s v t)


def c85_0 (f l x s v : ℝ) : ℝ := (c65_0 f l x s v) + (c74_0 f l x s v)


def c85_1 (f l x s v : ℝ) : ℝ := (c65_1 f l x s v) + (c74_1 f l x s v)


def c85_2 (f l x s v : ℝ) : ℝ := (c65_2 f l x s v) + (c74_2 f l x s v)


def p85 (a E f l x c s v t : ℝ) : ℝ := (c85_0 f l x s v)*(1) + (c85_1 f l x s v)*(t) + (c85_2 f l x s v)*(E)


def n86 (a E f l x c s v t : ℝ) : ℝ := (n84 a E f l x c s v t) * (n85 a E f l x c s v t)


def c86_0 (f l x s v : ℝ) : ℝ := ((c84_0 f l x s v)*(c85_0 f l x s v))


def c86_1 (f l x s v : ℝ) : ℝ := ((c84_0 f l x s v)*(c85_1 f l x s v)) + ((c84_1 f l x s v)*(c85_0 f l x s v))


def c86_2 (f l x s v : ℝ) : ℝ := ((c84_1 f l x s v)*(c85_1 f l x s v))


def c86_3 (f l x s v : ℝ) : ℝ := ((c84_0 f l x s v)*(c85_2 f l x s v)) + ((c84_2 f l x s v)*(c85_0 f l x s v))


def c86_4 (f l x s v : ℝ) : ℝ := ((c84_2 f l x s v)*(c85_1 f l x s v)) + ((c84_1 f l x s v)*(c85_2 f l x s v)) + ((c84_3 f l x s v)*(c85_0 f l x s v))


def c86_5 (f l x s v : ℝ) : ℝ := ((c84_3 f l x s v)*(c85_1 f l x s v))


def c86_6 (f l x s v : ℝ) : ℝ := ((c84_2 f l x s v)*(c85_2 f l x s v)) + ((c84_4 f l x s v)*(c85_0 f l x s v))


def c86_7 (f l x s v : ℝ) : ℝ := ((c84_4 f l x s v)*(c85_1 f l x s v)) + ((c84_3 f l x s v)*(c85_2 f l x s v))


def c86_8 (f l x s v : ℝ) : ℝ := ((c84_4 f l x s v)*(c85_2 f l x s v))


def c86_9 (f l x s v : ℝ) : ℝ := ((c84_5 f l x s v)*(c85_0 f l x s v))


def c86_10 (f l x s v : ℝ) : ℝ := ((c84_5 f l x s v)*(c85_1 f l x s v)) + ((c84_6 f l x s v)*(c85_0 f l x s v))


def c86_11 (f l x s v : ℝ) : ℝ := ((c84_6 f l x s v)*(c85_1 f l x s v))


def c86_12 (f l x s v : ℝ) : ℝ := ((c84_5 f l x s v)*(c85_2 f l x s v)) + ((c84_7 f l x s v)*(c85_0 f l x s v))


def c86_13 (f l x s v : ℝ) : ℝ := ((c84_7 f l x s v)*(c85_1 f l x s v)) + ((c84_6 f l x s v)*(c85_2 f l x s v))


def c86_14 (f l x s v : ℝ) : ℝ := ((c84_7 f l x s v)*(c85_2 f l x s v))


def c86_15 (f l x s v : ℝ) : ℝ := ((c84_8 f l x s v)*(c85_0 f l x s v))


def c86_16 (f l x s v : ℝ) : ℝ := ((c84_8 f l x s v)*(c85_1 f l x s v))


def c86_17 (f l x s v : ℝ) : ℝ := ((c84_8 f l x s v)*(c85_2 f l x s v))


def c86_18 (f l x s v : ℝ) : ℝ := ((c84_9 f l x s v)*(c85_0 f l x s v))


def c86_19 (f l x s v : ℝ) : ℝ := ((c84_9 f l x s v)*(c85_1 f l x s v)) + ((c84_10 f l x s v)*(c85_0 f l x s v))


def c86_20 (f l x s v : ℝ) : ℝ := ((c84_10 f l x s v)*(c85_1 f l x s v))


def c86_21 (f l x s v : ℝ) : ℝ := ((c84_9 f l x s v)*(c85_2 f l x s v)) + ((c84_11 f l x s v)*(c85_0 f l x s v))


def c86_22 (f l x s v : ℝ) : ℝ := ((c84_11 f l x s v)*(c85_1 f l x s v)) + ((c84_10 f l x s v)*(c85_2 f l x s v)) + ((c84_12 f l x s v)*(c85_0 f l x s v))


def c86_23 (f l x s v : ℝ) : ℝ := ((c84_12 f l x s v)*(c85_1 f l x s v))


def c86_24 (f l x s v : ℝ) : ℝ := ((c84_11 f l x s v)*(c85_2 f l x s v)) + ((c84_13 f l x s v)*(c85_0 f l x s v))


def c86_25 (f l x s v : ℝ) : ℝ := ((c84_13 f l x s v)*(c85_1 f l x s v)) + ((c84_12 f l x s v)*(c85_2 f l x s v))


def c86_26 (f l x s v : ℝ) : ℝ := ((c84_13 f l x s v)*(c85_2 f l x s v))


def c86_27 (f l x s v : ℝ) : ℝ := ((c84_14 f l x s v)*(c85_0 f l x s v))


def c86_28 (f l x s v : ℝ) : ℝ := ((c84_14 f l x s v)*(c85_1 f l x s v)) + ((c84_15 f l x s v)*(c85_0 f l x s v))


def c86_29 (f l x s v : ℝ) : ℝ := ((c84_15 f l x s v)*(c85_1 f l x s v))


def c86_30 (f l x s v : ℝ) : ℝ := ((c84_14 f l x s v)*(c85_2 f l x s v)) + ((c84_16 f l x s v)*(c85_0 f l x s v))


def c86_31 (f l x s v : ℝ) : ℝ := ((c84_16 f l x s v)*(c85_1 f l x s v)) + ((c84_15 f l x s v)*(c85_2 f l x s v))


def c86_32 (f l x s v : ℝ) : ℝ := ((c84_16 f l x s v)*(c85_2 f l x s v))


def c86_33 (f l x s v : ℝ) : ℝ := ((c84_17 f l x s v)*(c85_0 f l x s v))


def c86_34 (f l x s v : ℝ) : ℝ := ((c84_17 f l x s v)*(c85_1 f l x s v)) + ((c84_18 f l x s v)*(c85_0 f l x s v))


def c86_35 (f l x s v : ℝ) : ℝ := ((c84_18 f l x s v)*(c85_1 f l x s v))


def c86_36 (f l x s v : ℝ) : ℝ := ((c84_17 f l x s v)*(c85_2 f l x s v)) + ((c84_19 f l x s v)*(c85_0 f l x s v))


def c86_37 (f l x s v : ℝ) : ℝ := ((c84_19 f l x s v)*(c85_1 f l x s v)) + ((c84_18 f l x s v)*(c85_2 f l x s v)) + ((c84_20 f l x s v)*(c85_0 f l x s v))


def c86_38 (f l x s v : ℝ) : ℝ := ((c84_20 f l x s v)*(c85_1 f l x s v))


def c86_39 (f l x s v : ℝ) : ℝ := ((c84_19 f l x s v)*(c85_2 f l x s v)) + ((c84_21 f l x s v)*(c85_0 f l x s v))


def c86_40 (f l x s v : ℝ) : ℝ := ((c84_21 f l x s v)*(c85_1 f l x s v)) + ((c84_20 f l x s v)*(c85_2 f l x s v))


def c86_41 (f l x s v : ℝ) : ℝ := ((c84_21 f l x s v)*(c85_2 f l x s v))


def p86 (a E f l x c s v t : ℝ) : ℝ := (c86_0 f l x s v)*(1) + (c86_1 f l x s v)*(t) + (c86_2 f l x s v)*(t^2) + (c86_3 f l x s v)*(E) + (c86_4 f l x s v)*(E*t) + (c86_5 f l x s v)*(E*t^2) + (c86_6 f l x s v)*(E^2) + (c86_7 f l x s v)*(E^2*t) + (c86_8 f l x s v)*(E^3) + (c86_9 f l x s v)*(c) + (c86_10 f l x s v)*(c*t) + (c86_11 f l x s v)*(c*t^2) + (c86_12 f l x s v)*(c*E) + (c86_13 f l x s v)*(c*E*t) + (c86_14 f l x s v)*(c*E^2) + (c86_15 f l x s v)*(c^2) + (c86_16 f l x s v)*(c^2*t) + (c86_17 f l x s v)*(c^2*E) + (c86_18 f l x s v)*(a) + (c86_19 f l x s v)*(a*t) + (c86_20 f l x s v)*(a*t^2) + (c86_21 f l x s v)*(a*E) + (c86_22 f l x s v)*(a*E*t) + (c86_23 f l x s v)*(a*E*t^2) + (c86_24 f l x s v)*(a*E^2) + (c86_25 f l x s v)*(a*E^2*t) + (c86_26 f l x s v)*(a*E^3) + (c86_27 f l x s v)*(a*c) + (c86_28 f l x s v)*(a*c*t) + (c86_29 f l x s v)*(a*c*t^2) + (c86_30 f l x s v)*(a*c*E) + (c86_31 f l x s v)*(a*c*E*t) + (c86_32 f l x s v)*(a*c*E^2) + (c86_33 f l x s v)*(a^2) + (c86_34 f l x s v)*(a^2*t) + (c86_35 f l x s v)*(a^2*t^2) + (c86_36 f l x s v)*(a^2*E) + (c86_37 f l x s v)*(a^2*E*t) + (c86_38 f l x s v)*(a^2*E*t^2) + (c86_39 f l x s v)*(a^2*E^2) + (c86_40 f l x s v)*(a^2*E^2*t) + (c86_41 f l x s v)*(a^2*E^3)


def n87 (a E f l x c s v t : ℝ) : ℝ := (n17 a E f l x c s v t) * (n1 a E f l x c s v t)


def c87_0 (f l x s v : ℝ) : ℝ := ((c17_0 f l x s v)*(c1_0 f l x s v))


def c87_1 (f l x s v : ℝ) : ℝ := ((c17_1 f l x s v)*(c1_0 f l x s v))


def p87 (a E f l x c s v t : ℝ) : ℝ := (c87_0 f l x s v)*(E) + (c87_1 f l x s v)*(E*t)


def n88 (a E f l x c s v t : ℝ) : ℝ := (n87 a E f l x c s v t) * (n58 a E f l x c s v t)


def c88_0 (f l x s v : ℝ) : ℝ := ((c87_0 f l x s v)*(c58_0 f l x s v))


def c88_1 (f l x s v : ℝ) : ℝ := ((c87_1 f l x s v)*(c58_0 f l x s v)) + ((c87_0 f l x s v)*(c58_1 f l x s v))


def c88_2 (f l x s v : ℝ) : ℝ := ((c87_1 f l x s v)*(c58_1 f l x s v))


def c88_3 (f l x s v : ℝ) : ℝ := ((c87_0 f l x s v)*(c58_2 f l x s v))


def c88_4 (f l x s v : ℝ) : ℝ := ((c87_1 f l x s v)*(c58_2 f l x s v))


def c88_5 (f l x s v : ℝ) : ℝ := ((c87_0 f l x s v)*(c58_3 f l x s v))


def c88_6 (f l x s v : ℝ) : ℝ := ((c87_1 f l x s v)*(c58_3 f l x s v))


def c88_7 (f l x s v : ℝ) : ℝ := ((c87_0 f l x s v)*(c58_4 f l x s v))


def c88_8 (f l x s v : ℝ) : ℝ := ((c87_1 f l x s v)*(c58_4 f l x s v)) + ((c87_0 f l x s v)*(c58_5 f l x s v))


def c88_9 (f l x s v : ℝ) : ℝ := ((c87_1 f l x s v)*(c58_5 f l x s v))


def c88_10 (f l x s v : ℝ) : ℝ := ((c87_0 f l x s v)*(c58_6 f l x s v))


def c88_11 (f l x s v : ℝ) : ℝ := ((c87_1 f l x s v)*(c58_6 f l x s v))


def p88 (a E f l x c s v t : ℝ) : ℝ := (c88_0 f l x s v)*(E) + (c88_1 f l x s v)*(E*t) + (c88_2 f l x s v)*(E*t^2) + (c88_3 f l x s v)*(E^2) + (c88_4 f l x s v)*(E^2*t) + (c88_5 f l x s v)*(c*E) + (c88_6 f l x s v)*(c*E*t) + (c88_7 f l x s v)*(a*E) + (c88_8 f l x s v)*(a*E*t) + (c88_9 f l x s v)*(a*E*t^2) + (c88_10 f l x s v)*(a*E^2) + (c88_11 f l x s v)*(a*E^2*t)


def n89 (a E f l x c s v t : ℝ) : ℝ := (n88 a E f l x c s v t) * (n5 a E f l x c s v t)


def c89_0 (f l x s v : ℝ) : ℝ := ((c88_0 f l x s v)*(c5_0 f l x s v))


def c89_1 (f l x s v : ℝ) : ℝ := ((c88_1 f l x s v)*(c5_0 f l x s v))


def c89_2 (f l x s v : ℝ) : ℝ := ((c88_2 f l x s v)*(c5_0 f l x s v))


def c89_3 (f l x s v : ℝ) : ℝ := ((c88_3 f l x s v)*(c5_0 f l x s v))


def c89_4 (f l x s v : ℝ) : ℝ := ((c88_4 f l x s v)*(c5_0 f l x s v))


def c89_5 (f l x s v : ℝ) : ℝ := ((c88_5 f l x s v)*(c5_0 f l x s v))


def c89_6 (f l x s v : ℝ) : ℝ := ((c88_6 f l x s v)*(c5_0 f l x s v))


def c89_7 (f l x s v : ℝ) : ℝ := ((c88_7 f l x s v)*(c5_0 f l x s v))


def c89_8 (f l x s v : ℝ) : ℝ := ((c88_8 f l x s v)*(c5_0 f l x s v))


def c89_9 (f l x s v : ℝ) : ℝ := ((c88_9 f l x s v)*(c5_0 f l x s v))


def c89_10 (f l x s v : ℝ) : ℝ := ((c88_10 f l x s v)*(c5_0 f l x s v))


def c89_11 (f l x s v : ℝ) : ℝ := ((c88_11 f l x s v)*(c5_0 f l x s v))


def p89 (a E f l x c s v t : ℝ) : ℝ := (c89_0 f l x s v)*(c*E) + (c89_1 f l x s v)*(c*E*t) + (c89_2 f l x s v)*(c*E*t^2) + (c89_3 f l x s v)*(c*E^2) + (c89_4 f l x s v)*(c*E^2*t) + (c89_5 f l x s v)*(c^2*E) + (c89_6 f l x s v)*(c^2*E*t) + (c89_7 f l x s v)*(a*c*E) + (c89_8 f l x s v)*(a*c*E*t) + (c89_9 f l x s v)*(a*c*E*t^2) + (c89_10 f l x s v)*(a*c*E^2) + (c89_11 f l x s v)*(a*c*E^2*t)


def n90 (a E f l x c s v t : ℝ) : ℝ := (n89 a E f l x c s v t) * (b11 f l x s v)


def c90_0 (f l x s v : ℝ) : ℝ := ((c89_0 f l x s v)*(b11 f l x s v))


def c90_1 (f l x s v : ℝ) : ℝ := ((c89_1 f l x s v)*(b11 f l x s v))


def c90_2 (f l x s v : ℝ) : ℝ := ((c89_2 f l x s v)*(b11 f l x s v))


def c90_3 (f l x s v : ℝ) : ℝ := ((c89_3 f l x s v)*(b11 f l x s v))


def c90_4 (f l x s v : ℝ) : ℝ := ((c89_4 f l x s v)*(b11 f l x s v))


def c90_5 (f l x s v : ℝ) : ℝ := ((c89_5 f l x s v)*(b11 f l x s v))


def c90_6 (f l x s v : ℝ) : ℝ := ((c89_6 f l x s v)*(b11 f l x s v))


def c90_7 (f l x s v : ℝ) : ℝ := ((c89_7 f l x s v)*(b11 f l x s v))


def c90_8 (f l x s v : ℝ) : ℝ := ((c89_8 f l x s v)*(b11 f l x s v))


def c90_9 (f l x s v : ℝ) : ℝ := ((c89_9 f l x s v)*(b11 f l x s v))


def c90_10 (f l x s v : ℝ) : ℝ := ((c89_10 f l x s v)*(b11 f l x s v))


def c90_11 (f l x s v : ℝ) : ℝ := ((c89_11 f l x s v)*(b11 f l x s v))


def p90 (a E f l x c s v t : ℝ) : ℝ := (c90_0 f l x s v)*(c*E) + (c90_1 f l x s v)*(c*E*t) + (c90_2 f l x s v)*(c*E*t^2) + (c90_3 f l x s v)*(c*E^2) + (c90_4 f l x s v)*(c*E^2*t) + (c90_5 f l x s v)*(c^2*E) + (c90_6 f l x s v)*(c^2*E*t) + (c90_7 f l x s v)*(a*c*E) + (c90_8 f l x s v)*(a*c*E*t) + (c90_9 f l x s v)*(a*c*E*t^2) + (c90_10 f l x s v)*(a*c*E^2) + (c90_11 f l x s v)*(a*c*E^2*t)


def n91 (a E f l x c s v t : ℝ) : ℝ := (n90 a E f l x c s v t) * (b12 f l x s v)


def c91_0 (f l x s v : ℝ) : ℝ := ((c90_0 f l x s v)*(b12 f l x s v))


def c91_1 (f l x s v : ℝ) : ℝ := ((c90_1 f l x s v)*(b12 f l x s v))


def c91_2 (f l x s v : ℝ) : ℝ := ((c90_2 f l x s v)*(b12 f l x s v))


def c91_3 (f l x s v : ℝ) : ℝ := ((c90_3 f l x s v)*(b12 f l x s v))


def c91_4 (f l x s v : ℝ) : ℝ := ((c90_4 f l x s v)*(b12 f l x s v))


def c91_5 (f l x s v : ℝ) : ℝ := ((c90_5 f l x s v)*(b12 f l x s v))


def c91_6 (f l x s v : ℝ) : ℝ := ((c90_6 f l x s v)*(b12 f l x s v))


def c91_7 (f l x s v : ℝ) : ℝ := ((c90_7 f l x s v)*(b12 f l x s v))


def c91_8 (f l x s v : ℝ) : ℝ := ((c90_8 f l x s v)*(b12 f l x s v))


def c91_9 (f l x s v : ℝ) : ℝ := ((c90_9 f l x s v)*(b12 f l x s v))


def c91_10 (f l x s v : ℝ) : ℝ := ((c90_10 f l x s v)*(b12 f l x s v))


def c91_11 (f l x s v : ℝ) : ℝ := ((c90_11 f l x s v)*(b12 f l x s v))


def p91 (a E f l x c s v t : ℝ) : ℝ := (c91_0 f l x s v)*(c*E) + (c91_1 f l x s v)*(c*E*t) + (c91_2 f l x s v)*(c*E*t^2) + (c91_3 f l x s v)*(c*E^2) + (c91_4 f l x s v)*(c*E^2*t) + (c91_5 f l x s v)*(c^2*E) + (c91_6 f l x s v)*(c^2*E*t) + (c91_7 f l x s v)*(a*c*E) + (c91_8 f l x s v)*(a*c*E*t) + (c91_9 f l x s v)*(a*c*E*t^2) + (c91_10 f l x s v)*(a*c*E^2) + (c91_11 f l x s v)*(a*c*E^2*t)


def n92 (a E f l x c s v t : ℝ) : ℝ := (-(n91 a E f l x c s v t))


def c92_0 (f l x s v : ℝ) : ℝ := (-(c91_0 f l x s v))


def c92_1 (f l x s v : ℝ) : ℝ := (-(c91_1 f l x s v))


def c92_2 (f l x s v : ℝ) : ℝ := (-(c91_2 f l x s v))


def c92_3 (f l x s v : ℝ) : ℝ := (-(c91_3 f l x s v))


def c92_4 (f l x s v : ℝ) : ℝ := (-(c91_4 f l x s v))


def c92_5 (f l x s v : ℝ) : ℝ := (-(c91_5 f l x s v))


def c92_6 (f l x s v : ℝ) : ℝ := (-(c91_6 f l x s v))


def c92_7 (f l x s v : ℝ) : ℝ := (-(c91_7 f l x s v))


def c92_8 (f l x s v : ℝ) : ℝ := (-(c91_8 f l x s v))


def c92_9 (f l x s v : ℝ) : ℝ := (-(c91_9 f l x s v))


def c92_10 (f l x s v : ℝ) : ℝ := (-(c91_10 f l x s v))


def c92_11 (f l x s v : ℝ) : ℝ := (-(c91_11 f l x s v))


def p92 (a E f l x c s v t : ℝ) : ℝ := (c92_0 f l x s v)*(c*E) + (c92_1 f l x s v)*(c*E*t) + (c92_2 f l x s v)*(c*E*t^2) + (c92_3 f l x s v)*(c*E^2) + (c92_4 f l x s v)*(c*E^2*t) + (c92_5 f l x s v)*(c^2*E) + (c92_6 f l x s v)*(c^2*E*t) + (c92_7 f l x s v)*(a*c*E) + (c92_8 f l x s v)*(a*c*E*t) + (c92_9 f l x s v)*(a*c*E*t^2) + (c92_10 f l x s v)*(a*c*E^2) + (c92_11 f l x s v)*(a*c*E^2*t)


def n93 (a E f l x c s v t : ℝ) : ℝ := (n86 a E f l x c s v t) + (n92 a E f l x c s v t)


def c93_0 (f l x s v : ℝ) : ℝ := (c86_0 f l x s v)


def c93_1 (f l x s v : ℝ) : ℝ := (c86_1 f l x s v)


def c93_2 (f l x s v : ℝ) : ℝ := (c86_2 f l x s v)


def c93_3 (f l x s v : ℝ) : ℝ := (c86_3 f l x s v)


def c93_4 (f l x s v : ℝ) : ℝ := (c86_4 f l x s v)


def c93_5 (f l x s v : ℝ) : ℝ := (c86_5 f l x s v)


def c93_6 (f l x s v : ℝ) : ℝ := (c86_6 f l x s v)


def c93_7 (f l x s v : ℝ) : ℝ := (c86_7 f l x s v)


def c93_8 (f l x s v : ℝ) : ℝ := (c86_8 f l x s v)


def c93_9 (f l x s v : ℝ) : ℝ := (c86_9 f l x s v)


def c93_10 (f l x s v : ℝ) : ℝ := (c86_10 f l x s v)


def c93_11 (f l x s v : ℝ) : ℝ := (c86_11 f l x s v)


def c93_12 (f l x s v : ℝ) : ℝ := (c86_12 f l x s v) + (c92_0 f l x s v)


def c93_13 (f l x s v : ℝ) : ℝ := (c86_13 f l x s v) + (c92_1 f l x s v)


def c93_14 (f l x s v : ℝ) : ℝ := (c92_2 f l x s v)


def c93_15 (f l x s v : ℝ) : ℝ := (c86_14 f l x s v) + (c92_3 f l x s v)


def c93_16 (f l x s v : ℝ) : ℝ := (c92_4 f l x s v)


def c93_17 (f l x s v : ℝ) : ℝ := (c86_15 f l x s v)


def c93_18 (f l x s v : ℝ) : ℝ := (c86_16 f l x s v)


def c93_19 (f l x s v : ℝ) : ℝ := (c86_17 f l x s v) + (c92_5 f l x s v)


def c93_20 (f l x s v : ℝ) : ℝ := (c92_6 f l x s v)


def c93_21 (f l x s v : ℝ) : ℝ := (c86_18 f l x s v)


def c93_22 (f l x s v : ℝ) : ℝ := (c86_19 f l x s v)


def c93_23 (f l x s v : ℝ) : ℝ := (c86_20 f l x s v)


def c93_24 (f l x s v : ℝ) : ℝ := (c86_21 f l x s v)


def c93_25 (f l x s v : ℝ) : ℝ := (c86_22 f l x s v)


def c93_26 (f l x s v : ℝ) : ℝ := (c86_23 f l x s v)


def c93_27 (f l x s v : ℝ) : ℝ := (c86_24 f l x s v)


def c93_28 (f l x s v : ℝ) : ℝ := (c86_25 f l x s v)


def c93_29 (f l x s v : ℝ) : ℝ := (c86_26 f l x s v)


def c93_30 (f l x s v : ℝ) : ℝ := (c86_27 f l x s v)


def c93_31 (f l x s v : ℝ) : ℝ := (c86_28 f l x s v)


def c93_32 (f l x s v : ℝ) : ℝ := (c86_29 f l x s v)


def c93_33 (f l x s v : ℝ) : ℝ := (c86_30 f l x s v) + (c92_7 f l x s v)


def c93_34 (f l x s v : ℝ) : ℝ := (c86_31 f l x s v) + (c92_8 f l x s v)


def c93_35 (f l x s v : ℝ) : ℝ := (c92_9 f l x s v)


def c93_36 (f l x s v : ℝ) : ℝ := (c86_32 f l x s v) + (c92_10 f l x s v)


def c93_37 (f l x s v : ℝ) : ℝ := (c92_11 f l x s v)


def c93_38 (f l x s v : ℝ) : ℝ := (c86_33 f l x s v)


def c93_39 (f l x s v : ℝ) : ℝ := (c86_34 f l x s v)


def c93_40 (f l x s v : ℝ) : ℝ := (c86_35 f l x s v)


def c93_41 (f l x s v : ℝ) : ℝ := (c86_36 f l x s v)


def c93_42 (f l x s v : ℝ) : ℝ := (c86_37 f l x s v)


def c93_43 (f l x s v : ℝ) : ℝ := (c86_38 f l x s v)


def c93_44 (f l x s v : ℝ) : ℝ := (c86_39 f l x s v)


def c93_45 (f l x s v : ℝ) : ℝ := (c86_40 f l x s v)


def c93_46 (f l x s v : ℝ) : ℝ := (c86_41 f l x s v)


def p93 (a E f l x c s v t : ℝ) : ℝ := (c93_0 f l x s v)*(1) + (c93_1 f l x s v)*(t) + (c93_2 f l x s v)*(t^2) + (c93_3 f l x s v)*(E) + (c93_4 f l x s v)*(E*t) + (c93_5 f l x s v)*(E*t^2) + (c93_6 f l x s v)*(E^2) + (c93_7 f l x s v)*(E^2*t) + (c93_8 f l x s v)*(E^3) + (c93_9 f l x s v)*(c) + (c93_10 f l x s v)*(c*t) + (c93_11 f l x s v)*(c*t^2) + (c93_12 f l x s v)*(c*E) + (c93_13 f l x s v)*(c*E*t) + (c93_14 f l x s v)*(c*E*t^2) + (c93_15 f l x s v)*(c*E^2) + (c93_16 f l x s v)*(c*E^2*t) + (c93_17 f l x s v)*(c^2) + (c93_18 f l x s v)*(c^2*t) + (c93_19 f l x s v)*(c^2*E) + (c93_20 f l x s v)*(c^2*E*t) + (c93_21 f l x s v)*(a) + (c93_22 f l x s v)*(a*t) + (c93_23 f l x s v)*(a*t^2) + (c93_24 f l x s v)*(a*E) + (c93_25 f l x s v)*(a*E*t) + (c93_26 f l x s v)*(a*E*t^2) + (c93_27 f l x s v)*(a*E^2) + (c93_28 f l x s v)*(a*E^2*t) + (c93_29 f l x s v)*(a*E^3) + (c93_30 f l x s v)*(a*c) + (c93_31 f l x s v)*(a*c*t) + (c93_32 f l x s v)*(a*c*t^2) + (c93_33 f l x s v)*(a*c*E) + (c93_34 f l x s v)*(a*c*E*t) + (c93_35 f l x s v)*(a*c*E*t^2) + (c93_36 f l x s v)*(a*c*E^2) + (c93_37 f l x s v)*(a*c*E^2*t) + (c93_38 f l x s v)*(a^2) + (c93_39 f l x s v)*(a^2*t) + (c93_40 f l x s v)*(a^2*t^2) + (c93_41 f l x s v)*(a^2*E) + (c93_42 f l x s v)*(a^2*E*t) + (c93_43 f l x s v)*(a^2*E*t^2) + (c93_44 f l x s v)*(a^2*E^2) + (c93_45 f l x s v)*(a^2*E^2*t) + (c93_46 f l x s v)*(a^2*E^3)


def n94 (a E f l x c s v t : ℝ) : ℝ := (b83 f l x s v) * (n93 a E f l x c s v t)


def c94_0 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_0 f l x s v))


def c94_1 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_1 f l x s v))


def c94_2 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_2 f l x s v))


def c94_3 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_3 f l x s v))


def c94_4 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_4 f l x s v))


def c94_5 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_5 f l x s v))


def c94_6 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_6 f l x s v))


def c94_7 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_7 f l x s v))


def c94_8 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_8 f l x s v))


def c94_9 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_9 f l x s v))


def c94_10 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_10 f l x s v))


def c94_11 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_11 f l x s v))


def c94_12 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_12 f l x s v))


def c94_13 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_13 f l x s v))


def c94_14 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_14 f l x s v))


def c94_15 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_15 f l x s v))


def c94_16 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_16 f l x s v))


def c94_17 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_17 f l x s v))


def c94_18 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_18 f l x s v))


def c94_19 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_19 f l x s v))


def c94_20 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_20 f l x s v))


def c94_21 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_21 f l x s v))


def c94_22 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_22 f l x s v))


def c94_23 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_23 f l x s v))


def c94_24 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_24 f l x s v))


def c94_25 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_25 f l x s v))


def c94_26 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_26 f l x s v))


def c94_27 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_27 f l x s v))


def c94_28 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_28 f l x s v))


def c94_29 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_29 f l x s v))


def c94_30 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_30 f l x s v))


def c94_31 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_31 f l x s v))


def c94_32 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_32 f l x s v))


def c94_33 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_33 f l x s v))


def c94_34 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_34 f l x s v))


def c94_35 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_35 f l x s v))


def c94_36 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_36 f l x s v))


def c94_37 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_37 f l x s v))


def c94_38 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_38 f l x s v))


def c94_39 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_39 f l x s v))


def c94_40 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_40 f l x s v))


def c94_41 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_41 f l x s v))


def c94_42 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_42 f l x s v))


def c94_43 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_43 f l x s v))


def c94_44 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_44 f l x s v))


def c94_45 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_45 f l x s v))


def c94_46 (f l x s v : ℝ) : ℝ := ((b83 f l x s v)*(c93_46 f l x s v))


def p94 (a E f l x c s v t : ℝ) : ℝ := (c94_0 f l x s v)*(1) + (c94_1 f l x s v)*(t) + (c94_2 f l x s v)*(t^2) + (c94_3 f l x s v)*(E) + (c94_4 f l x s v)*(E*t) + (c94_5 f l x s v)*(E*t^2) + (c94_6 f l x s v)*(E^2) + (c94_7 f l x s v)*(E^2*t) + (c94_8 f l x s v)*(E^3) + (c94_9 f l x s v)*(c) + (c94_10 f l x s v)*(c*t) + (c94_11 f l x s v)*(c*t^2) + (c94_12 f l x s v)*(c*E) + (c94_13 f l x s v)*(c*E*t) + (c94_14 f l x s v)*(c*E*t^2) + (c94_15 f l x s v)*(c*E^2) + (c94_16 f l x s v)*(c*E^2*t) + (c94_17 f l x s v)*(c^2) + (c94_18 f l x s v)*(c^2*t) + (c94_19 f l x s v)*(c^2*E) + (c94_20 f l x s v)*(c^2*E*t) + (c94_21 f l x s v)*(a) + (c94_22 f l x s v)*(a*t) + (c94_23 f l x s v)*(a*t^2) + (c94_24 f l x s v)*(a*E) + (c94_25 f l x s v)*(a*E*t) + (c94_26 f l x s v)*(a*E*t^2) + (c94_27 f l x s v)*(a*E^2) + (c94_28 f l x s v)*(a*E^2*t) + (c94_29 f l x s v)*(a*E^3) + (c94_30 f l x s v)*(a*c) + (c94_31 f l x s v)*(a*c*t) + (c94_32 f l x s v)*(a*c*t^2) + (c94_33 f l x s v)*(a*c*E) + (c94_34 f l x s v)*(a*c*E*t) + (c94_35 f l x s v)*(a*c*E*t^2) + (c94_36 f l x s v)*(a*c*E^2) + (c94_37 f l x s v)*(a*c*E^2*t) + (c94_38 f l x s v)*(a^2) + (c94_39 f l x s v)*(a^2*t) + (c94_40 f l x s v)*(a^2*t^2) + (c94_41 f l x s v)*(a^2*E) + (c94_42 f l x s v)*(a^2*E*t) + (c94_43 f l x s v)*(a^2*E*t^2) + (c94_44 f l x s v)*(a^2*E^2) + (c94_45 f l x s v)*(a^2*E^2*t) + (c94_46 f l x s v)*(a^2*E^3)


def n95 (a E f l x c s v t : ℝ) : ℝ := (n82 a E f l x c s v t) + (n94 a E f l x c s v t)


def c95_0 (f l x s v : ℝ) : ℝ := (c94_0 f l x s v)


def c95_1 (f l x s v : ℝ) : ℝ := (c82_0 f l x s v) + (c94_1 f l x s v)


def c95_2 (f l x s v : ℝ) : ℝ := (c82_1 f l x s v) + (c94_2 f l x s v)


def c95_3 (f l x s v : ℝ) : ℝ := (c82_2 f l x s v)


def c95_4 (f l x s v : ℝ) : ℝ := (c94_3 f l x s v)


def c95_5 (f l x s v : ℝ) : ℝ := (c82_3 f l x s v) + (c94_4 f l x s v)


def c95_6 (f l x s v : ℝ) : ℝ := (c82_4 f l x s v) + (c94_5 f l x s v)


def c95_7 (f l x s v : ℝ) : ℝ := (c82_5 f l x s v)


def c95_8 (f l x s v : ℝ) : ℝ := (c94_6 f l x s v)


def c95_9 (f l x s v : ℝ) : ℝ := (c82_6 f l x s v) + (c94_7 f l x s v)


def c95_10 (f l x s v : ℝ) : ℝ := (c82_7 f l x s v)


def c95_11 (f l x s v : ℝ) : ℝ := (c94_8 f l x s v)


def c95_12 (f l x s v : ℝ) : ℝ := (c82_8 f l x s v)


def c95_13 (f l x s v : ℝ) : ℝ := (c94_9 f l x s v)


def c95_14 (f l x s v : ℝ) : ℝ := (c82_9 f l x s v) + (c94_10 f l x s v)


def c95_15 (f l x s v : ℝ) : ℝ := (c82_10 f l x s v) + (c94_11 f l x s v)


def c95_16 (f l x s v : ℝ) : ℝ := (c82_11 f l x s v)


def c95_17 (f l x s v : ℝ) : ℝ := (c94_12 f l x s v)


def c95_18 (f l x s v : ℝ) : ℝ := (c82_12 f l x s v) + (c94_13 f l x s v)


def c95_19 (f l x s v : ℝ) : ℝ := (c82_13 f l x s v) + (c94_14 f l x s v)


def c95_20 (f l x s v : ℝ) : ℝ := (c94_15 f l x s v)


def c95_21 (f l x s v : ℝ) : ℝ := (c82_14 f l x s v) + (c94_16 f l x s v)


def c95_22 (f l x s v : ℝ) : ℝ := (c94_17 f l x s v)


def c95_23 (f l x s v : ℝ) : ℝ := (c82_15 f l x s v) + (c94_18 f l x s v)


def c95_24 (f l x s v : ℝ) : ℝ := (c82_16 f l x s v)


def c95_25 (f l x s v : ℝ) : ℝ := (c94_19 f l x s v)


def c95_26 (f l x s v : ℝ) : ℝ := (c82_17 f l x s v) + (c94_20 f l x s v)


def c95_27 (f l x s v : ℝ) : ℝ := (c94_21 f l x s v)


def c95_28 (f l x s v : ℝ) : ℝ := (c82_18 f l x s v) + (c94_22 f l x s v)


def c95_29 (f l x s v : ℝ) : ℝ := (c82_19 f l x s v) + (c94_23 f l x s v)


def c95_30 (f l x s v : ℝ) : ℝ := (c82_20 f l x s v)


def c95_31 (f l x s v : ℝ) : ℝ := (c94_24 f l x s v)


def c95_32 (f l x s v : ℝ) : ℝ := (c82_21 f l x s v) + (c94_25 f l x s v)


def c95_33 (f l x s v : ℝ) : ℝ := (c82_22 f l x s v) + (c94_26 f l x s v)


def c95_34 (f l x s v : ℝ) : ℝ := (c82_23 f l x s v)


def c95_35 (f l x s v : ℝ) : ℝ := (c94_27 f l x s v)


def c95_36 (f l x s v : ℝ) : ℝ := (c82_24 f l x s v) + (c94_28 f l x s v)


def c95_37 (f l x s v : ℝ) : ℝ := (c82_25 f l x s v)


def c95_38 (f l x s v : ℝ) : ℝ := (c94_29 f l x s v)


def c95_39 (f l x s v : ℝ) : ℝ := (c82_26 f l x s v)


def c95_40 (f l x s v : ℝ) : ℝ := (c94_30 f l x s v)


def c95_41 (f l x s v : ℝ) : ℝ := (c82_27 f l x s v) + (c94_31 f l x s v)


def c95_42 (f l x s v : ℝ) : ℝ := (c82_28 f l x s v) + (c94_32 f l x s v)


def c95_43 (f l x s v : ℝ) : ℝ := (c82_29 f l x s v)


def c95_44 (f l x s v : ℝ) : ℝ := (c94_33 f l x s v)


def c95_45 (f l x s v : ℝ) : ℝ := (c82_30 f l x s v) + (c94_34 f l x s v)


def c95_46 (f l x s v : ℝ) : ℝ := (c82_31 f l x s v) + (c94_35 f l x s v)


def c95_47 (f l x s v : ℝ) : ℝ := (c94_36 f l x s v)


def c95_48 (f l x s v : ℝ) : ℝ := (c82_32 f l x s v) + (c94_37 f l x s v)


def c95_49 (f l x s v : ℝ) : ℝ := (c94_38 f l x s v)


def c95_50 (f l x s v : ℝ) : ℝ := (c82_33 f l x s v) + (c94_39 f l x s v)


def c95_51 (f l x s v : ℝ) : ℝ := (c82_34 f l x s v) + (c94_40 f l x s v)


def c95_52 (f l x s v : ℝ) : ℝ := (c82_35 f l x s v)


def c95_53 (f l x s v : ℝ) : ℝ := (c94_41 f l x s v)


def c95_54 (f l x s v : ℝ) : ℝ := (c82_36 f l x s v) + (c94_42 f l x s v)


def c95_55 (f l x s v : ℝ) : ℝ := (c82_37 f l x s v) + (c94_43 f l x s v)


def c95_56 (f l x s v : ℝ) : ℝ := (c82_38 f l x s v)


def c95_57 (f l x s v : ℝ) : ℝ := (c94_44 f l x s v)


def c95_58 (f l x s v : ℝ) : ℝ := (c82_39 f l x s v) + (c94_45 f l x s v)


def c95_59 (f l x s v : ℝ) : ℝ := (c82_40 f l x s v)


def c95_60 (f l x s v : ℝ) : ℝ := (c94_46 f l x s v)


def c95_61 (f l x s v : ℝ) : ℝ := (c82_41 f l x s v)


def p95 (a E f l x c s v t : ℝ) : ℝ := (c95_0 f l x s v)*(1) + (c95_1 f l x s v)*(t) + (c95_2 f l x s v)*(t^2) + (c95_3 f l x s v)*(t^3) + (c95_4 f l x s v)*(E) + (c95_5 f l x s v)*(E*t) + (c95_6 f l x s v)*(E*t^2) + (c95_7 f l x s v)*(E*t^3) + (c95_8 f l x s v)*(E^2) + (c95_9 f l x s v)*(E^2*t) + (c95_10 f l x s v)*(E^2*t^2) + (c95_11 f l x s v)*(E^3) + (c95_12 f l x s v)*(E^3*t) + (c95_13 f l x s v)*(c) + (c95_14 f l x s v)*(c*t) + (c95_15 f l x s v)*(c*t^2) + (c95_16 f l x s v)*(c*t^3) + (c95_17 f l x s v)*(c*E) + (c95_18 f l x s v)*(c*E*t) + (c95_19 f l x s v)*(c*E*t^2) + (c95_20 f l x s v)*(c*E^2) + (c95_21 f l x s v)*(c*E^2*t) + (c95_22 f l x s v)*(c^2) + (c95_23 f l x s v)*(c^2*t) + (c95_24 f l x s v)*(c^2*t^2) + (c95_25 f l x s v)*(c^2*E) + (c95_26 f l x s v)*(c^2*E*t) + (c95_27 f l x s v)*(a) + (c95_28 f l x s v)*(a*t) + (c95_29 f l x s v)*(a*t^2) + (c95_30 f l x s v)*(a*t^3) + (c95_31 f l x s v)*(a*E) + (c95_32 f l x s v)*(a*E*t) + (c95_33 f l x s v)*(a*E*t^2) + (c95_34 f l x s v)*(a*E*t^3) + (c95_35 f l x s v)*(a*E^2) + (c95_36 f l x s v)*(a*E^2*t) + (c95_37 f l x s v)*(a*E^2*t^2) + (c95_38 f l x s v)*(a*E^3) + (c95_39 f l x s v)*(a*E^3*t) + (c95_40 f l x s v)*(a*c) + (c95_41 f l x s v)*(a*c*t) + (c95_42 f l x s v)*(a*c*t^2) + (c95_43 f l x s v)*(a*c*t^3) + (c95_44 f l x s v)*(a*c*E) + (c95_45 f l x s v)*(a*c*E*t) + (c95_46 f l x s v)*(a*c*E*t^2) + (c95_47 f l x s v)*(a*c*E^2) + (c95_48 f l x s v)*(a*c*E^2*t) + (c95_49 f l x s v)*(a^2) + (c95_50 f l x s v)*(a^2*t) + (c95_51 f l x s v)*(a^2*t^2) + (c95_52 f l x s v)*(a^2*t^3) + (c95_53 f l x s v)*(a^2*E) + (c95_54 f l x s v)*(a^2*E*t) + (c95_55 f l x s v)*(a^2*E*t^2) + (c95_56 f l x s v)*(a^2*E*t^3) + (c95_57 f l x s v)*(a^2*E^2) + (c95_58 f l x s v)*(a^2*E^2*t) + (c95_59 f l x s v)*(a^2*E^2*t^2) + (c95_60 f l x s v)*(a^2*E^3) + (c95_61 f l x s v)*(a^2*E^3*t)


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
