import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientComposition7

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation0

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation1

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation2

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation3

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation4

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation5

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation6

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation7

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation8

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation9

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation10

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation11

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation12

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation13

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation14

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation15

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation16

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation17

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation18

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation19

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation20

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation21

import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSignsCancellation22

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c0_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c0_0 f x s v w := by
  dsimp only [c0_0]
  positivity


theorem sign_c1_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c1_0 f x s v w := by
  dsimp only [c1_0]
  positivity


theorem sign_b2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b2 f x s v w := by
  dsimp only [b2]
  positivity


theorem sign_b3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b3 f x s v w := by
  dsimp only [b3]
  positivity


theorem sign_c4_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c4_0 f x s v w := by
  dsimp only [c4_0]
  positivity


theorem sign_c5_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c5_0 f x s v w := by
  dsimp only [c5_0]
  positivity


theorem sign_b6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0≤b6 f x s v w := by
  dsimp only [b6]
  positivity


theorem sign_b7 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b7 f x s v w := by
  dsimp only [b7]
  positivity


theorem sign_b8 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b8 f x s v w := by
  dsimp only [b8]
  positivity


theorem sign_b9 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b9 f x s v w := by
  dsimp only [b9]
  positivity


theorem sign_c10_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c10_0 f x s v w := by
  have h_b9 := sign_b9 f x s v w hf hx hs hv hw
  dsimp only [c10_0]
  positivity


theorem sign_c10_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c10_1 f x s v w := by
  have h_c1_0 := sign_c1_0 f x s v w hf hx hs hv hw
  dsimp only [c10_1]
  positivity


theorem sign_b11 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b11 f x s v w := by
  have h_b2 := sign_b2 f x s v w hf hx hs hv hw
  have h_b9 := sign_b9 f x s v w hf hx hs hv hw
  dsimp only [b11]
  positivity


theorem sign_b12 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b12 f x s v w := by
  have h_b3 := sign_b3 f x s v w hf hx hs hv hw
  have h_b9 := sign_b9 f x s v w hf hx hs hv hw
  dsimp only [b12]
  positivity


theorem sign_c13_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c13_0 f x s v w := by
  have h_b12 := sign_b12 f x s v w hf hx hs hv hw
  dsimp only [c13_0]
  positivity


theorem sign_c13_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c13_1 f x s v w := by
  have h_c4_0 := sign_c4_0 f x s v w hf hx hs hv hw
  dsimp only [c13_1]
  positivity


theorem sign_b14 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b14 f x s v w := by
  have h_b6 := sign_b6 f x s v w hf hx hs hv hw
  have h_b9 := sign_b9 f x s v w hf hx hs hv hw
  dsimp only [b14]
  positivity


theorem sign_b15 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b15 f x s v w := by
  have h_b8 := sign_b8 f x s v w hf hx hs hv hw
  have h_b9 := sign_b9 f x s v w hf hx hs hv hw
  dsimp only [b15]
  positivity


theorem sign_b16 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b16 f x s v w := by
  have h_b7 := sign_b7 f x s v w hf hx hs hv hw
  have h_b9 := sign_b9 f x s v w hf hx hs hv hw
  dsimp only [b16]
  positivity


theorem sign_c17_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c17_0 f x s v w := by
  have h_b2 := sign_b2 f x s v w hf hx hs hv hw
  have h_c4_0 := sign_c4_0 f x s v w hf hx hs hv hw
  dsimp only [c17_0]
  positivity


theorem sign_c18_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c18_0 f x s v w := by
  have h_b7 := sign_b7 f x s v w hf hx hs hv hw
  have h_c17_0 := sign_c17_0 f x s v w hf hx hs hv hw
  dsimp only [c18_0]
  positivity


theorem sign_c19_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0≤c19_0 f x s v w := by
  have h_b6 := sign_b6 f x s v w hf hx hs hv hw
  dsimp only [c19_0]
  positivity


theorem sign_c19_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c19_1 f x s v w := by
  have h_c0_0 := sign_c0_0 f x s v w hf hx hs hv hw
  dsimp only [c19_1]
  positivity


theorem sign_c20_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0≤c20_0 f x s v w := by
  have h_c18_0 := sign_c18_0 f x s v w hf hx hs hv hw
  have h_c19_0 := sign_c19_0 f x s v w hf hx hs hv hw
  dsimp only [c20_0]
  positivity


theorem sign_c20_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c20_1 f x s v w := by
  have h_c18_0 := sign_c18_0 f x s v w hf hx hs hv hw
  have h_c19_1 := sign_c19_1 f x s v w hf hx hs hv hw
  dsimp only [c20_1]
  positivity


theorem sign_b21 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b21 f x s v w := by
  have h_b11 := sign_b11 f x s v w hf hx hs hv hw
  have h_b8 := sign_b8 f x s v w hf hx hs hv hw
  dsimp only [b21]
  positivity


theorem sign_b22 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b22 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_b21 := sign_b21 f x s v w hf hx hs hv hw
  dsimp only [b22]
  positivity


theorem sign_c23_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c23_0 f x s v w := by
  have h_b22 := sign_b22 f x s v w hf hx hs hv hw
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  dsimp only [c23_0]
  positivity


theorem sign_c23_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c23_1 f x s v w := by
  have h_b22 := sign_b22 f x s v w hf hx hs hv hw
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  dsimp only [c23_1]
  positivity


theorem sign_c24_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c24_0 f x s v w := by
  have h_b14 := sign_b14 f x s v w hf hx hs hv hw
  have h_c23_0 := sign_c23_0 f x s v w hf hx hs hv hw
  dsimp only [c24_0]
  positivity


theorem sign_c24_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c24_1 f x s v w := by
  have h_b14 := sign_b14 f x s v w hf hx hs hv hw
  have h_c23_1 := sign_c23_1 f x s v w hf hx hs hv hw
  dsimp only [c24_1]
  positivity


theorem sign_c25_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c25_0 f x s v w := by
  have h_c24_0 := sign_c24_0 f x s v w hf hx hs hv hw
  dsimp only [c25_0]
  positivity


theorem sign_c25_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c25_1 f x s v w := by
  have h_c20_0 := sign_c20_0 f x s v w hf hx hs hv hw
  have h_c24_1 := sign_c24_1 f x s v w hf hx hs hv hw
  dsimp only [c25_1]
  positivity


theorem sign_c25_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c25_2 f x s v w := by
  have h_c20_1 := sign_c20_1 f x s v w hf hx hs hv hw
  dsimp only [c25_2]
  positivity


theorem sign_c26_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c26_0 f x s v w := by
  have h_c10_0 := sign_c10_0 f x s v w hf hx hs hv hw
  have h_c25_0 := sign_c25_0 f x s v w hf hx hs hv hw
  dsimp only [c26_0]
  positivity


theorem sign_c26_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c26_1 f x s v w := by
  have h_c10_0 := sign_c10_0 f x s v w hf hx hs hv hw
  have h_c25_1 := sign_c25_1 f x s v w hf hx hs hv hw
  dsimp only [c26_1]
  positivity


theorem sign_c26_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c26_2 f x s v w := by
  have h_c10_1 := sign_c10_1 f x s v w hf hx hs hv hw
  have h_c25_0 := sign_c25_0 f x s v w hf hx hs hv hw
  dsimp only [c26_2]
  positivity


theorem sign_c26_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c26_3 f x s v w := by
  have h_c10_1 := sign_c10_1 f x s v w hf hx hs hv hw
  have h_c25_1 := sign_c25_1 f x s v w hf hx hs hv hw
  dsimp only [c26_3]
  positivity


theorem sign_c26_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c26_4 f x s v w := by
  have h_c10_0 := sign_c10_0 f x s v w hf hx hs hv hw
  have h_c25_2 := sign_c25_2 f x s v w hf hx hs hv hw
  dsimp only [c26_4]
  positivity


theorem sign_c26_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c26_5 f x s v w := by
  have h_c10_1 := sign_c10_1 f x s v w hf hx hs hv hw
  have h_c25_2 := sign_c25_2 f x s v w hf hx hs hv hw
  dsimp only [c26_5]
  positivity


theorem sign_c27_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c27_0 f x s v w := by
  have h_c18_0 := sign_c18_0 f x s v w hf hx hs hv hw
  have h_c5_0 := sign_c5_0 f x s v w hf hx hs hv hw
  dsimp only [c27_0]
  positivity


theorem sign_c28_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c28_0 f x s v w := by
  have h_b15 := sign_b15 f x s v w hf hx hs hv hw
  have h_c27_0 := sign_c27_0 f x s v w hf hx hs hv hw
  dsimp only [c28_0]
  positivity


theorem sign_c29_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c29_0 f x s v w := by
  have h_b14 := sign_b14 f x s v w hf hx hs hv hw
  have h_c28_0 := sign_c28_0 f x s v w hf hx hs hv hw
  dsimp only [c29_0]
  positivity


theorem sign_c30_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c30_0 f x s v w := by
  have h_c26_0 := sign_c26_0 f x s v w hf hx hs hv hw
  dsimp only [c30_0]
  positivity


theorem sign_c30_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c30_1 f x s v w := by
  have h_c26_1 := sign_c26_1 f x s v w hf hx hs hv hw
  dsimp only [c30_1]
  positivity


theorem sign_c30_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c30_2 f x s v w := by
  have h_c26_2 := sign_c26_2 f x s v w hf hx hs hv hw
  dsimp only [c30_2]
  positivity


theorem sign_c30_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c30_3 f x s v w := by
  have h_c26_3 := sign_c26_3 f x s v w hf hx hs hv hw
  dsimp only [c30_3]
  positivity


theorem sign_c30_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c30_4 f x s v w := by
  have h_c29_0 := sign_c29_0 f x s v w hf hx hs hv hw
  dsimp only [c30_4]
  positivity


theorem sign_c30_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c30_5 f x s v w := by
  have h_c26_4 := sign_c26_4 f x s v w hf hx hs hv hw
  dsimp only [c30_5]
  positivity


theorem sign_c30_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c30_6 f x s v w := by
  have h_c26_5 := sign_c26_5 f x s v w hf hx hs hv hw
  dsimp only [c30_6]
  positivity


theorem sign_c31_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_0 f x s v w := by
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  have h_c30_0 := sign_c30_0 f x s v w hf hx hs hv hw
  dsimp only [c31_0]
  positivity


theorem sign_c31_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_1 f x s v w := by
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  have h_c30_0 := sign_c30_0 f x s v w hf hx hs hv hw
  have h_c30_1 := sign_c30_1 f x s v w hf hx hs hv hw
  dsimp only [c31_1]
  positivity


theorem sign_c31_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_2 f x s v w := by
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  have h_c30_1 := sign_c30_1 f x s v w hf hx hs hv hw
  dsimp only [c31_2]
  positivity


theorem sign_c31_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_3 f x s v w := by
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  have h_c30_2 := sign_c30_2 f x s v w hf hx hs hv hw
  dsimp only [c31_3]
  positivity


theorem sign_c31_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_4 f x s v w := by
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  have h_c30_2 := sign_c30_2 f x s v w hf hx hs hv hw
  have h_c30_3 := sign_c30_3 f x s v w hf hx hs hv hw
  dsimp only [c31_4]
  positivity


theorem sign_c31_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_5 f x s v w := by
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  have h_c30_3 := sign_c30_3 f x s v w hf hx hs hv hw
  dsimp only [c31_5]
  positivity


theorem sign_c31_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_6 f x s v w := by
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  have h_c30_4 := sign_c30_4 f x s v w hf hx hs hv hw
  dsimp only [c31_6]
  positivity


theorem sign_c31_7 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_7 f x s v w := by
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  have h_c30_4 := sign_c30_4 f x s v w hf hx hs hv hw
  dsimp only [c31_7]
  positivity


theorem sign_c31_8 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_8 f x s v w := by
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  have h_c30_5 := sign_c30_5 f x s v w hf hx hs hv hw
  dsimp only [c31_8]
  positivity


theorem sign_c31_9 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_9 f x s v w := by
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  have h_c30_5 := sign_c30_5 f x s v w hf hx hs hv hw
  dsimp only [c31_9]
  positivity


theorem sign_c31_10 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_10 f x s v w := by
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  have h_c30_6 := sign_c30_6 f x s v w hf hx hs hv hw
  dsimp only [c31_10]
  positivity


theorem sign_c31_11 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c31_11 f x s v w := by
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  have h_c30_6 := sign_c30_6 f x s v w hf hx hs hv hw
  dsimp only [c31_11]
  positivity


theorem sign_c35_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c35_0 f x s v w := by
  have h_c31_0 := sign_c31_0 f x s v w hf hx hs hv hw
  dsimp only [c35_0]
  positivity


theorem sign_c35_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c35_2 f x s v w := by
  have h_c31_2 := sign_c31_2 f x s v w hf hx hs hv hw
  dsimp only [c35_2]
  positivity


theorem sign_c35_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c35_3 f x s v w := by
  have h_c31_3 := sign_c31_3 f x s v w hf hx hs hv hw
  dsimp only [c35_3]
  positivity


theorem sign_c35_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c35_4 f x s v w := by
  have h_c31_4 := sign_c31_4 f x s v w hf hx hs hv hw
  dsimp only [c35_4]
  positivity


theorem sign_c35_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c35_5 f x s v w := by
  have h_c31_5 := sign_c31_5 f x s v w hf hx hs hv hw
  dsimp only [c35_5]
  positivity


theorem sign_c35_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c35_6 f x s v w := by
  have h_c31_6 := sign_c31_6 f x s v w hf hx hs hv hw
  dsimp only [c35_6]
  positivity


theorem sign_c35_7 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c35_7 f x s v w := by
  have h_c31_7 := sign_c31_7 f x s v w hf hx hs hv hw
  dsimp only [c35_7]
  positivity


theorem sign_c35_8 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c35_8 f x s v w := by
  have h_c31_8 := sign_c31_8 f x s v w hf hx hs hv hw
  dsimp only [c35_8]
  positivity


theorem sign_c35_9 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c35_9 f x s v w := by
  have h_c31_9 := sign_c31_9 f x s v w hf hx hs hv hw
  dsimp only [c35_9]
  positivity


theorem sign_c35_10 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c35_10 f x s v w := by
  have h_c31_10 := sign_c31_10 f x s v w hf hx hs hv hw
  dsimp only [c35_10]
  positivity


theorem sign_c35_11 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c35_11 f x s v w := by
  have h_c31_11 := sign_c31_11 f x s v w hf hx hs hv hw
  dsimp only [c35_11]
  positivity


theorem sign_c36_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c36_0 f x s v w := by
  have h_b12 := sign_b12 f x s v w hf hx hs hv hw
  have h_c10_0 := sign_c10_0 f x s v w hf hx hs hv hw
  dsimp only [c36_0]
  positivity


theorem sign_c36_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c36_1 f x s v w := by
  have h_b12 := sign_b12 f x s v w hf hx hs hv hw
  have h_c10_1 := sign_c10_1 f x s v w hf hx hs hv hw
  dsimp only [c36_1]
  positivity


theorem sign_c37_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c37_0 f x s v w := by
  have h_c25_0 := sign_c25_0 f x s v w hf hx hs hv hw
  have h_c36_0 := sign_c36_0 f x s v w hf hx hs hv hw
  dsimp only [c37_0]
  positivity


theorem sign_c37_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c37_1 f x s v w := by
  have h_c25_1 := sign_c25_1 f x s v w hf hx hs hv hw
  have h_c36_0 := sign_c36_0 f x s v w hf hx hs hv hw
  dsimp only [c37_1]
  positivity


theorem sign_c37_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c37_2 f x s v w := by
  have h_c25_0 := sign_c25_0 f x s v w hf hx hs hv hw
  have h_c36_1 := sign_c36_1 f x s v w hf hx hs hv hw
  dsimp only [c37_2]
  positivity


theorem sign_c37_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c37_3 f x s v w := by
  have h_c25_1 := sign_c25_1 f x s v w hf hx hs hv hw
  have h_c36_1 := sign_c36_1 f x s v w hf hx hs hv hw
  dsimp only [c37_3]
  positivity


theorem sign_c37_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c37_4 f x s v w := by
  have h_c25_2 := sign_c25_2 f x s v w hf hx hs hv hw
  have h_c36_0 := sign_c36_0 f x s v w hf hx hs hv hw
  dsimp only [c37_4]
  positivity


theorem sign_c37_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c37_5 f x s v w := by
  have h_c25_2 := sign_c25_2 f x s v w hf hx hs hv hw
  have h_c36_1 := sign_c36_1 f x s v w hf hx hs hv hw
  dsimp only [c37_5]
  positivity


theorem sign_c38_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c38_0 f x s v w := by
  have h_b3 := sign_b3 f x s v w hf hx hs hv hw
  have h_c5_0 := sign_c5_0 f x s v w hf hx hs hv hw
  dsimp only [c38_0]
  positivity


theorem sign_c39_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c39_0 f x s v w := by
  have h_c18_0 := sign_c18_0 f x s v w hf hx hs hv hw
  have h_c38_0 := sign_c38_0 f x s v w hf hx hs hv hw
  dsimp only [c39_0]
  positivity


theorem sign_c40_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c40_0 f x s v w := by
  have h_b15 := sign_b15 f x s v w hf hx hs hv hw
  have h_c39_0 := sign_c39_0 f x s v w hf hx hs hv hw
  dsimp only [c40_0]
  positivity


theorem sign_c41_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c41_0 f x s v w := by
  have h_b14 := sign_b14 f x s v w hf hx hs hv hw
  have h_c40_0 := sign_c40_0 f x s v w hf hx hs hv hw
  dsimp only [c41_0]
  positivity


theorem sign_c42_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c42_0 f x s v w := by
  have h_c37_0 := sign_c37_0 f x s v w hf hx hs hv hw
  dsimp only [c42_0]
  positivity


theorem sign_c42_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c42_1 f x s v w := by
  have h_c37_1 := sign_c37_1 f x s v w hf hx hs hv hw
  dsimp only [c42_1]
  positivity


theorem sign_c42_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c42_2 f x s v w := by
  have h_c37_2 := sign_c37_2 f x s v w hf hx hs hv hw
  dsimp only [c42_2]
  positivity


theorem sign_c42_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c42_3 f x s v w := by
  have h_c37_3 := sign_c37_3 f x s v w hf hx hs hv hw
  dsimp only [c42_3]
  positivity


theorem sign_c42_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c42_4 f x s v w := by
  have h_c41_0 := sign_c41_0 f x s v w hf hx hs hv hw
  dsimp only [c42_4]
  positivity


theorem sign_c42_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c42_5 f x s v w := by
  have h_c37_4 := sign_c37_4 f x s v w hf hx hs hv hw
  dsimp only [c42_5]
  positivity


theorem sign_c42_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c42_6 f x s v w := by
  have h_c37_5 := sign_c37_5 f x s v w hf hx hs hv hw
  dsimp only [c42_6]
  positivity


theorem sign_c43_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c43_0 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  dsimp only [c43_0]
  positivity


theorem sign_c43_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c43_1 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  dsimp only [c43_1]
  positivity


theorem sign_c44_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c44_0 f x s v w := by
  have h_b2 := sign_b2 f x s v w hf hx hs hv hw
  have h_c42_0 := sign_c42_0 f x s v w hf hx hs hv hw
  dsimp only [c44_0]
  positivity


theorem sign_c44_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c44_1 f x s v w := by
  have h_b2 := sign_b2 f x s v w hf hx hs hv hw
  have h_c42_1 := sign_c42_1 f x s v w hf hx hs hv hw
  dsimp only [c44_1]
  positivity


theorem sign_c44_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c44_2 f x s v w := by
  have h_b2 := sign_b2 f x s v w hf hx hs hv hw
  have h_c42_2 := sign_c42_2 f x s v w hf hx hs hv hw
  dsimp only [c44_2]
  positivity


theorem sign_c44_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c44_3 f x s v w := by
  have h_b2 := sign_b2 f x s v w hf hx hs hv hw
  have h_c42_3 := sign_c42_3 f x s v w hf hx hs hv hw
  dsimp only [c44_3]
  positivity


theorem sign_c44_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c44_4 f x s v w := by
  have h_b2 := sign_b2 f x s v w hf hx hs hv hw
  have h_c42_4 := sign_c42_4 f x s v w hf hx hs hv hw
  dsimp only [c44_4]
  positivity


theorem sign_c44_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c44_5 f x s v w := by
  have h_b2 := sign_b2 f x s v w hf hx hs hv hw
  have h_c42_5 := sign_c42_5 f x s v w hf hx hs hv hw
  dsimp only [c44_5]
  positivity


theorem sign_c44_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c44_6 f x s v w := by
  have h_b2 := sign_b2 f x s v w hf hx hs hv hw
  have h_c42_6 := sign_c42_6 f x s v w hf hx hs hv hw
  dsimp only [c44_6]
  positivity


theorem sign_c45_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_0 f x s v w := by
  have h_c31_0 := sign_c31_0 f x s v w hf hx hs hv hw
  have h_c44_0 := sign_c44_0 f x s v w hf hx hs hv hw
  dsimp only [c45_0]
  positivity


theorem sign_c45_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_1 f x s v w := by
  have h_c31_1 := sign_c31_1 f x s v w hf hx hs hv hw
  have h_c44_1 := sign_c44_1 f x s v w hf hx hs hv hw
  dsimp only [c45_1]
  positivity


theorem sign_c45_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_2 f x s v w := by
  have h_c31_2 := sign_c31_2 f x s v w hf hx hs hv hw
  dsimp only [c45_2]
  positivity


theorem sign_c45_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_3 f x s v w := by
  have h_c31_3 := sign_c31_3 f x s v w hf hx hs hv hw
  have h_c44_2 := sign_c44_2 f x s v w hf hx hs hv hw
  dsimp only [c45_3]
  positivity


theorem sign_c45_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_4 f x s v w := by
  have h_c31_4 := sign_c31_4 f x s v w hf hx hs hv hw
  have h_c44_3 := sign_c44_3 f x s v w hf hx hs hv hw
  dsimp only [c45_4]
  positivity


theorem sign_c45_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_5 f x s v w := by
  have h_c31_5 := sign_c31_5 f x s v w hf hx hs hv hw
  dsimp only [c45_5]
  positivity


theorem sign_c45_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_6 f x s v w := by
  have h_c31_6 := sign_c31_6 f x s v w hf hx hs hv hw
  have h_c44_4 := sign_c44_4 f x s v w hf hx hs hv hw
  dsimp only [c45_6]
  positivity


theorem sign_c45_7 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_7 f x s v w := by
  have h_c31_7 := sign_c31_7 f x s v w hf hx hs hv hw
  dsimp only [c45_7]
  positivity


theorem sign_c45_8 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_8 f x s v w := by
  have h_c31_8 := sign_c31_8 f x s v w hf hx hs hv hw
  have h_c44_5 := sign_c44_5 f x s v w hf hx hs hv hw
  dsimp only [c45_8]
  positivity


theorem sign_c45_9 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_9 f x s v w := by
  have h_c31_9 := sign_c31_9 f x s v w hf hx hs hv hw
  dsimp only [c45_9]
  positivity


theorem sign_c45_10 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_10 f x s v w := by
  have h_c31_10 := sign_c31_10 f x s v w hf hx hs hv hw
  have h_c44_6 := sign_c44_6 f x s v w hf hx hs hv hw
  dsimp only [c45_10]
  positivity


theorem sign_c45_11 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c45_11 f x s v w := by
  have h_c31_11 := sign_c31_11 f x s v w hf hx hs hv hw
  dsimp only [c45_11]
  positivity


theorem sign_c46_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_0 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c45_0 := sign_c45_0 f x s v w hf hx hs hv hw
  dsimp only [c46_0]
  positivity


theorem sign_c46_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_1 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_0 := sign_c45_0 f x s v w hf hx hs hv hw
  have h_c45_1 := sign_c45_1 f x s v w hf hx hs hv hw
  dsimp only [c46_1]
  positivity


theorem sign_c46_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_2 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_1 := sign_c45_1 f x s v w hf hx hs hv hw
  have h_c45_2 := sign_c45_2 f x s v w hf hx hs hv hw
  dsimp only [c46_2]
  positivity


theorem sign_c46_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_3 f x s v w := by
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_2 := sign_c45_2 f x s v w hf hx hs hv hw
  dsimp only [c46_3]
  positivity


theorem sign_c46_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_4 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c45_3 := sign_c45_3 f x s v w hf hx hs hv hw
  dsimp only [c46_4]
  positivity


theorem sign_c46_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_5 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_3 := sign_c45_3 f x s v w hf hx hs hv hw
  have h_c45_4 := sign_c45_4 f x s v w hf hx hs hv hw
  dsimp only [c46_5]
  positivity


theorem sign_c46_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_6 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_4 := sign_c45_4 f x s v w hf hx hs hv hw
  have h_c45_5 := sign_c45_5 f x s v w hf hx hs hv hw
  dsimp only [c46_6]
  positivity


theorem sign_c46_7 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_7 f x s v w := by
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_5 := sign_c45_5 f x s v w hf hx hs hv hw
  dsimp only [c46_7]
  positivity


theorem sign_c46_8 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_8 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c45_6 := sign_c45_6 f x s v w hf hx hs hv hw
  dsimp only [c46_8]
  positivity


theorem sign_c46_9 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_9 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_6 := sign_c45_6 f x s v w hf hx hs hv hw
  have h_c45_7 := sign_c45_7 f x s v w hf hx hs hv hw
  dsimp only [c46_9]
  positivity


theorem sign_c46_10 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_10 f x s v w := by
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_7 := sign_c45_7 f x s v w hf hx hs hv hw
  dsimp only [c46_10]
  positivity


theorem sign_c46_11 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_11 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c45_8 := sign_c45_8 f x s v w hf hx hs hv hw
  dsimp only [c46_11]
  positivity


theorem sign_c46_12 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_12 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_8 := sign_c45_8 f x s v w hf hx hs hv hw
  have h_c45_9 := sign_c45_9 f x s v w hf hx hs hv hw
  dsimp only [c46_12]
  positivity


theorem sign_c46_13 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_13 f x s v w := by
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_9 := sign_c45_9 f x s v w hf hx hs hv hw
  dsimp only [c46_13]
  positivity


theorem sign_c46_14 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_14 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c45_10 := sign_c45_10 f x s v w hf hx hs hv hw
  dsimp only [c46_14]
  positivity


theorem sign_c46_15 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_15 f x s v w := by
  have h_c43_0 := sign_c43_0 f x s v w hf hx hs hv hw
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_10 := sign_c45_10 f x s v w hf hx hs hv hw
  have h_c45_11 := sign_c45_11 f x s v w hf hx hs hv hw
  dsimp only [c46_15]
  positivity


theorem sign_c46_16 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c46_16 f x s v w := by
  have h_c43_1 := sign_c43_1 f x s v w hf hx hs hv hw
  have h_c45_11 := sign_c45_11 f x s v w hf hx hs hv hw
  dsimp only [c46_16]
  positivity


theorem sign_c47_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c47_0 f x s v w := by
  have h_c17_0 := sign_c17_0 f x s v w hf hx hs hv hw
  have h_c25_0 := sign_c25_0 f x s v w hf hx hs hv hw
  dsimp only [c47_0]
  positivity


theorem sign_c47_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c47_1 f x s v w := by
  have h_c17_0 := sign_c17_0 f x s v w hf hx hs hv hw
  have h_c25_1 := sign_c25_1 f x s v w hf hx hs hv hw
  dsimp only [c47_1]
  positivity


theorem sign_c47_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c47_2 f x s v w := by
  have h_c17_0 := sign_c17_0 f x s v w hf hx hs hv hw
  have h_c25_2 := sign_c25_2 f x s v w hf hx hs hv hw
  dsimp only [c47_2]
  positivity


theorem sign_c48_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_0 f x s v w := by
  have h_c46_0 := sign_c46_0 f x s v w hf hx hs hv hw
  dsimp only [c48_0]
  positivity


theorem sign_c48_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_1 f x s v w := by
  have h_c46_1 := sign_c46_1 f x s v w hf hx hs hv hw
  have h_c47_0 := sign_c47_0 f x s v w hf hx hs hv hw
  dsimp only [c48_1]
  positivity


theorem sign_c48_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_2 f x s v w := by
  have h_c46_2 := sign_c46_2 f x s v w hf hx hs hv hw
  have h_c47_1 := sign_c47_1 f x s v w hf hx hs hv hw
  dsimp only [c48_2]
  positivity


theorem sign_c48_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_3 f x s v w := by
  have h_c46_3 := sign_c46_3 f x s v w hf hx hs hv hw
  dsimp only [c48_3]
  positivity


theorem sign_c48_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_4 f x s v w := by
  have h_c46_4 := sign_c46_4 f x s v w hf hx hs hv hw
  dsimp only [c48_4]
  positivity


theorem sign_c48_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_5 f x s v w := by
  have h_c46_5 := sign_c46_5 f x s v w hf hx hs hv hw
  dsimp only [c48_5]
  positivity


theorem sign_c48_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_6 f x s v w := by
  have h_c46_6 := sign_c46_6 f x s v w hf hx hs hv hw
  dsimp only [c48_6]
  positivity


theorem sign_c48_7 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_7 f x s v w := by
  have h_c46_7 := sign_c46_7 f x s v w hf hx hs hv hw
  dsimp only [c48_7]
  positivity


theorem sign_c48_8 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_8 f x s v w := by
  have h_c46_8 := sign_c46_8 f x s v w hf hx hs hv hw
  dsimp only [c48_8]
  positivity


theorem sign_c48_9 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_9 f x s v w := by
  have h_c46_9 := sign_c46_9 f x s v w hf hx hs hv hw
  dsimp only [c48_9]
  positivity


theorem sign_c48_10 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_10 f x s v w := by
  have h_c46_10 := sign_c46_10 f x s v w hf hx hs hv hw
  dsimp only [c48_10]
  positivity


theorem sign_c48_11 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_11 f x s v w := by
  have h_c46_11 := sign_c46_11 f x s v w hf hx hs hv hw
  dsimp only [c48_11]
  positivity


theorem sign_c48_12 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_12 f x s v w := by
  have h_c46_12 := sign_c46_12 f x s v w hf hx hs hv hw
  have h_c47_2 := sign_c47_2 f x s v w hf hx hs hv hw
  dsimp only [c48_12]
  positivity


theorem sign_c48_13 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_13 f x s v w := by
  have h_c46_13 := sign_c46_13 f x s v w hf hx hs hv hw
  dsimp only [c48_13]
  positivity


theorem sign_c48_14 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_14 f x s v w := by
  have h_c46_14 := sign_c46_14 f x s v w hf hx hs hv hw
  dsimp only [c48_14]
  positivity


theorem sign_c48_15 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_15 f x s v w := by
  have h_c46_15 := sign_c46_15 f x s v w hf hx hs hv hw
  dsimp only [c48_15]
  positivity


theorem sign_c48_16 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c48_16 f x s v w := by
  have h_c46_16 := sign_c46_16 f x s v w hf hx hs hv hw
  dsimp only [c48_16]
  positivity


theorem sign_c49_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c49_0 f x s v w := by
  have h_b7 := sign_b7 f x s v w hf hx hs hv hw
  have h_c4_0 := sign_c4_0 f x s v w hf hx hs hv hw
  dsimp only [c49_0]
  positivity


theorem sign_c50_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c50_0 f x s v w := by
  have h_b15 := sign_b15 f x s v w hf hx hs hv hw
  have h_c49_0 := sign_c49_0 f x s v w hf hx hs hv hw
  dsimp only [c50_0]
  positivity


theorem sign_c51_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c51_0 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c10_0 := sign_c10_0 f x s v w hf hx hs hv hw
  dsimp only [c51_0]
  positivity


theorem sign_c51_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c51_1 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c10_1 := sign_c10_1 f x s v w hf hx hs hv hw
  dsimp only [c51_1]
  positivity


theorem sign_c52_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c52_0 f x s v w := by
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  have h_c51_0 := sign_c51_0 f x s v w hf hx hs hv hw
  dsimp only [c52_0]
  positivity


theorem sign_c52_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c52_1 f x s v w := by
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  have h_c51_0 := sign_c51_0 f x s v w hf hx hs hv hw
  dsimp only [c52_1]
  positivity


theorem sign_c52_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c52_2 f x s v w := by
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  have h_c51_1 := sign_c51_1 f x s v w hf hx hs hv hw
  dsimp only [c52_2]
  positivity


theorem sign_c52_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c52_3 f x s v w := by
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  have h_c51_1 := sign_c51_1 f x s v w hf hx hs hv hw
  dsimp only [c52_3]
  positivity


theorem sign_c53_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c53_0 f x s v w := by
  have h_c52_0 := sign_c52_0 f x s v w hf hx hs hv hw
  dsimp only [c53_0]
  positivity


theorem sign_c53_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c53_1 f x s v w := by
  have h_c4_0 := sign_c4_0 f x s v w hf hx hs hv hw
  have h_c52_1 := sign_c52_1 f x s v w hf hx hs hv hw
  dsimp only [c53_1]
  positivity


theorem sign_c53_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c53_2 f x s v w := by
  have h_c52_2 := sign_c52_2 f x s v w hf hx hs hv hw
  dsimp only [c53_2]
  positivity


theorem sign_c53_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c53_3 f x s v w := by
  have h_c52_3 := sign_c52_3 f x s v w hf hx hs hv hw
  dsimp only [c53_3]
  positivity


theorem sign_c54_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c54_0 f x s v w := by
  have h_b21 := sign_b21 f x s v w hf hx hs hv hw
  have h_c53_0 := sign_c53_0 f x s v w hf hx hs hv hw
  dsimp only [c54_0]
  positivity


theorem sign_c54_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c54_1 f x s v w := by
  have h_b21 := sign_b21 f x s v w hf hx hs hv hw
  have h_c53_1 := sign_c53_1 f x s v w hf hx hs hv hw
  dsimp only [c54_1]
  positivity


theorem sign_c54_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c54_2 f x s v w := by
  have h_b21 := sign_b21 f x s v w hf hx hs hv hw
  have h_c53_2 := sign_c53_2 f x s v w hf hx hs hv hw
  dsimp only [c54_2]
  positivity


theorem sign_c54_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c54_3 f x s v w := by
  have h_b21 := sign_b21 f x s v w hf hx hs hv hw
  have h_c53_3 := sign_c53_3 f x s v w hf hx hs hv hw
  dsimp only [c54_3]
  positivity


theorem sign_c55_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c55_0 f x s v w := by
  have h_c54_0 := sign_c54_0 f x s v w hf hx hs hv hw
  dsimp only [c55_0]
  positivity


theorem sign_c55_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c55_1 f x s v w := by
  have h_c50_0 := sign_c50_0 f x s v w hf hx hs hv hw
  have h_c54_1 := sign_c54_1 f x s v w hf hx hs hv hw
  dsimp only [c55_1]
  positivity


theorem sign_c55_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c55_2 f x s v w := by
  have h_c54_2 := sign_c54_2 f x s v w hf hx hs hv hw
  dsimp only [c55_2]
  positivity


theorem sign_c55_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c55_3 f x s v w := by
  have h_c54_3 := sign_c54_3 f x s v w hf hx hs hv hw
  dsimp only [c55_3]
  positivity


theorem sign_b69 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b69 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_b3 := sign_b3 f x s v w hf hx hs hv hw
  dsimp only [b69]
  positivity


theorem sign_b70 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b70 f x s v w := by
  have h_b11 := sign_b11 f x s v w hf hx hs hv hw
  have h_b69 := sign_b69 f x s v w hf hx hs hv hw
  dsimp only [b70]
  positivity


theorem sign_b71 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b71 f x s v w := by
  have h_b15 := sign_b15 f x s v w hf hx hs hv hw
  have h_b7 := sign_b7 f x s v w hf hx hs hv hw
  dsimp only [b71]
  positivity


theorem sign_b72 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b72 f x s v w := by
  have h_b71 := sign_b71 f x s v w hf hx hs hv hw
  have h_b8 := sign_b8 f x s v w hf hx hs hv hw
  dsimp only [b72]
  positivity


theorem sign_b73 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<b73 f x s v w := by
  have h_b70 := sign_b70 f x s v w hf hx hs hv hw
  have h_b72 := sign_b72 f x s v w hf hx hs hv hw
  dsimp only [b73]
  positivity


theorem sign_c74_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c74_0 f x s v w := by
  have h_c10_0 := sign_c10_0 f x s v w hf hx hs hv hw
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  dsimp only [c74_0]
  positivity


theorem sign_c74_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c74_1 f x s v w := by
  have h_c10_0 := sign_c10_0 f x s v w hf hx hs hv hw
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  dsimp only [c74_1]
  positivity


theorem sign_c74_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c74_2 f x s v w := by
  have h_c10_1 := sign_c10_1 f x s v w hf hx hs hv hw
  have h_c13_0 := sign_c13_0 f x s v w hf hx hs hv hw
  dsimp only [c74_2]
  positivity


theorem sign_c74_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c74_3 f x s v w := by
  have h_c10_1 := sign_c10_1 f x s v w hf hx hs hv hw
  have h_c13_1 := sign_c13_1 f x s v w hf hx hs hv hw
  dsimp only [c74_3]
  positivity


theorem sign_c75_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c75_0 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c74_0 := sign_c74_0 f x s v w hf hx hs hv hw
  dsimp only [c75_0]
  positivity


theorem sign_c75_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c75_1 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c74_1 := sign_c74_1 f x s v w hf hx hs hv hw
  dsimp only [c75_1]
  positivity


theorem sign_c75_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c75_2 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c74_2 := sign_c74_2 f x s v w hf hx hs hv hw
  dsimp only [c75_2]
  positivity


theorem sign_c75_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c75_3 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c74_3 := sign_c74_3 f x s v w hf hx hs hv hw
  dsimp only [c75_3]
  positivity


theorem sign_c76_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c76_0 f x s v w := by
  have h_b7 := sign_b7 f x s v w hf hx hs hv hw
  have h_c75_0 := sign_c75_0 f x s v w hf hx hs hv hw
  dsimp only [c76_0]
  positivity


theorem sign_c76_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c76_1 f x s v w := by
  have h_b7 := sign_b7 f x s v w hf hx hs hv hw
  have h_c75_1 := sign_c75_1 f x s v w hf hx hs hv hw
  dsimp only [c76_1]
  positivity


theorem sign_c76_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c76_2 f x s v w := by
  have h_b7 := sign_b7 f x s v w hf hx hs hv hw
  have h_c75_2 := sign_c75_2 f x s v w hf hx hs hv hw
  dsimp only [c76_2]
  positivity


theorem sign_c76_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c76_3 f x s v w := by
  have h_b7 := sign_b7 f x s v w hf hx hs hv hw
  have h_c75_3 := sign_c75_3 f x s v w hf hx hs hv hw
  dsimp only [c76_3]
  positivity


theorem sign_c77_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c77_0 f x s v w := by
  have h_b11 := sign_b11 f x s v w hf hx hs hv hw
  have h_c76_0 := sign_c76_0 f x s v w hf hx hs hv hw
  dsimp only [c77_0]
  positivity


theorem sign_c77_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c77_1 f x s v w := by
  have h_b11 := sign_b11 f x s v w hf hx hs hv hw
  have h_c76_1 := sign_c76_1 f x s v w hf hx hs hv hw
  dsimp only [c77_1]
  positivity


theorem sign_c77_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c77_2 f x s v w := by
  have h_b11 := sign_b11 f x s v w hf hx hs hv hw
  have h_c76_2 := sign_c76_2 f x s v w hf hx hs hv hw
  dsimp only [c77_2]
  positivity


theorem sign_c77_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c77_3 f x s v w := by
  have h_b11 := sign_b11 f x s v w hf hx hs hv hw
  have h_c76_3 := sign_c76_3 f x s v w hf hx hs hv hw
  dsimp only [c77_3]
  positivity


theorem sign_c78_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c78_0 f x s v w := by
  have h_b73 := sign_b73 f x s v w hf hx hs hv hw
  have h_c77_0 := sign_c77_0 f x s v w hf hx hs hv hw
  dsimp only [c78_0]
  positivity


theorem sign_c78_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c78_1 f x s v w := by
  have h_c77_1 := sign_c77_1 f x s v w hf hx hs hv hw
  dsimp only [c78_1]
  positivity


theorem sign_c78_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c78_2 f x s v w := by
  have h_c77_2 := sign_c77_2 f x s v w hf hx hs hv hw
  dsimp only [c78_2]
  positivity


theorem sign_c78_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c78_3 f x s v w := by
  have h_c77_3 := sign_c77_3 f x s v w hf hx hs hv hw
  dsimp only [c78_3]
  positivity


theorem sign_c79_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c79_0 f x s v w := by
  have h_c78_0 := sign_c78_0 f x s v w hf hx hs hv hw
  dsimp only [c79_0]
  positivity


theorem sign_c79_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c79_1 f x s v w := by
  have h_c18_0 := sign_c18_0 f x s v w hf hx hs hv hw
  have h_c78_1 := sign_c78_1 f x s v w hf hx hs hv hw
  dsimp only [c79_1]
  positivity


theorem sign_c79_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c79_2 f x s v w := by
  have h_c78_2 := sign_c78_2 f x s v w hf hx hs hv hw
  dsimp only [c79_2]
  positivity


theorem sign_c79_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c79_3 f x s v w := by
  have h_c78_3 := sign_c78_3 f x s v w hf hx hs hv hw
  dsimp only [c79_3]
  positivity


theorem sign_c80_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c80_0 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c55_0 := sign_c55_0 f x s v w hf hx hs hv hw
  dsimp only [c80_0]
  positivity


theorem sign_c80_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c80_1 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c55_1 := sign_c55_1 f x s v w hf hx hs hv hw
  dsimp only [c80_1]
  positivity


theorem sign_c80_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c80_2 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c55_2 := sign_c55_2 f x s v w hf hx hs hv hw
  dsimp only [c80_2]
  positivity


theorem sign_c80_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c80_3 f x s v w := by
  have h_b16 := sign_b16 f x s v w hf hx hs hv hw
  have h_c55_3 := sign_c55_3 f x s v w hf hx hs hv hw
  dsimp only [c80_3]
  positivity


theorem sign_c81_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c81_0 f x s v w := by
  have h_c79_0 := sign_c79_0 f x s v w hf hx hs hv hw
  have h_c80_0 := sign_c80_0 f x s v w hf hx hs hv hw
  dsimp only [c81_0]
  positivity


theorem sign_c81_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c81_1 f x s v w := by
  have h_c79_1 := sign_c79_1 f x s v w hf hx hs hv hw
  have h_c80_1 := sign_c80_1 f x s v w hf hx hs hv hw
  dsimp only [c81_1]
  positivity


theorem sign_c81_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c81_2 f x s v w := by
  have h_c79_2 := sign_c79_2 f x s v w hf hx hs hv hw
  have h_c80_2 := sign_c80_2 f x s v w hf hx hs hv hw
  dsimp only [c81_2]
  positivity


theorem sign_c81_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c81_3 f x s v w := by
  have h_c79_3 := sign_c79_3 f x s v w hf hx hs hv hw
  have h_c80_3 := sign_c80_3 f x s v w hf hx hs hv hw
  dsimp only [c81_3]
  positivity


theorem sign_c82_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c82_1 f x s v w := by
  have h_c10_1 := sign_c10_1 f x s v w hf hx hs hv hw
  have h_c18_0 := sign_c18_0 f x s v w hf hx hs hv hw
  dsimp only [c82_1]
  positivity


theorem sign_c83_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_0 f x s v w := by
  have h_c35_0 := sign_c35_0 f x s v w hf hx hs hv hw
  dsimp only [c83_0]
  positivity


theorem sign_c83_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_2 f x s v w := by
  have h_c35_2 := sign_c35_2 f x s v w hf hx hs hv hw
  dsimp only [c83_2]
  positivity


theorem sign_c83_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_3 f x s v w := by
  have h_c35_3 := sign_c35_3 f x s v w hf hx hs hv hw
  dsimp only [c83_3]
  positivity


theorem sign_c83_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_4 f x s v w := by
  have h_c35_4 := sign_c35_4 f x s v w hf hx hs hv hw
  have h_c82_1 := sign_c82_1 f x s v w hf hx hs hv hw
  dsimp only [c83_4]
  positivity


theorem sign_c83_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_5 f x s v w := by
  have h_c35_5 := sign_c35_5 f x s v w hf hx hs hv hw
  dsimp only [c83_5]
  positivity


theorem sign_c83_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_6 f x s v w := by
  have h_c35_6 := sign_c35_6 f x s v w hf hx hs hv hw
  dsimp only [c83_6]
  positivity


theorem sign_c83_7 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_7 f x s v w := by
  have h_c35_7 := sign_c35_7 f x s v w hf hx hs hv hw
  dsimp only [c83_7]
  positivity


theorem sign_c83_8 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_8 f x s v w := by
  have h_c35_8 := sign_c35_8 f x s v w hf hx hs hv hw
  dsimp only [c83_8]
  positivity


theorem sign_c83_9 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_9 f x s v w := by
  have h_c35_9 := sign_c35_9 f x s v w hf hx hs hv hw
  dsimp only [c83_9]
  positivity


theorem sign_c83_10 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_10 f x s v w := by
  have h_c35_10 := sign_c35_10 f x s v w hf hx hs hv hw
  dsimp only [c83_10]
  positivity


theorem sign_c83_11 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_11 f x s v w := by
  have h_c35_11 := sign_c35_11 f x s v w hf hx hs hv hw
  dsimp only [c83_11]
  positivity


theorem sign_c84_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_0 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  dsimp only [c84_0]
  positivity


theorem sign_c84_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_1 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  dsimp only [c84_1]
  positivity


theorem sign_c84_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_2 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  dsimp only [c84_2]
  positivity


theorem sign_c84_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_3 f x s v w := by
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  dsimp only [c84_3]
  positivity


theorem sign_c84_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_4 f x s v w := by
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  dsimp only [c84_4]
  positivity


theorem sign_c84_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_5 f x s v w := by
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  dsimp only [c84_5]
  positivity


theorem sign_c84_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_6 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c48_4 := sign_c48_4 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  dsimp only [c84_6]
  positivity


theorem sign_c84_7 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_7 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c48_4 := sign_c48_4 f x s v w hf hx hs hv hw
  have h_c48_5 := sign_c48_5 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  dsimp only [c84_7]
  positivity


theorem sign_c84_8 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_8 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c48_4 := sign_c48_4 f x s v w hf hx hs hv hw
  have h_c48_5 := sign_c48_5 f x s v w hf hx hs hv hw
  have h_c48_6 := sign_c48_6 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  dsimp only [c84_8]
  positivity


theorem sign_c84_9 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_9 f x s v w := by
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c48_5 := sign_c48_5 f x s v w hf hx hs hv hw
  have h_c48_6 := sign_c48_6 f x s v w hf hx hs hv hw
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  dsimp only [c84_9]
  positivity


theorem sign_c84_10 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_10 f x s v w := by
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c48_6 := sign_c48_6 f x s v w hf hx hs hv hw
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  dsimp only [c84_10]
  positivity


theorem sign_c84_11 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_11 f x s v w := by
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  dsimp only [c84_11]
  positivity


theorem sign_c84_12 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_12 f x s v w := by
  have h_c48_4 := sign_c48_4 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  dsimp only [c84_12]
  positivity


theorem sign_c84_13 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_13 f x s v w := by
  have h_c48_4 := sign_c48_4 f x s v w hf hx hs hv hw
  have h_c48_5 := sign_c48_5 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  dsimp only [c84_13]
  positivity


theorem sign_c84_14 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_14 f x s v w := by
  have h_c48_4 := sign_c48_4 f x s v w hf hx hs hv hw
  have h_c48_5 := sign_c48_5 f x s v w hf hx hs hv hw
  have h_c48_6 := sign_c48_6 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  dsimp only [c84_14]
  positivity


theorem sign_c84_15 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_15 f x s v w := by
  have h_c48_5 := sign_c48_5 f x s v w hf hx hs hv hw
  have h_c48_6 := sign_c48_6 f x s v w hf hx hs hv hw
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  dsimp only [c84_15]
  positivity


theorem sign_c84_16 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_16 f x s v w := by
  have h_c48_6 := sign_c48_6 f x s v w hf hx hs hv hw
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  dsimp only [c84_16]
  positivity


theorem sign_c84_17 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_17 f x s v w := by
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  dsimp only [c84_17]
  positivity


theorem sign_c84_18 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_18 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c48_8 := sign_c48_8 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  dsimp only [c84_18]
  positivity


theorem sign_c84_19 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_19 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c48_8 := sign_c48_8 f x s v w hf hx hs hv hw
  have h_c48_9 := sign_c48_9 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  dsimp only [c84_19]
  positivity


theorem sign_c84_20 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_20 f x s v w := by
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c48_10 := sign_c48_10 f x s v w hf hx hs hv hw
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c48_8 := sign_c48_8 f x s v w hf hx hs hv hw
  have h_c48_9 := sign_c48_9 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  dsimp only [c84_20]
  positivity


theorem sign_c84_21 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_21 f x s v w := by
  have h_c48_10 := sign_c48_10 f x s v w hf hx hs hv hw
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c48_9 := sign_c48_9 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  dsimp only [c84_21]
  positivity


theorem sign_c84_22 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_22 f x s v w := by
  have h_c48_10 := sign_c48_10 f x s v w hf hx hs hv hw
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  dsimp only [c84_22]
  positivity


theorem sign_c84_26 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_26 f x s v w := by
  have h_c48_10 := sign_c48_10 f x s v w hf hx hs hv hw
  have h_c48_6 := sign_c48_6 f x s v w hf hx hs hv hw
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c48_9 := sign_c48_9 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  dsimp only [c84_26]
  positivity


theorem sign_c84_27 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_27 f x s v w := by
  have h_c48_10 := sign_c48_10 f x s v w hf hx hs hv hw
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  dsimp only [c84_27]
  positivity


theorem sign_c84_28 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_28 f x s v w := by
  have h_c48_8 := sign_c48_8 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  dsimp only [c84_28]
  positivity


theorem sign_c84_29 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_29 f x s v w := by
  have h_c48_8 := sign_c48_8 f x s v w hf hx hs hv hw
  have h_c48_9 := sign_c48_9 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  dsimp only [c84_29]
  positivity


theorem sign_c84_30 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_30 f x s v w := by
  have h_c48_10 := sign_c48_10 f x s v w hf hx hs hv hw
  have h_c48_9 := sign_c48_9 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  dsimp only [c84_30]
  positivity


theorem sign_c84_31 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_31 f x s v w := by
  have h_c48_10 := sign_c48_10 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  dsimp only [c84_31]
  positivity


theorem sign_c84_32 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_32 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  dsimp only [c84_32]
  positivity


theorem sign_c84_33 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_33 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_33]
  positivity


theorem sign_c84_34 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_34 f x s v w := by
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_34]
  positivity


theorem sign_c84_35 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_35 f x s v w := by
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_35]
  positivity


theorem sign_c84_36 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_36 f x s v w := by
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_36]
  positivity


theorem sign_c84_37 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_37 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c48_14 := sign_c48_14 f x s v w hf hx hs hv hw
  have h_c48_4 := sign_c48_4 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  dsimp only [c84_37]
  positivity


theorem sign_c84_38 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_38 f x s v w := by
  have h_c48_0 := sign_c48_0 f x s v w hf hx hs hv hw
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c48_14 := sign_c48_14 f x s v w hf hx hs hv hw
  have h_c48_15 := sign_c48_15 f x s v w hf hx hs hv hw
  have h_c48_4 := sign_c48_4 f x s v w hf hx hs hv hw
  have h_c48_5 := sign_c48_5 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_38]
  positivity


theorem sign_c84_39 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_39 f x s v w := by
  have h_c48_1 := sign_c48_1 f x s v w hf hx hs hv hw
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c48_14 := sign_c48_14 f x s v w hf hx hs hv hw
  have h_c48_15 := sign_c48_15 f x s v w hf hx hs hv hw
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c48_5 := sign_c48_5 f x s v w hf hx hs hv hw
  have h_c48_6 := sign_c48_6 f x s v w hf hx hs hv hw
  have h_c83_0 := sign_c83_0 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_39]
  positivity


theorem sign_c84_40 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_40 f x s v w := by
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c48_15 := sign_c48_15 f x s v w hf hx hs hv hw
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c48_2 := sign_c48_2 f x s v w hf hx hs hv hw
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c48_6 := sign_c48_6 f x s v w hf hx hs hv hw
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c83_1 := sign_c83_1 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_40]
  positivity


theorem sign_c84_41 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_41 f x s v w := by
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c48_3 := sign_c48_3 f x s v w hf hx hs hv hw
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_2 := sign_c83_2 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_41]
  positivity


theorem sign_c84_42 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_42 f x s v w := by
  have h_c48_14 := sign_c48_14 f x s v w hf hx hs hv hw
  have h_c48_4 := sign_c48_4 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  dsimp only [c84_42]
  positivity


theorem sign_c84_43 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_43 f x s v w := by
  have h_c48_14 := sign_c48_14 f x s v w hf hx hs hv hw
  have h_c48_15 := sign_c48_15 f x s v w hf hx hs hv hw
  have h_c48_4 := sign_c48_4 f x s v w hf hx hs hv hw
  have h_c48_5 := sign_c48_5 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  dsimp only [c84_43]
  positivity


theorem sign_c84_44 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_44 f x s v w := by
  have h_c48_14 := sign_c48_14 f x s v w hf hx hs hv hw
  have h_c48_15 := sign_c48_15 f x s v w hf hx hs hv hw
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c48_5 := sign_c48_5 f x s v w hf hx hs hv hw
  have h_c48_6 := sign_c48_6 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_3 := sign_c83_3 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  dsimp only [c84_44]
  positivity


theorem sign_c84_45 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_45 f x s v w := by
  have h_c48_15 := sign_c48_15 f x s v w hf hx hs hv hw
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c48_6 := sign_c48_6 f x s v w hf hx hs hv hw
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_4 := sign_c83_4 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  dsimp only [c84_45]
  positivity


theorem sign_c84_46 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_46 f x s v w := by
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c48_7 := sign_c48_7 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_5 := sign_c83_5 f x s v w hf hx hs hv hw
  dsimp only [c84_46]
  positivity


theorem sign_c84_47 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_47 f x s v w := by
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c48_8 := sign_c48_8 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  dsimp only [c84_47]
  positivity


theorem sign_c84_48 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_48 f x s v w := by
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c48_8 := sign_c48_8 f x s v w hf hx hs hv hw
  have h_c48_9 := sign_c48_9 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_48]
  positivity


theorem sign_c84_49 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_49 f x s v w := by
  have h_c48_10 := sign_c48_10 f x s v w hf hx hs hv hw
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c48_9 := sign_c48_9 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_49]
  positivity


theorem sign_c84_50 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_50 f x s v w := by
  have h_c48_10 := sign_c48_10 f x s v w hf hx hs hv hw
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_50]
  positivity


theorem sign_c84_53 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_53 f x s v w := by
  have h_c48_10 := sign_c48_10 f x s v w hf hx hs hv hw
  have h_c48_15 := sign_c48_15 f x s v w hf hx hs hv hw
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c48_9 := sign_c48_9 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_6 := sign_c83_6 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  dsimp only [c84_53]
  positivity


theorem sign_c84_54 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_54 f x s v w := by
  have h_c48_10 := sign_c48_10 f x s v w hf hx hs hv hw
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_7 := sign_c83_7 f x s v w hf hx hs hv hw
  dsimp only [c84_54]
  positivity


theorem sign_c84_55 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_55 f x s v w := by
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  dsimp only [c84_55]
  positivity


theorem sign_c84_56 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_56 f x s v w := by
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_56]
  positivity


theorem sign_c84_57 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_57 f x s v w := by
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_57]
  positivity


theorem sign_c84_58 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_58 f x s v w := by
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_58]
  positivity


theorem sign_c84_59 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_59 f x s v w := by
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c48_14 := sign_c48_14 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  dsimp only [c84_59]
  positivity


theorem sign_c84_60 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_60 f x s v w := by
  have h_c48_11 := sign_c48_11 f x s v w hf hx hs hv hw
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c48_14 := sign_c48_14 f x s v w hf hx hs hv hw
  have h_c48_15 := sign_c48_15 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_60]
  positivity


theorem sign_c84_61 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_61 f x s v w := by
  have h_c48_12 := sign_c48_12 f x s v w hf hx hs hv hw
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c48_15 := sign_c48_15 f x s v w hf hx hs hv hw
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_8 := sign_c83_8 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_61]
  positivity


theorem sign_c84_62 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_62 f x s v w := by
  have h_c48_13 := sign_c48_13 f x s v w hf hx hs hv hw
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  have h_c83_9 := sign_c83_9 f x s v w hf hx hs hv hw
  dsimp only [c84_62]
  positivity


theorem sign_c84_63 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_63 f x s v w := by
  have h_c48_14 := sign_c48_14 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  dsimp only [c84_63]
  positivity


theorem sign_c84_64 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_64 f x s v w := by
  have h_c48_14 := sign_c48_14 f x s v w hf hx hs hv hw
  have h_c48_15 := sign_c48_15 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  dsimp only [c84_64]
  positivity


theorem sign_c84_65 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_65 f x s v w := by
  have h_c48_15 := sign_c48_15 f x s v w hf hx hs hv hw
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c83_10 := sign_c83_10 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  dsimp only [c84_65]
  positivity


theorem sign_c84_66 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c84_66 f x s v w := by
  have h_c48_16 := sign_c48_16 f x s v w hf hx hs hv hw
  have h_c83_11 := sign_c83_11 f x s v w hf hx hs hv hw
  dsimp only [c84_66]
  positivity


theorem sign_c85_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_0 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c84_0 := sign_c84_0 f x s v w hf hx hs hv hw
  dsimp only [c85_0]
  positivity


theorem sign_c85_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_1 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_0 := sign_c84_0 f x s v w hf hx hs hv hw
  have h_c84_1 := sign_c84_1 f x s v w hf hx hs hv hw
  dsimp only [c85_1]
  positivity


theorem sign_c85_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_2 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_1 := sign_c84_1 f x s v w hf hx hs hv hw
  have h_c84_2 := sign_c84_2 f x s v w hf hx hs hv hw
  dsimp only [c85_2]
  positivity


theorem sign_c85_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_3 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_2 := sign_c84_2 f x s v w hf hx hs hv hw
  have h_c84_3 := sign_c84_3 f x s v w hf hx hs hv hw
  dsimp only [c85_3]
  positivity


theorem sign_c85_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_4 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_3 := sign_c84_3 f x s v w hf hx hs hv hw
  have h_c84_4 := sign_c84_4 f x s v w hf hx hs hv hw
  dsimp only [c85_4]
  positivity


theorem sign_c85_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_5 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_4 := sign_c84_4 f x s v w hf hx hs hv hw
  have h_c84_5 := sign_c84_5 f x s v w hf hx hs hv hw
  dsimp only [c85_5]
  positivity


theorem sign_c85_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_6 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_5 := sign_c84_5 f x s v w hf hx hs hv hw
  dsimp only [c85_6]
  positivity


theorem sign_c85_7 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_7 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c84_0 := sign_c84_0 f x s v w hf hx hs hv hw
  have h_c84_6 := sign_c84_6 f x s v w hf hx hs hv hw
  dsimp only [c85_7]
  positivity


theorem sign_c85_8 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_8 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_0 := sign_c84_0 f x s v w hf hx hs hv hw
  have h_c84_1 := sign_c84_1 f x s v w hf hx hs hv hw
  have h_c84_6 := sign_c84_6 f x s v w hf hx hs hv hw
  have h_c84_7 := sign_c84_7 f x s v w hf hx hs hv hw
  dsimp only [c85_8]
  positivity


theorem sign_c85_9 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_9 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_1 := sign_c84_1 f x s v w hf hx hs hv hw
  have h_c84_2 := sign_c84_2 f x s v w hf hx hs hv hw
  have h_c84_7 := sign_c84_7 f x s v w hf hx hs hv hw
  have h_c84_8 := sign_c84_8 f x s v w hf hx hs hv hw
  dsimp only [c85_9]
  positivity


theorem sign_c85_10 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_10 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_2 := sign_c84_2 f x s v w hf hx hs hv hw
  have h_c84_3 := sign_c84_3 f x s v w hf hx hs hv hw
  have h_c84_8 := sign_c84_8 f x s v w hf hx hs hv hw
  have h_c84_9 := sign_c84_9 f x s v w hf hx hs hv hw
  dsimp only [c85_10]
  positivity


theorem sign_c85_11 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_11 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_10 := sign_c84_10 f x s v w hf hx hs hv hw
  have h_c84_3 := sign_c84_3 f x s v w hf hx hs hv hw
  have h_c84_4 := sign_c84_4 f x s v w hf hx hs hv hw
  have h_c84_9 := sign_c84_9 f x s v w hf hx hs hv hw
  dsimp only [c85_11]
  positivity


theorem sign_c85_12 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_12 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_10 := sign_c84_10 f x s v w hf hx hs hv hw
  have h_c84_11 := sign_c84_11 f x s v w hf hx hs hv hw
  have h_c84_4 := sign_c84_4 f x s v w hf hx hs hv hw
  have h_c84_5 := sign_c84_5 f x s v w hf hx hs hv hw
  dsimp only [c85_12]
  positivity


theorem sign_c85_13 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_13 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_11 := sign_c84_11 f x s v w hf hx hs hv hw
  have h_c84_5 := sign_c84_5 f x s v w hf hx hs hv hw
  dsimp only [c85_13]
  positivity


theorem sign_c85_14 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_14 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c84_12 := sign_c84_12 f x s v w hf hx hs hv hw
  have h_c84_6 := sign_c84_6 f x s v w hf hx hs hv hw
  dsimp only [c85_14]
  positivity


theorem sign_c85_15 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_15 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_12 := sign_c84_12 f x s v w hf hx hs hv hw
  have h_c84_13 := sign_c84_13 f x s v w hf hx hs hv hw
  have h_c84_6 := sign_c84_6 f x s v w hf hx hs hv hw
  have h_c84_7 := sign_c84_7 f x s v w hf hx hs hv hw
  dsimp only [c85_15]
  positivity


theorem sign_c85_16 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_16 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_13 := sign_c84_13 f x s v w hf hx hs hv hw
  have h_c84_14 := sign_c84_14 f x s v w hf hx hs hv hw
  have h_c84_7 := sign_c84_7 f x s v w hf hx hs hv hw
  have h_c84_8 := sign_c84_8 f x s v w hf hx hs hv hw
  dsimp only [c85_16]
  positivity


theorem sign_c85_17 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_17 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_14 := sign_c84_14 f x s v w hf hx hs hv hw
  have h_c84_15 := sign_c84_15 f x s v w hf hx hs hv hw
  have h_c84_8 := sign_c84_8 f x s v w hf hx hs hv hw
  have h_c84_9 := sign_c84_9 f x s v w hf hx hs hv hw
  dsimp only [c85_17]
  positivity


theorem sign_c85_18 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_18 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_10 := sign_c84_10 f x s v w hf hx hs hv hw
  have h_c84_15 := sign_c84_15 f x s v w hf hx hs hv hw
  have h_c84_16 := sign_c84_16 f x s v w hf hx hs hv hw
  have h_c84_9 := sign_c84_9 f x s v w hf hx hs hv hw
  dsimp only [c85_18]
  positivity


theorem sign_c85_19 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_19 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_10 := sign_c84_10 f x s v w hf hx hs hv hw
  have h_c84_11 := sign_c84_11 f x s v w hf hx hs hv hw
  have h_c84_16 := sign_c84_16 f x s v w hf hx hs hv hw
  have h_c84_17 := sign_c84_17 f x s v w hf hx hs hv hw
  dsimp only [c85_19]
  positivity


theorem sign_c85_20 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_20 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_11 := sign_c84_11 f x s v w hf hx hs hv hw
  have h_c84_17 := sign_c84_17 f x s v w hf hx hs hv hw
  dsimp only [c85_20]
  positivity


theorem sign_c85_21 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_21 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c84_12 := sign_c84_12 f x s v w hf hx hs hv hw
  dsimp only [c85_21]
  positivity


theorem sign_c85_22 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_22 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_12 := sign_c84_12 f x s v w hf hx hs hv hw
  have h_c84_13 := sign_c84_13 f x s v w hf hx hs hv hw
  dsimp only [c85_22]
  positivity


theorem sign_c85_23 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_23 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_13 := sign_c84_13 f x s v w hf hx hs hv hw
  have h_c84_14 := sign_c84_14 f x s v w hf hx hs hv hw
  dsimp only [c85_23]
  positivity


theorem sign_c85_24 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_24 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_14 := sign_c84_14 f x s v w hf hx hs hv hw
  have h_c84_15 := sign_c84_15 f x s v w hf hx hs hv hw
  dsimp only [c85_24]
  positivity


theorem sign_c85_25 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_25 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_15 := sign_c84_15 f x s v w hf hx hs hv hw
  have h_c84_16 := sign_c84_16 f x s v w hf hx hs hv hw
  dsimp only [c85_25]
  positivity


theorem sign_c85_26 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_26 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_16 := sign_c84_16 f x s v w hf hx hs hv hw
  have h_c84_17 := sign_c84_17 f x s v w hf hx hs hv hw
  dsimp only [c85_26]
  positivity


theorem sign_c85_27 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_27 f x s v w := by
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_17 := sign_c84_17 f x s v w hf hx hs hv hw
  dsimp only [c85_27]
  positivity


theorem sign_c85_28 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_28 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c84_18 := sign_c84_18 f x s v w hf hx hs hv hw
  dsimp only [c85_28]
  positivity


theorem sign_c85_29 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_29 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_18 := sign_c84_18 f x s v w hf hx hs hv hw
  have h_c84_19 := sign_c84_19 f x s v w hf hx hs hv hw
  dsimp only [c85_29]
  positivity


theorem sign_c85_30 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_30 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_19 := sign_c84_19 f x s v w hf hx hs hv hw
  have h_c84_20 := sign_c84_20 f x s v w hf hx hs hv hw
  dsimp only [c85_30]
  positivity


theorem sign_c85_31 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_31 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_20 := sign_c84_20 f x s v w hf hx hs hv hw
  have h_c84_21 := sign_c84_21 f x s v w hf hx hs hv hw
  dsimp only [c85_31]
  positivity


theorem sign_c85_32 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_32 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_21 := sign_c84_21 f x s v w hf hx hs hv hw
  have h_c84_22 := sign_c84_22 f x s v w hf hx hs hv hw
  dsimp only [c85_32]
  positivity


theorem sign_c85_33 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_33 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_22 := sign_c84_22 f x s v w hf hx hs hv hw
  dsimp only [c85_33]
  positivity


theorem sign_c85_38 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_38 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_21 := sign_c84_21 f x s v w hf hx hs hv hw
  have h_c84_22 := sign_c84_22 f x s v w hf hx hs hv hw
  have h_c84_26 := sign_c84_26 f x s v w hf hx hs hv hw
  have h_c84_27 := sign_c84_27 f x s v w hf hx hs hv hw
  dsimp only [c85_38]
  positivity


theorem sign_c85_39 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_39 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_22 := sign_c84_22 f x s v w hf hx hs hv hw
  have h_c84_27 := sign_c84_27 f x s v w hf hx hs hv hw
  dsimp only [c85_39]
  positivity


theorem sign_c85_44 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_44 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_26 := sign_c84_26 f x s v w hf hx hs hv hw
  have h_c84_27 := sign_c84_27 f x s v w hf hx hs hv hw
  dsimp only [c85_44]
  positivity


theorem sign_c85_45 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_45 f x s v w := by
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_27 := sign_c84_27 f x s v w hf hx hs hv hw
  dsimp only [c85_45]
  positivity


theorem sign_c85_46 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_46 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c84_28 := sign_c84_28 f x s v w hf hx hs hv hw
  dsimp only [c85_46]
  positivity


theorem sign_c85_47 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_47 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_28 := sign_c84_28 f x s v w hf hx hs hv hw
  have h_c84_29 := sign_c84_29 f x s v w hf hx hs hv hw
  dsimp only [c85_47]
  positivity


theorem sign_c85_48 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_48 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_29 := sign_c84_29 f x s v w hf hx hs hv hw
  have h_c84_30 := sign_c84_30 f x s v w hf hx hs hv hw
  dsimp only [c85_48]
  positivity


theorem sign_c85_49 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_49 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_30 := sign_c84_30 f x s v w hf hx hs hv hw
  have h_c84_31 := sign_c84_31 f x s v w hf hx hs hv hw
  dsimp only [c85_49]
  positivity


theorem sign_c85_50 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_50 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_31 := sign_c84_31 f x s v w hf hx hs hv hw
  dsimp only [c85_50]
  positivity


theorem sign_c85_54 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_54 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_30 := sign_c84_30 f x s v w hf hx hs hv hw
  have h_c84_31 := sign_c84_31 f x s v w hf hx hs hv hw
  dsimp only [c85_54]
  positivity


theorem sign_c85_55 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_55 f x s v w := by
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_31 := sign_c84_31 f x s v w hf hx hs hv hw
  dsimp only [c85_55]
  positivity


theorem sign_c85_56 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_56 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c84_32 := sign_c84_32 f x s v w hf hx hs hv hw
  dsimp only [c85_56]
  positivity


theorem sign_c85_57 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_57 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_32 := sign_c84_32 f x s v w hf hx hs hv hw
  have h_c84_33 := sign_c84_33 f x s v w hf hx hs hv hw
  dsimp only [c85_57]
  positivity


theorem sign_c85_58 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_58 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_33 := sign_c84_33 f x s v w hf hx hs hv hw
  have h_c84_34 := sign_c84_34 f x s v w hf hx hs hv hw
  dsimp only [c85_58]
  positivity


theorem sign_c85_59 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_59 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_34 := sign_c84_34 f x s v w hf hx hs hv hw
  have h_c84_35 := sign_c84_35 f x s v w hf hx hs hv hw
  dsimp only [c85_59]
  positivity


theorem sign_c85_60 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_60 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_35 := sign_c84_35 f x s v w hf hx hs hv hw
  have h_c84_36 := sign_c84_36 f x s v w hf hx hs hv hw
  dsimp only [c85_60]
  positivity


theorem sign_c85_61 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_61 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_36 := sign_c84_36 f x s v w hf hx hs hv hw
  dsimp only [c85_61]
  positivity


theorem sign_c85_62 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_62 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c84_32 := sign_c84_32 f x s v w hf hx hs hv hw
  have h_c84_37 := sign_c84_37 f x s v w hf hx hs hv hw
  dsimp only [c85_62]
  positivity


theorem sign_c85_63 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_63 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_32 := sign_c84_32 f x s v w hf hx hs hv hw
  have h_c84_33 := sign_c84_33 f x s v w hf hx hs hv hw
  have h_c84_37 := sign_c84_37 f x s v w hf hx hs hv hw
  have h_c84_38 := sign_c84_38 f x s v w hf hx hs hv hw
  dsimp only [c85_63]
  positivity


theorem sign_c85_64 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_64 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_33 := sign_c84_33 f x s v w hf hx hs hv hw
  have h_c84_34 := sign_c84_34 f x s v w hf hx hs hv hw
  have h_c84_38 := sign_c84_38 f x s v w hf hx hs hv hw
  have h_c84_39 := sign_c84_39 f x s v w hf hx hs hv hw
  dsimp only [c85_64]
  positivity


theorem sign_c85_65 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_65 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_34 := sign_c84_34 f x s v w hf hx hs hv hw
  have h_c84_35 := sign_c84_35 f x s v w hf hx hs hv hw
  have h_c84_39 := sign_c84_39 f x s v w hf hx hs hv hw
  have h_c84_40 := sign_c84_40 f x s v w hf hx hs hv hw
  dsimp only [c85_65]
  positivity


theorem sign_c85_66 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_66 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_35 := sign_c84_35 f x s v w hf hx hs hv hw
  have h_c84_36 := sign_c84_36 f x s v w hf hx hs hv hw
  have h_c84_40 := sign_c84_40 f x s v w hf hx hs hv hw
  have h_c84_41 := sign_c84_41 f x s v w hf hx hs hv hw
  dsimp only [c85_66]
  positivity


theorem sign_c85_67 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_67 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_36 := sign_c84_36 f x s v w hf hx hs hv hw
  have h_c84_41 := sign_c84_41 f x s v w hf hx hs hv hw
  dsimp only [c85_67]
  positivity


theorem sign_c85_68 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_68 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c84_37 := sign_c84_37 f x s v w hf hx hs hv hw
  have h_c84_42 := sign_c84_42 f x s v w hf hx hs hv hw
  dsimp only [c85_68]
  positivity


theorem sign_c85_69 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_69 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_37 := sign_c84_37 f x s v w hf hx hs hv hw
  have h_c84_38 := sign_c84_38 f x s v w hf hx hs hv hw
  have h_c84_42 := sign_c84_42 f x s v w hf hx hs hv hw
  have h_c84_43 := sign_c84_43 f x s v w hf hx hs hv hw
  dsimp only [c85_69]
  positivity


theorem sign_c85_70 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_70 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_38 := sign_c84_38 f x s v w hf hx hs hv hw
  have h_c84_39 := sign_c84_39 f x s v w hf hx hs hv hw
  have h_c84_43 := sign_c84_43 f x s v w hf hx hs hv hw
  have h_c84_44 := sign_c84_44 f x s v w hf hx hs hv hw
  dsimp only [c85_70]
  positivity


theorem sign_c85_71 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_71 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_39 := sign_c84_39 f x s v w hf hx hs hv hw
  have h_c84_40 := sign_c84_40 f x s v w hf hx hs hv hw
  have h_c84_44 := sign_c84_44 f x s v w hf hx hs hv hw
  have h_c84_45 := sign_c84_45 f x s v w hf hx hs hv hw
  dsimp only [c85_71]
  positivity


theorem sign_c85_72 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_72 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_40 := sign_c84_40 f x s v w hf hx hs hv hw
  have h_c84_41 := sign_c84_41 f x s v w hf hx hs hv hw
  have h_c84_45 := sign_c84_45 f x s v w hf hx hs hv hw
  have h_c84_46 := sign_c84_46 f x s v w hf hx hs hv hw
  dsimp only [c85_72]
  positivity


theorem sign_c85_73 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_73 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_41 := sign_c84_41 f x s v w hf hx hs hv hw
  have h_c84_46 := sign_c84_46 f x s v w hf hx hs hv hw
  dsimp only [c85_73]
  positivity


theorem sign_c85_74 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_74 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c84_42 := sign_c84_42 f x s v w hf hx hs hv hw
  dsimp only [c85_74]
  positivity


theorem sign_c85_75 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_75 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_42 := sign_c84_42 f x s v w hf hx hs hv hw
  have h_c84_43 := sign_c84_43 f x s v w hf hx hs hv hw
  dsimp only [c85_75]
  positivity


theorem sign_c85_76 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_76 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_43 := sign_c84_43 f x s v w hf hx hs hv hw
  have h_c84_44 := sign_c84_44 f x s v w hf hx hs hv hw
  dsimp only [c85_76]
  positivity


theorem sign_c85_77 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_77 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_44 := sign_c84_44 f x s v w hf hx hs hv hw
  have h_c84_45 := sign_c84_45 f x s v w hf hx hs hv hw
  dsimp only [c85_77]
  positivity


theorem sign_c85_78 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_78 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_45 := sign_c84_45 f x s v w hf hx hs hv hw
  have h_c84_46 := sign_c84_46 f x s v w hf hx hs hv hw
  dsimp only [c85_78]
  positivity


theorem sign_c85_79 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_79 f x s v w := by
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_46 := sign_c84_46 f x s v w hf hx hs hv hw
  dsimp only [c85_79]
  positivity


theorem sign_c85_80 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_80 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c84_47 := sign_c84_47 f x s v w hf hx hs hv hw
  dsimp only [c85_80]
  positivity


theorem sign_c85_81 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_81 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_47 := sign_c84_47 f x s v w hf hx hs hv hw
  have h_c84_48 := sign_c84_48 f x s v w hf hx hs hv hw
  dsimp only [c85_81]
  positivity


theorem sign_c85_82 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_82 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_48 := sign_c84_48 f x s v w hf hx hs hv hw
  have h_c84_49 := sign_c84_49 f x s v w hf hx hs hv hw
  dsimp only [c85_82]
  positivity


theorem sign_c85_83 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_83 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_49 := sign_c84_49 f x s v w hf hx hs hv hw
  have h_c84_50 := sign_c84_50 f x s v w hf hx hs hv hw
  dsimp only [c85_83]
  positivity


theorem sign_c85_84 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_84 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_50 := sign_c84_50 f x s v w hf hx hs hv hw
  dsimp only [c85_84]
  positivity


theorem sign_c85_88 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_88 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_49 := sign_c84_49 f x s v w hf hx hs hv hw
  have h_c84_50 := sign_c84_50 f x s v w hf hx hs hv hw
  have h_c84_53 := sign_c84_53 f x s v w hf hx hs hv hw
  have h_c84_54 := sign_c84_54 f x s v w hf hx hs hv hw
  dsimp only [c85_88]
  positivity


theorem sign_c85_89 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_89 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_50 := sign_c84_50 f x s v w hf hx hs hv hw
  have h_c84_54 := sign_c84_54 f x s v w hf hx hs hv hw
  dsimp only [c85_89]
  positivity


theorem sign_c85_93 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_93 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_53 := sign_c84_53 f x s v w hf hx hs hv hw
  have h_c84_54 := sign_c84_54 f x s v w hf hx hs hv hw
  dsimp only [c85_93]
  positivity


theorem sign_c85_94 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_94 f x s v w := by
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_54 := sign_c84_54 f x s v w hf hx hs hv hw
  dsimp only [c85_94]
  positivity


theorem sign_c85_95 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_95 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c84_55 := sign_c84_55 f x s v w hf hx hs hv hw
  dsimp only [c85_95]
  positivity


theorem sign_c85_96 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_96 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_55 := sign_c84_55 f x s v w hf hx hs hv hw
  have h_c84_56 := sign_c84_56 f x s v w hf hx hs hv hw
  dsimp only [c85_96]
  positivity


theorem sign_c85_97 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_97 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_56 := sign_c84_56 f x s v w hf hx hs hv hw
  have h_c84_57 := sign_c84_57 f x s v w hf hx hs hv hw
  dsimp only [c85_97]
  positivity


theorem sign_c85_98 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_98 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_57 := sign_c84_57 f x s v w hf hx hs hv hw
  have h_c84_58 := sign_c84_58 f x s v w hf hx hs hv hw
  dsimp only [c85_98]
  positivity


theorem sign_c85_99 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_99 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c84_58 := sign_c84_58 f x s v w hf hx hs hv hw
  dsimp only [c85_99]
  positivity


theorem sign_c85_100 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_100 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c84_55 := sign_c84_55 f x s v w hf hx hs hv hw
  have h_c84_59 := sign_c84_59 f x s v w hf hx hs hv hw
  dsimp only [c85_100]
  positivity


theorem sign_c85_101 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_101 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_55 := sign_c84_55 f x s v w hf hx hs hv hw
  have h_c84_56 := sign_c84_56 f x s v w hf hx hs hv hw
  have h_c84_59 := sign_c84_59 f x s v w hf hx hs hv hw
  have h_c84_60 := sign_c84_60 f x s v w hf hx hs hv hw
  dsimp only [c85_101]
  positivity


theorem sign_c85_102 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_102 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_56 := sign_c84_56 f x s v w hf hx hs hv hw
  have h_c84_57 := sign_c84_57 f x s v w hf hx hs hv hw
  have h_c84_60 := sign_c84_60 f x s v w hf hx hs hv hw
  have h_c84_61 := sign_c84_61 f x s v w hf hx hs hv hw
  dsimp only [c85_102]
  positivity


theorem sign_c85_103 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_103 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_57 := sign_c84_57 f x s v w hf hx hs hv hw
  have h_c84_58 := sign_c84_58 f x s v w hf hx hs hv hw
  have h_c84_61 := sign_c84_61 f x s v w hf hx hs hv hw
  have h_c84_62 := sign_c84_62 f x s v w hf hx hs hv hw
  dsimp only [c85_103]
  positivity


theorem sign_c85_104 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_104 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_58 := sign_c84_58 f x s v w hf hx hs hv hw
  have h_c84_62 := sign_c84_62 f x s v w hf hx hs hv hw
  dsimp only [c85_104]
  positivity


theorem sign_c85_105 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_105 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c84_59 := sign_c84_59 f x s v w hf hx hs hv hw
  have h_c84_63 := sign_c84_63 f x s v w hf hx hs hv hw
  dsimp only [c85_105]
  positivity


theorem sign_c85_106 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_106 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_59 := sign_c84_59 f x s v w hf hx hs hv hw
  have h_c84_60 := sign_c84_60 f x s v w hf hx hs hv hw
  have h_c84_63 := sign_c84_63 f x s v w hf hx hs hv hw
  have h_c84_64 := sign_c84_64 f x s v w hf hx hs hv hw
  dsimp only [c85_106]
  positivity


theorem sign_c85_107 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_107 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_60 := sign_c84_60 f x s v w hf hx hs hv hw
  have h_c84_61 := sign_c84_61 f x s v w hf hx hs hv hw
  have h_c84_64 := sign_c84_64 f x s v w hf hx hs hv hw
  have h_c84_65 := sign_c84_65 f x s v w hf hx hs hv hw
  dsimp only [c85_107]
  positivity


theorem sign_c85_108 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_108 f x s v w := by
  have h_c81_0 := sign_c81_0 f x s v w hf hx hs hv hw
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_61 := sign_c84_61 f x s v w hf hx hs hv hw
  have h_c84_62 := sign_c84_62 f x s v w hf hx hs hv hw
  have h_c84_65 := sign_c84_65 f x s v w hf hx hs hv hw
  have h_c84_66 := sign_c84_66 f x s v w hf hx hs hv hw
  dsimp only [c85_108]
  positivity


theorem sign_c85_109 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_109 f x s v w := by
  have h_c81_1 := sign_c81_1 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_62 := sign_c84_62 f x s v w hf hx hs hv hw
  have h_c84_66 := sign_c84_66 f x s v w hf hx hs hv hw
  dsimp only [c85_109]
  positivity


theorem sign_c85_110 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_110 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c84_63 := sign_c84_63 f x s v w hf hx hs hv hw
  dsimp only [c85_110]
  positivity


theorem sign_c85_111 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_111 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_63 := sign_c84_63 f x s v w hf hx hs hv hw
  have h_c84_64 := sign_c84_64 f x s v w hf hx hs hv hw
  dsimp only [c85_111]
  positivity


theorem sign_c85_112 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_112 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_64 := sign_c84_64 f x s v w hf hx hs hv hw
  have h_c84_65 := sign_c84_65 f x s v w hf hx hs hv hw
  dsimp only [c85_112]
  positivity


theorem sign_c85_113 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_113 f x s v w := by
  have h_c81_2 := sign_c81_2 f x s v w hf hx hs hv hw
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_65 := sign_c84_65 f x s v w hf hx hs hv hw
  have h_c84_66 := sign_c84_66 f x s v w hf hx hs hv hw
  dsimp only [c85_113]
  positivity


theorem sign_c85_114 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c85_114 f x s v w := by
  have h_c81_3 := sign_c81_3 f x s v w hf hx hs hv hw
  have h_c84_66 := sign_c84_66 f x s v w hf hx hs hv hw
  dsimp only [c85_114]
  positivity


theorem sign_c97_0 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_0 f x s v w := by
  have h_c85_0 := sign_c85_0 f x s v w hf hx hs hv hw
  dsimp only [c97_0]
  positivity


theorem sign_c97_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_1 f x s v w := by
  have h_c85_1 := sign_c85_1 f x s v w hf hx hs hv hw
  dsimp only [c97_1]
  positivity


theorem sign_c97_2 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_2 f x s v w := by
  have h_c85_2 := sign_c85_2 f x s v w hf hx hs hv hw
  dsimp only [c97_2]
  positivity


theorem sign_c97_3 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_3 f x s v w := by
  have h_c85_3 := sign_c85_3 f x s v w hf hx hs hv hw
  dsimp only [c97_3]
  positivity


theorem sign_c97_4 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_4 f x s v w := by
  have h_c85_4 := sign_c85_4 f x s v w hf hx hs hv hw
  dsimp only [c97_4]
  positivity


theorem sign_c97_5 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_5 f x s v w := by
  have h_c85_5 := sign_c85_5 f x s v w hf hx hs hv hw
  dsimp only [c97_5]
  positivity


theorem sign_c97_6 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_6 f x s v w := by
  have h_c85_6 := sign_c85_6 f x s v w hf hx hs hv hw
  dsimp only [c97_6]
  positivity


theorem sign_c97_7 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_7 f x s v w := by
  have h_c85_7 := sign_c85_7 f x s v w hf hx hs hv hw
  dsimp only [c97_7]
  positivity


theorem sign_c97_8 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_8 f x s v w := by
  have h_c85_8 := sign_c85_8 f x s v w hf hx hs hv hw
  dsimp only [c97_8]
  positivity


theorem sign_c97_9 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_9 f x s v w := by
  have h_c85_9 := sign_c85_9 f x s v w hf hx hs hv hw
  dsimp only [c97_9]
  positivity


theorem sign_c97_10 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_10 f x s v w := by
  have h_c85_10 := sign_c85_10 f x s v w hf hx hs hv hw
  dsimp only [c97_10]
  positivity


theorem sign_c97_11 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_11 f x s v w := by
  have h_c85_11 := sign_c85_11 f x s v w hf hx hs hv hw
  dsimp only [c97_11]
  positivity


theorem sign_c97_12 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_12 f x s v w := by
  have h_c85_12 := sign_c85_12 f x s v w hf hx hs hv hw
  dsimp only [c97_12]
  positivity


theorem sign_c97_13 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_13 f x s v w := by
  have h_c85_13 := sign_c85_13 f x s v w hf hx hs hv hw
  dsimp only [c97_13]
  positivity


theorem sign_c97_14 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_14 f x s v w := by
  have h_c85_14 := sign_c85_14 f x s v w hf hx hs hv hw
  dsimp only [c97_14]
  positivity


theorem sign_c97_15 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_15 f x s v w := by
  have h_c85_15 := sign_c85_15 f x s v w hf hx hs hv hw
  dsimp only [c97_15]
  positivity


theorem sign_c97_16 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_16 f x s v w := by
  have h_c85_16 := sign_c85_16 f x s v w hf hx hs hv hw
  dsimp only [c97_16]
  positivity


theorem sign_c97_17 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_17 f x s v w := by
  have h_c85_17 := sign_c85_17 f x s v w hf hx hs hv hw
  dsimp only [c97_17]
  positivity


theorem sign_c97_18 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_18 f x s v w := by
  have h_c85_18 := sign_c85_18 f x s v w hf hx hs hv hw
  dsimp only [c97_18]
  positivity


theorem sign_c97_19 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_19 f x s v w := by
  have h_c85_19 := sign_c85_19 f x s v w hf hx hs hv hw
  dsimp only [c97_19]
  positivity


theorem sign_c97_20 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_20 f x s v w := by
  have h_c85_20 := sign_c85_20 f x s v w hf hx hs hv hw
  dsimp only [c97_20]
  positivity


theorem sign_c97_21 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_21 f x s v w := by
  have h_c85_21 := sign_c85_21 f x s v w hf hx hs hv hw
  dsimp only [c97_21]
  positivity


theorem sign_c97_22 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_22 f x s v w := by
  have h_c85_22 := sign_c85_22 f x s v w hf hx hs hv hw
  dsimp only [c97_22]
  positivity


theorem sign_c97_23 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_23 f x s v w := by
  have h_c85_23 := sign_c85_23 f x s v w hf hx hs hv hw
  dsimp only [c97_23]
  positivity


theorem sign_c97_24 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_24 f x s v w := by
  have h_c85_24 := sign_c85_24 f x s v w hf hx hs hv hw
  dsimp only [c97_24]
  positivity


theorem sign_c97_25 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_25 f x s v w := by
  have h_c85_25 := sign_c85_25 f x s v w hf hx hs hv hw
  dsimp only [c97_25]
  positivity


theorem sign_c97_26 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_26 f x s v w := by
  have h_c85_26 := sign_c85_26 f x s v w hf hx hs hv hw
  dsimp only [c97_26]
  positivity


theorem sign_c97_27 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_27 f x s v w := by
  have h_c85_27 := sign_c85_27 f x s v w hf hx hs hv hw
  dsimp only [c97_27]
  positivity


theorem sign_c97_28 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_28 f x s v w := by
  have h_c85_28 := sign_c85_28 f x s v w hf hx hs hv hw
  dsimp only [c97_28]
  positivity


theorem sign_c97_29 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_29 f x s v w := by
  have h_c85_29 := sign_c85_29 f x s v w hf hx hs hv hw
  dsimp only [c97_29]
  positivity


theorem sign_c97_30 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_30 f x s v w := by
  have h_c85_30 := sign_c85_30 f x s v w hf hx hs hv hw
  dsimp only [c97_30]
  positivity


theorem sign_c97_31 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_31 f x s v w := by
  have h_c85_31 := sign_c85_31 f x s v w hf hx hs hv hw
  dsimp only [c97_31]
  positivity


theorem sign_c97_32 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_32 f x s v w := by
  have h_c85_32 := sign_c85_32 f x s v w hf hx hs hv hw
  dsimp only [c97_32]
  positivity


theorem sign_c97_33 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_33 f x s v w := by
  have h_c85_33 := sign_c85_33 f x s v w hf hx hs hv hw
  dsimp only [c97_33]
  positivity


theorem sign_c97_38 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_38 f x s v w := by
  have h_c85_38 := sign_c85_38 f x s v w hf hx hs hv hw
  have h_c96_4 := sign_c96_4 f x s v w hf hx hs hv hw
  dsimp only [c97_38]
  positivity


theorem sign_c97_39 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_39 f x s v w := by
  have h_c85_39 := sign_c85_39 f x s v w hf hx hs hv hw
  dsimp only [c97_39]
  positivity


theorem sign_c97_44 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_44 f x s v w := by
  have h_c85_44 := sign_c85_44 f x s v w hf hx hs hv hw
  have h_c96_9 := sign_c96_9 f x s v w hf hx hs hv hw
  dsimp only [c97_44]
  positivity


theorem sign_c97_45 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_45 f x s v w := by
  have h_c85_45 := sign_c85_45 f x s v w hf hx hs hv hw
  dsimp only [c97_45]
  positivity


theorem sign_c97_46 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_46 f x s v w := by
  have h_c85_46 := sign_c85_46 f x s v w hf hx hs hv hw
  dsimp only [c97_46]
  positivity


theorem sign_c97_47 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_47 f x s v w := by
  have h_c85_47 := sign_c85_47 f x s v w hf hx hs hv hw
  dsimp only [c97_47]
  positivity


theorem sign_c97_48 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_48 f x s v w := by
  have h_c85_48 := sign_c85_48 f x s v w hf hx hs hv hw
  dsimp only [c97_48]
  positivity


theorem sign_c97_49 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_49 f x s v w := by
  have h_c85_49 := sign_c85_49 f x s v w hf hx hs hv hw
  dsimp only [c97_49]
  positivity


theorem sign_c97_50 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_50 f x s v w := by
  have h_c85_50 := sign_c85_50 f x s v w hf hx hs hv hw
  dsimp only [c97_50]
  positivity


theorem sign_c97_54 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_54 f x s v w := by
  have h_c85_54 := sign_c85_54 f x s v w hf hx hs hv hw
  have h_c96_13 := sign_c96_13 f x s v w hf hx hs hv hw
  dsimp only [c97_54]
  positivity


theorem sign_c97_55 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_55 f x s v w := by
  have h_c85_55 := sign_c85_55 f x s v w hf hx hs hv hw
  dsimp only [c97_55]
  positivity


theorem sign_c97_56 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_56 f x s v w := by
  have h_c85_56 := sign_c85_56 f x s v w hf hx hs hv hw
  dsimp only [c97_56]
  positivity


theorem sign_c97_57 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_57 f x s v w := by
  have h_c85_57 := sign_c85_57 f x s v w hf hx hs hv hw
  dsimp only [c97_57]
  positivity


theorem sign_c97_58 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_58 f x s v w := by
  have h_c85_58 := sign_c85_58 f x s v w hf hx hs hv hw
  dsimp only [c97_58]
  positivity


theorem sign_c97_59 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_59 f x s v w := by
  have h_c85_59 := sign_c85_59 f x s v w hf hx hs hv hw
  dsimp only [c97_59]
  positivity


theorem sign_c97_60 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_60 f x s v w := by
  have h_c85_60 := sign_c85_60 f x s v w hf hx hs hv hw
  dsimp only [c97_60]
  positivity


theorem sign_c97_61 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_61 f x s v w := by
  have h_c85_61 := sign_c85_61 f x s v w hf hx hs hv hw
  dsimp only [c97_61]
  positivity


theorem sign_c97_62 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_62 f x s v w := by
  have h_c85_62 := sign_c85_62 f x s v w hf hx hs hv hw
  dsimp only [c97_62]
  positivity


theorem sign_c97_63 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_63 f x s v w := by
  have h_c85_63 := sign_c85_63 f x s v w hf hx hs hv hw
  dsimp only [c97_63]
  positivity


theorem sign_c97_64 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_64 f x s v w := by
  have h_c85_64 := sign_c85_64 f x s v w hf hx hs hv hw
  dsimp only [c97_64]
  positivity


theorem sign_c97_65 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_65 f x s v w := by
  have h_c85_65 := sign_c85_65 f x s v w hf hx hs hv hw
  dsimp only [c97_65]
  positivity


theorem sign_c97_66 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_66 f x s v w := by
  have h_c85_66 := sign_c85_66 f x s v w hf hx hs hv hw
  dsimp only [c97_66]
  positivity


theorem sign_c97_67 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_67 f x s v w := by
  have h_c85_67 := sign_c85_67 f x s v w hf hx hs hv hw
  dsimp only [c97_67]
  positivity


theorem sign_c97_68 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_68 f x s v w := by
  have h_c85_68 := sign_c85_68 f x s v w hf hx hs hv hw
  dsimp only [c97_68]
  positivity


theorem sign_c97_69 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_69 f x s v w := by
  have h_c85_69 := sign_c85_69 f x s v w hf hx hs hv hw
  dsimp only [c97_69]
  positivity


theorem sign_c97_70 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_70 f x s v w := by
  have h_c85_70 := sign_c85_70 f x s v w hf hx hs hv hw
  dsimp only [c97_70]
  positivity


theorem sign_c97_71 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_71 f x s v w := by
  have h_c85_71 := sign_c85_71 f x s v w hf hx hs hv hw
  dsimp only [c97_71]
  positivity


theorem sign_c97_72 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_72 f x s v w := by
  have h_c85_72 := sign_c85_72 f x s v w hf hx hs hv hw
  dsimp only [c97_72]
  positivity


theorem sign_c97_73 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_73 f x s v w := by
  have h_c85_73 := sign_c85_73 f x s v w hf hx hs hv hw
  dsimp only [c97_73]
  positivity


theorem sign_c97_74 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_74 f x s v w := by
  have h_c85_74 := sign_c85_74 f x s v w hf hx hs hv hw
  dsimp only [c97_74]
  positivity


theorem sign_c97_75 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_75 f x s v w := by
  have h_c85_75 := sign_c85_75 f x s v w hf hx hs hv hw
  dsimp only [c97_75]
  positivity


theorem sign_c97_76 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_76 f x s v w := by
  have h_c85_76 := sign_c85_76 f x s v w hf hx hs hv hw
  dsimp only [c97_76]
  positivity


theorem sign_c97_77 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_77 f x s v w := by
  have h_c85_77 := sign_c85_77 f x s v w hf hx hs hv hw
  dsimp only [c97_77]
  positivity


theorem sign_c97_78 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_78 f x s v w := by
  have h_c85_78 := sign_c85_78 f x s v w hf hx hs hv hw
  dsimp only [c97_78]
  positivity


theorem sign_c97_79 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_79 f x s v w := by
  have h_c85_79 := sign_c85_79 f x s v w hf hx hs hv hw
  dsimp only [c97_79]
  positivity


theorem sign_c97_80 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_80 f x s v w := by
  have h_c85_80 := sign_c85_80 f x s v w hf hx hs hv hw
  dsimp only [c97_80]
  positivity


theorem sign_c97_81 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_81 f x s v w := by
  have h_c85_81 := sign_c85_81 f x s v w hf hx hs hv hw
  dsimp only [c97_81]
  positivity


theorem sign_c97_82 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_82 f x s v w := by
  have h_c85_82 := sign_c85_82 f x s v w hf hx hs hv hw
  dsimp only [c97_82]
  positivity


theorem sign_c97_83 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_83 f x s v w := by
  have h_c85_83 := sign_c85_83 f x s v w hf hx hs hv hw
  dsimp only [c97_83]
  positivity


theorem sign_c97_84 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_84 f x s v w := by
  have h_c85_84 := sign_c85_84 f x s v w hf hx hs hv hw
  dsimp only [c97_84]
  positivity


theorem sign_c97_88 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_88 f x s v w := by
  have h_c85_88 := sign_c85_88 f x s v w hf hx hs hv hw
  have h_c96_17 := sign_c96_17 f x s v w hf hx hs hv hw
  dsimp only [c97_88]
  positivity


theorem sign_c97_89 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_89 f x s v w := by
  have h_c85_89 := sign_c85_89 f x s v w hf hx hs hv hw
  dsimp only [c97_89]
  positivity


theorem sign_c97_93 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_93 f x s v w := by
  have h_c85_93 := sign_c85_93 f x s v w hf hx hs hv hw
  have h_c96_21 := sign_c96_21 f x s v w hf hx hs hv hw
  dsimp only [c97_93]
  positivity


theorem sign_c97_94 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_94 f x s v w := by
  have h_c85_94 := sign_c85_94 f x s v w hf hx hs hv hw
  dsimp only [c97_94]
  positivity


theorem sign_c97_95 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_95 f x s v w := by
  have h_c85_95 := sign_c85_95 f x s v w hf hx hs hv hw
  dsimp only [c97_95]
  positivity


theorem sign_c97_96 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_96 f x s v w := by
  have h_c85_96 := sign_c85_96 f x s v w hf hx hs hv hw
  dsimp only [c97_96]
  positivity


theorem sign_c97_97 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_97 f x s v w := by
  have h_c85_97 := sign_c85_97 f x s v w hf hx hs hv hw
  dsimp only [c97_97]
  positivity


theorem sign_c97_98 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_98 f x s v w := by
  have h_c85_98 := sign_c85_98 f x s v w hf hx hs hv hw
  dsimp only [c97_98]
  positivity


theorem sign_c97_99 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_99 f x s v w := by
  have h_c85_99 := sign_c85_99 f x s v w hf hx hs hv hw
  dsimp only [c97_99]
  positivity


theorem sign_c97_100 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_100 f x s v w := by
  have h_c85_100 := sign_c85_100 f x s v w hf hx hs hv hw
  dsimp only [c97_100]
  positivity


theorem sign_c97_101 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_101 f x s v w := by
  have h_c85_101 := sign_c85_101 f x s v w hf hx hs hv hw
  dsimp only [c97_101]
  positivity


theorem sign_c97_102 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_102 f x s v w := by
  have h_c85_102 := sign_c85_102 f x s v w hf hx hs hv hw
  dsimp only [c97_102]
  positivity


theorem sign_c97_103 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_103 f x s v w := by
  have h_c85_103 := sign_c85_103 f x s v w hf hx hs hv hw
  dsimp only [c97_103]
  positivity


theorem sign_c97_104 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_104 f x s v w := by
  have h_c85_104 := sign_c85_104 f x s v w hf hx hs hv hw
  dsimp only [c97_104]
  positivity


theorem sign_c97_105 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_105 f x s v w := by
  have h_c85_105 := sign_c85_105 f x s v w hf hx hs hv hw
  dsimp only [c97_105]
  positivity


theorem sign_c97_106 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_106 f x s v w := by
  have h_c85_106 := sign_c85_106 f x s v w hf hx hs hv hw
  dsimp only [c97_106]
  positivity


theorem sign_c97_107 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_107 f x s v w := by
  have h_c85_107 := sign_c85_107 f x s v w hf hx hs hv hw
  dsimp only [c97_107]
  positivity


theorem sign_c97_108 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_108 f x s v w := by
  have h_c85_108 := sign_c85_108 f x s v w hf hx hs hv hw
  dsimp only [c97_108]
  positivity


theorem sign_c97_109 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_109 f x s v w := by
  have h_c85_109 := sign_c85_109 f x s v w hf hx hs hv hw
  dsimp only [c97_109]
  positivity


theorem sign_c97_110 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_110 f x s v w := by
  have h_c85_110 := sign_c85_110 f x s v w hf hx hs hv hw
  dsimp only [c97_110]
  positivity


theorem sign_c97_111 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_111 f x s v w := by
  have h_c85_111 := sign_c85_111 f x s v w hf hx hs hv hw
  dsimp only [c97_111]
  positivity


theorem sign_c97_112 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_112 f x s v w := by
  have h_c85_112 := sign_c85_112 f x s v w hf hx hs hv hw
  dsimp only [c97_112]
  positivity


theorem sign_c97_113 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_113 f x s v w := by
  have h_c85_113 := sign_c85_113 f x s v w hf hx hs hv hw
  dsimp only [c97_113]
  positivity


theorem sign_c97_114 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_114 f x s v w := by
  have h_c85_114 := sign_c85_114 f x s v w hf hx hs hv hw
  dsimp only [c97_114]
  positivity


theorem lowlt_positive (a E f x y z s v w : ℝ) (ha:0<a) (hE:0<E) (hf:0<f) (hx:0<x) (hy:0<y) (hz:0<z) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<n97 a E f x y z s v w := by
  have h_c97_0 := sign_c97_0 f x s v w hf hx hs hv hw
  have h_c97_1 := sign_c97_1 f x s v w hf hx hs hv hw
  have h_c97_2 := sign_c97_2 f x s v w hf hx hs hv hw
  have h_c97_3 := sign_c97_3 f x s v w hf hx hs hv hw
  have h_c97_4 := sign_c97_4 f x s v w hf hx hs hv hw
  have h_c97_5 := sign_c97_5 f x s v w hf hx hs hv hw
  have h_c97_6 := sign_c97_6 f x s v w hf hx hs hv hw
  have h_c97_7 := sign_c97_7 f x s v w hf hx hs hv hw
  have h_c97_8 := sign_c97_8 f x s v w hf hx hs hv hw
  have h_c97_9 := sign_c97_9 f x s v w hf hx hs hv hw
  have h_c97_10 := sign_c97_10 f x s v w hf hx hs hv hw
  have h_c97_11 := sign_c97_11 f x s v w hf hx hs hv hw
  have h_c97_12 := sign_c97_12 f x s v w hf hx hs hv hw
  have h_c97_13 := sign_c97_13 f x s v w hf hx hs hv hw
  have h_c97_14 := sign_c97_14 f x s v w hf hx hs hv hw
  have h_c97_15 := sign_c97_15 f x s v w hf hx hs hv hw
  have h_c97_16 := sign_c97_16 f x s v w hf hx hs hv hw
  have h_c97_17 := sign_c97_17 f x s v w hf hx hs hv hw
  have h_c97_18 := sign_c97_18 f x s v w hf hx hs hv hw
  have h_c97_19 := sign_c97_19 f x s v w hf hx hs hv hw
  have h_c97_20 := sign_c97_20 f x s v w hf hx hs hv hw
  have h_c97_21 := sign_c97_21 f x s v w hf hx hs hv hw
  have h_c97_22 := sign_c97_22 f x s v w hf hx hs hv hw
  have h_c97_23 := sign_c97_23 f x s v w hf hx hs hv hw
  have h_c97_24 := sign_c97_24 f x s v w hf hx hs hv hw
  have h_c97_25 := sign_c97_25 f x s v w hf hx hs hv hw
  have h_c97_26 := sign_c97_26 f x s v w hf hx hs hv hw
  have h_c97_27 := sign_c97_27 f x s v w hf hx hs hv hw
  have h_c97_28 := sign_c97_28 f x s v w hf hx hs hv hw
  have h_c97_29 := sign_c97_29 f x s v w hf hx hs hv hw
  have h_c97_30 := sign_c97_30 f x s v w hf hx hs hv hw
  have h_c97_31 := sign_c97_31 f x s v w hf hx hs hv hw
  have h_c97_32 := sign_c97_32 f x s v w hf hx hs hv hw
  have h_c97_33 := sign_c97_33 f x s v w hf hx hs hv hw
  have h_c97_34 := sign_c97_34 f x s v w hf hx hs hv hw
  have h_c97_35 := sign_c97_35 f x s v w hf hx hs hv hw
  have h_c97_36 := sign_c97_36 f x s v w hf hx hs hv hw
  have h_c97_37 := sign_c97_37 f x s v w hf hx hs hv hw
  have h_c97_38 := sign_c97_38 f x s v w hf hx hs hv hw
  have h_c97_39 := sign_c97_39 f x s v w hf hx hs hv hw
  have h_c97_40 := sign_c97_40 f x s v w hf hx hs hv hw
  have h_c97_41 := sign_c97_41 f x s v w hf hx hs hv hw
  have h_c97_42 := sign_c97_42 f x s v w hf hx hs hv hw
  have h_c97_43 := sign_c97_43 f x s v w hf hx hs hv hw
  have h_c97_44 := sign_c97_44 f x s v w hf hx hs hv hw
  have h_c97_45 := sign_c97_45 f x s v w hf hx hs hv hw
  have h_c97_46 := sign_c97_46 f x s v w hf hx hs hv hw
  have h_c97_47 := sign_c97_47 f x s v w hf hx hs hv hw
  have h_c97_48 := sign_c97_48 f x s v w hf hx hs hv hw
  have h_c97_49 := sign_c97_49 f x s v w hf hx hs hv hw
  have h_c97_50 := sign_c97_50 f x s v w hf hx hs hv hw
  have h_c97_51 := sign_c97_51 f x s v w hf hx hs hv hw
  have h_c97_52 := sign_c97_52 f x s v w hf hx hs hv hw
  have h_c97_53 := sign_c97_53 f x s v w hf hx hs hv hw
  have h_c97_54 := sign_c97_54 f x s v w hf hx hs hv hw
  have h_c97_55 := sign_c97_55 f x s v w hf hx hs hv hw
  have h_c97_56 := sign_c97_56 f x s v w hf hx hs hv hw
  have h_c97_57 := sign_c97_57 f x s v w hf hx hs hv hw
  have h_c97_58 := sign_c97_58 f x s v w hf hx hs hv hw
  have h_c97_59 := sign_c97_59 f x s v w hf hx hs hv hw
  have h_c97_60 := sign_c97_60 f x s v w hf hx hs hv hw
  have h_c97_61 := sign_c97_61 f x s v w hf hx hs hv hw
  have h_c97_62 := sign_c97_62 f x s v w hf hx hs hv hw
  have h_c97_63 := sign_c97_63 f x s v w hf hx hs hv hw
  have h_c97_64 := sign_c97_64 f x s v w hf hx hs hv hw
  have h_c97_65 := sign_c97_65 f x s v w hf hx hs hv hw
  have h_c97_66 := sign_c97_66 f x s v w hf hx hs hv hw
  have h_c97_67 := sign_c97_67 f x s v w hf hx hs hv hw
  have h_c97_68 := sign_c97_68 f x s v w hf hx hs hv hw
  have h_c97_69 := sign_c97_69 f x s v w hf hx hs hv hw
  have h_c97_70 := sign_c97_70 f x s v w hf hx hs hv hw
  have h_c97_71 := sign_c97_71 f x s v w hf hx hs hv hw
  have h_c97_72 := sign_c97_72 f x s v w hf hx hs hv hw
  have h_c97_73 := sign_c97_73 f x s v w hf hx hs hv hw
  have h_c97_74 := sign_c97_74 f x s v w hf hx hs hv hw
  have h_c97_75 := sign_c97_75 f x s v w hf hx hs hv hw
  have h_c97_76 := sign_c97_76 f x s v w hf hx hs hv hw
  have h_c97_77 := sign_c97_77 f x s v w hf hx hs hv hw
  have h_c97_78 := sign_c97_78 f x s v w hf hx hs hv hw
  have h_c97_79 := sign_c97_79 f x s v w hf hx hs hv hw
  have h_c97_80 := sign_c97_80 f x s v w hf hx hs hv hw
  have h_c97_81 := sign_c97_81 f x s v w hf hx hs hv hw
  have h_c97_82 := sign_c97_82 f x s v w hf hx hs hv hw
  have h_c97_83 := sign_c97_83 f x s v w hf hx hs hv hw
  have h_c97_84 := sign_c97_84 f x s v w hf hx hs hv hw
  have h_c97_85 := sign_c97_85 f x s v w hf hx hs hv hw
  have h_c97_86 := sign_c97_86 f x s v w hf hx hs hv hw
  have h_c97_87 := sign_c97_87 f x s v w hf hx hs hv hw
  have h_c97_88 := sign_c97_88 f x s v w hf hx hs hv hw
  have h_c97_89 := sign_c97_89 f x s v w hf hx hs hv hw
  have h_c97_90 := sign_c97_90 f x s v w hf hx hs hv hw
  have h_c97_91 := sign_c97_91 f x s v w hf hx hs hv hw
  have h_c97_92 := sign_c97_92 f x s v w hf hx hs hv hw
  have h_c97_93 := sign_c97_93 f x s v w hf hx hs hv hw
  have h_c97_94 := sign_c97_94 f x s v w hf hx hs hv hw
  have h_c97_95 := sign_c97_95 f x s v w hf hx hs hv hw
  have h_c97_96 := sign_c97_96 f x s v w hf hx hs hv hw
  have h_c97_97 := sign_c97_97 f x s v w hf hx hs hv hw
  have h_c97_98 := sign_c97_98 f x s v w hf hx hs hv hw
  have h_c97_99 := sign_c97_99 f x s v w hf hx hs hv hw
  have h_c97_100 := sign_c97_100 f x s v w hf hx hs hv hw
  have h_c97_101 := sign_c97_101 f x s v w hf hx hs hv hw
  have h_c97_102 := sign_c97_102 f x s v w hf hx hs hv hw
  have h_c97_103 := sign_c97_103 f x s v w hf hx hs hv hw
  have h_c97_104 := sign_c97_104 f x s v w hf hx hs hv hw
  have h_c97_105 := sign_c97_105 f x s v w hf hx hs hv hw
  have h_c97_106 := sign_c97_106 f x s v w hf hx hs hv hw
  have h_c97_107 := sign_c97_107 f x s v w hf hx hs hv hw
  have h_c97_108 := sign_c97_108 f x s v w hf hx hs hv hw
  have h_c97_109 := sign_c97_109 f x s v w hf hx hs hv hw
  have h_c97_110 := sign_c97_110 f x s v w hf hx hs hv hw
  have h_c97_111 := sign_c97_111 f x s v w hf hx hs hv hw
  have h_c97_112 := sign_c97_112 f x s v w hf hx hs hv hw
  have h_c97_113 := sign_c97_113 f x s v w hf hx hs hv hw
  have h_c97_114 := sign_c97_114 f x s v w hf hx hs hv hw
  rw [n97_eq]
  unfold p97
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns
