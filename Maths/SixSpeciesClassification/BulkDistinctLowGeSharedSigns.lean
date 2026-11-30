import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientComposition7

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation0

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation1

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation2

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation3

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation4

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation5

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation6

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation7

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation8

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation9

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation10

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation11

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation12

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation13

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation14

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation15

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation16

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation17

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation18

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation19

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation20

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation21

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation22

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation23

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation24

import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSignsCancellation25

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c0_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c0_0 f l x s v := by
  dsimp only [c0_0]
  positivity


theorem sign_c1_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c1_0 f l x s v := by
  dsimp only [c1_0]
  positivity


theorem sign_b2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<b2 f l x s v := by
  dsimp only [b2]
  positivity


theorem sign_b3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<b3 f l x s v := by
  dsimp only [b3]
  positivity


theorem sign_b4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<b4 f l x s v := by
  dsimp only [b4]
  positivity


theorem sign_c5_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c5_0 f l x s v := by
  dsimp only [c5_0]
  positivity


theorem sign_c6_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c6_0 f l x s v := by
  dsimp only [c6_0]
  positivity


theorem sign_b7 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0≤b7 f l x s v := by
  dsimp only [b7]
  positivity


theorem sign_b8 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0≤b8 f l x s v := by
  dsimp only [b8]
  positivity


theorem sign_b9 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<b9 f l x s v := by
  dsimp only [b9]
  positivity


theorem sign_c10_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c10_0 f l x s v := by
  have h_b9 := sign_b9 f l x s v hf hl hx hs hv
  dsimp only [c10_0]
  positivity


theorem sign_c10_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c10_1 f l x s v := by
  have h_c1_0 := sign_c1_0 f l x s v hf hl hx hs hv
  dsimp only [c10_1]
  positivity


theorem sign_b11 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<b11 f l x s v := by
  have h_b2 := sign_b2 f l x s v hf hl hx hs hv
  have h_b9 := sign_b9 f l x s v hf hl hx hs hv
  dsimp only [b11]
  positivity


theorem sign_b12 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<b12 f l x s v := by
  have h_b4 := sign_b4 f l x s v hf hl hx hs hv
  have h_b9 := sign_b9 f l x s v hf hl hx hs hv
  dsimp only [b12]
  positivity


theorem sign_c13_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c13_0 f l x s v := by
  have h_b12 := sign_b12 f l x s v hf hl hx hs hv
  dsimp only [c13_0]
  positivity


theorem sign_c13_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c13_1 f l x s v := by
  have h_c5_0 := sign_c5_0 f l x s v hf hl hx hs hv
  dsimp only [c13_1]
  positivity


theorem sign_b14 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<b14 f l x s v := by
  have h_b7 := sign_b7 f l x s v hf hl hx hs hv
  have h_b9 := sign_b9 f l x s v hf hl hx hs hv
  dsimp only [b14]
  positivity


theorem sign_b15 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0≤b15 f l x s v := by
  have h_b3 := sign_b3 f l x s v hf hl hx hs hv
  have h_b8 := sign_b8 f l x s v hf hl hx hs hv
  dsimp only [b15]
  positivity


theorem sign_b16 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<b16 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_b15 := sign_b15 f l x s v hf hl hx hs hv
  dsimp only [b16]
  positivity


theorem sign_c17_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c17_0 f l x s v := by
  have h_b2 := sign_b2 f l x s v hf hl hx hs hv
  have h_c5_0 := sign_c5_0 f l x s v hf hl hx hs hv
  dsimp only [c17_0]
  positivity


theorem sign_c18_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0≤c18_0 f l x s v := by
  have h_b8 := sign_b8 f l x s v hf hl hx hs hv
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  dsimp only [c18_0]
  positivity


theorem sign_c18_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0≤c18_1 f l x s v := by
  have h_b8 := sign_b8 f l x s v hf hl hx hs hv
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  dsimp only [c18_1]
  positivity


theorem sign_c19_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0≤c19_0 f l x s v := by
  have h_c18_0 := sign_c18_0 f l x s v hf hl hx hs hv
  dsimp only [c19_0]
  positivity


theorem sign_c19_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c19_1 f l x s v := by
  have h_c17_0 := sign_c17_0 f l x s v hf hl hx hs hv
  have h_c18_1 := sign_c18_1 f l x s v hf hl hx hs hv
  dsimp only [c19_1]
  positivity


theorem sign_c20_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0≤c20_0 f l x s v := by
  have h_b7 := sign_b7 f l x s v hf hl hx hs hv
  dsimp only [c20_0]
  positivity


theorem sign_c20_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c20_1 f l x s v := by
  have h_c0_0 := sign_c0_0 f l x s v hf hl hx hs hv
  dsimp only [c20_1]
  positivity


theorem sign_c21_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0≤c21_0 f l x s v := by
  have h_b16 := sign_b16 f l x s v hf hl hx hs hv
  have h_c20_0 := sign_c20_0 f l x s v hf hl hx hs hv
  dsimp only [c21_0]
  positivity


theorem sign_c21_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c21_1 f l x s v := by
  have h_b16 := sign_b16 f l x s v hf hl hx hs hv
  have h_c20_1 := sign_c20_1 f l x s v hf hl hx hs hv
  dsimp only [c21_1]
  positivity


theorem sign_b22 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<b22 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_b3 := sign_b3 f l x s v hf hl hx hs hv
  dsimp only [b22]
  positivity


theorem sign_b23 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<b23 f l x s v := by
  have h_b14 := sign_b14 f l x s v hf hl hx hs hv
  have h_b22 := sign_b22 f l x s v hf hl hx hs hv
  dsimp only [b23]
  positivity


theorem sign_c24_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c24_0 f l x s v := by
  have h_b23 := sign_b23 f l x s v hf hl hx hs hv
  have h_c21_0 := sign_c21_0 f l x s v hf hl hx hs hv
  dsimp only [c24_0]
  positivity


theorem sign_c24_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c24_1 f l x s v := by
  have h_c21_1 := sign_c21_1 f l x s v hf hl hx hs hv
  dsimp only [c24_1]
  positivity


theorem sign_c25_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c25_0 f l x s v := by
  have h_c10_0 := sign_c10_0 f l x s v hf hl hx hs hv
  have h_c24_0 := sign_c24_0 f l x s v hf hl hx hs hv
  dsimp only [c25_0]
  positivity


theorem sign_c25_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c25_1 f l x s v := by
  have h_c10_1 := sign_c10_1 f l x s v hf hl hx hs hv
  have h_c24_0 := sign_c24_0 f l x s v hf hl hx hs hv
  dsimp only [c25_1]
  positivity


theorem sign_c25_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c25_2 f l x s v := by
  have h_c10_0 := sign_c10_0 f l x s v hf hl hx hs hv
  have h_c24_1 := sign_c24_1 f l x s v hf hl hx hs hv
  dsimp only [c25_2]
  positivity


theorem sign_c25_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c25_3 f l x s v := by
  have h_c10_1 := sign_c10_1 f l x s v hf hl hx hs hv
  have h_c24_1 := sign_c24_1 f l x s v hf hl hx hs hv
  dsimp only [c25_3]
  positivity


theorem sign_c26_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c26_0 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_c6_0 := sign_c6_0 f l x s v hf hl hx hs hv
  dsimp only [c26_0]
  positivity


theorem sign_c27_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c27_0 f l x s v := by
  have h_b14 := sign_b14 f l x s v hf hl hx hs hv
  have h_c26_0 := sign_c26_0 f l x s v hf hl hx hs hv
  dsimp only [c27_0]
  positivity


theorem sign_c28_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c28_0 f l x s v := by
  have h_c25_0 := sign_c25_0 f l x s v hf hl hx hs hv
  dsimp only [c28_0]
  positivity


theorem sign_c28_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c28_1 f l x s v := by
  have h_c25_1 := sign_c25_1 f l x s v hf hl hx hs hv
  dsimp only [c28_1]
  positivity


theorem sign_c28_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c28_2 f l x s v := by
  have h_c27_0 := sign_c27_0 f l x s v hf hl hx hs hv
  dsimp only [c28_2]
  positivity


theorem sign_c28_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c28_3 f l x s v := by
  have h_c25_2 := sign_c25_2 f l x s v hf hl hx hs hv
  dsimp only [c28_3]
  positivity


theorem sign_c28_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c28_4 f l x s v := by
  have h_c25_3 := sign_c25_3 f l x s v hf hl hx hs hv
  dsimp only [c28_4]
  positivity


theorem sign_c29_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c29_0 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c28_0 := sign_c28_0 f l x s v hf hl hx hs hv
  dsimp only [c29_0]
  positivity


theorem sign_c29_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c29_1 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c28_0 := sign_c28_0 f l x s v hf hl hx hs hv
  dsimp only [c29_1]
  positivity


theorem sign_c29_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c29_2 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c28_1 := sign_c28_1 f l x s v hf hl hx hs hv
  dsimp only [c29_2]
  positivity


theorem sign_c29_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c29_3 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c28_1 := sign_c28_1 f l x s v hf hl hx hs hv
  dsimp only [c29_3]
  positivity


theorem sign_c29_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c29_4 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c28_2 := sign_c28_2 f l x s v hf hl hx hs hv
  dsimp only [c29_4]
  positivity


theorem sign_c29_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c29_5 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c28_2 := sign_c28_2 f l x s v hf hl hx hs hv
  dsimp only [c29_5]
  positivity


theorem sign_c29_6 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c29_6 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c28_3 := sign_c28_3 f l x s v hf hl hx hs hv
  dsimp only [c29_6]
  positivity


theorem sign_c29_7 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c29_7 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c28_3 := sign_c28_3 f l x s v hf hl hx hs hv
  dsimp only [c29_7]
  positivity


theorem sign_c29_8 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c29_8 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c28_4 := sign_c28_4 f l x s v hf hl hx hs hv
  dsimp only [c29_8]
  positivity


theorem sign_c29_9 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c29_9 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c28_4 := sign_c28_4 f l x s v hf hl hx hs hv
  dsimp only [c29_9]
  positivity


theorem sign_c32_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c32_1 f l x s v := by
  have h_c29_1 := sign_c29_1 f l x s v hf hl hx hs hv
  dsimp only [c32_1]
  positivity


theorem sign_c32_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c32_2 f l x s v := by
  have h_c29_2 := sign_c29_2 f l x s v hf hl hx hs hv
  dsimp only [c32_2]
  positivity


theorem sign_c32_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c32_3 f l x s v := by
  have h_c29_3 := sign_c29_3 f l x s v hf hl hx hs hv
  dsimp only [c32_3]
  positivity


theorem sign_c32_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c32_4 f l x s v := by
  have h_c29_4 := sign_c29_4 f l x s v hf hl hx hs hv
  dsimp only [c32_4]
  positivity


theorem sign_c32_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c32_5 f l x s v := by
  have h_c29_5 := sign_c29_5 f l x s v hf hl hx hs hv
  dsimp only [c32_5]
  positivity


theorem sign_c32_6 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c32_6 f l x s v := by
  have h_c29_6 := sign_c29_6 f l x s v hf hl hx hs hv
  dsimp only [c32_6]
  positivity


theorem sign_c32_7 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c32_7 f l x s v := by
  have h_c29_7 := sign_c29_7 f l x s v hf hl hx hs hv
  dsimp only [c32_7]
  positivity


theorem sign_c32_8 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c32_8 f l x s v := by
  have h_c29_8 := sign_c29_8 f l x s v hf hl hx hs hv
  dsimp only [c32_8]
  positivity


theorem sign_c32_9 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c32_9 f l x s v := by
  have h_c29_9 := sign_c29_9 f l x s v hf hl hx hs hv
  dsimp only [c32_9]
  positivity


theorem sign_c33_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c33_0 f l x s v := by
  have h_b12 := sign_b12 f l x s v hf hl hx hs hv
  have h_c10_0 := sign_c10_0 f l x s v hf hl hx hs hv
  dsimp only [c33_0]
  positivity


theorem sign_c33_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c33_1 f l x s v := by
  have h_b12 := sign_b12 f l x s v hf hl hx hs hv
  have h_c10_1 := sign_c10_1 f l x s v hf hl hx hs hv
  dsimp only [c33_1]
  positivity


theorem sign_c34_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c34_0 f l x s v := by
  have h_c24_0 := sign_c24_0 f l x s v hf hl hx hs hv
  have h_c33_0 := sign_c33_0 f l x s v hf hl hx hs hv
  dsimp only [c34_0]
  positivity


theorem sign_c34_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c34_1 f l x s v := by
  have h_c24_0 := sign_c24_0 f l x s v hf hl hx hs hv
  have h_c33_1 := sign_c33_1 f l x s v hf hl hx hs hv
  dsimp only [c34_1]
  positivity


theorem sign_c34_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c34_2 f l x s v := by
  have h_c24_1 := sign_c24_1 f l x s v hf hl hx hs hv
  have h_c33_0 := sign_c33_0 f l x s v hf hl hx hs hv
  dsimp only [c34_2]
  positivity


theorem sign_c34_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c34_3 f l x s v := by
  have h_c24_1 := sign_c24_1 f l x s v hf hl hx hs hv
  have h_c33_1 := sign_c33_1 f l x s v hf hl hx hs hv
  dsimp only [c34_3]
  positivity


theorem sign_c35_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c35_0 f l x s v := by
  have h_b4 := sign_b4 f l x s v hf hl hx hs hv
  have h_c6_0 := sign_c6_0 f l x s v hf hl hx hs hv
  dsimp only [c35_0]
  positivity


theorem sign_c36_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c36_0 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_c35_0 := sign_c35_0 f l x s v hf hl hx hs hv
  dsimp only [c36_0]
  positivity


theorem sign_c37_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c37_0 f l x s v := by
  have h_b14 := sign_b14 f l x s v hf hl hx hs hv
  have h_c36_0 := sign_c36_0 f l x s v hf hl hx hs hv
  dsimp only [c37_0]
  positivity


theorem sign_c38_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c38_0 f l x s v := by
  have h_c34_0 := sign_c34_0 f l x s v hf hl hx hs hv
  dsimp only [c38_0]
  positivity


theorem sign_c38_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c38_1 f l x s v := by
  have h_c34_1 := sign_c34_1 f l x s v hf hl hx hs hv
  dsimp only [c38_1]
  positivity


theorem sign_c38_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c38_2 f l x s v := by
  have h_c37_0 := sign_c37_0 f l x s v hf hl hx hs hv
  dsimp only [c38_2]
  positivity


theorem sign_c38_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c38_3 f l x s v := by
  have h_c34_2 := sign_c34_2 f l x s v hf hl hx hs hv
  dsimp only [c38_3]
  positivity


theorem sign_c38_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c38_4 f l x s v := by
  have h_c34_3 := sign_c34_3 f l x s v hf hl hx hs hv
  dsimp only [c38_4]
  positivity


theorem sign_c39_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c39_0 f l x s v := by
  have h_b2 := sign_b2 f l x s v hf hl hx hs hv
  have h_c38_0 := sign_c38_0 f l x s v hf hl hx hs hv
  dsimp only [c39_0]
  positivity


theorem sign_c39_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c39_1 f l x s v := by
  have h_b2 := sign_b2 f l x s v hf hl hx hs hv
  have h_c38_1 := sign_c38_1 f l x s v hf hl hx hs hv
  dsimp only [c39_1]
  positivity


theorem sign_c39_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c39_2 f l x s v := by
  have h_b2 := sign_b2 f l x s v hf hl hx hs hv
  have h_c38_2 := sign_c38_2 f l x s v hf hl hx hs hv
  dsimp only [c39_2]
  positivity


theorem sign_c39_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c39_3 f l x s v := by
  have h_b2 := sign_b2 f l x s v hf hl hx hs hv
  have h_c38_3 := sign_c38_3 f l x s v hf hl hx hs hv
  dsimp only [c39_3]
  positivity


theorem sign_c39_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c39_4 f l x s v := by
  have h_b2 := sign_b2 f l x s v hf hl hx hs hv
  have h_c38_4 := sign_c38_4 f l x s v hf hl hx hs hv
  dsimp only [c39_4]
  positivity


theorem sign_c40_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c40_0 f l x s v := by
  have h_c29_0 := sign_c29_0 f l x s v hf hl hx hs hv
  have h_c39_0 := sign_c39_0 f l x s v hf hl hx hs hv
  dsimp only [c40_0]
  positivity


theorem sign_c40_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c40_1 f l x s v := by
  have h_c29_1 := sign_c29_1 f l x s v hf hl hx hs hv
  dsimp only [c40_1]
  positivity


theorem sign_c40_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c40_2 f l x s v := by
  have h_c29_2 := sign_c29_2 f l x s v hf hl hx hs hv
  have h_c39_1 := sign_c39_1 f l x s v hf hl hx hs hv
  dsimp only [c40_2]
  positivity


theorem sign_c40_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c40_3 f l x s v := by
  have h_c29_3 := sign_c29_3 f l x s v hf hl hx hs hv
  dsimp only [c40_3]
  positivity


theorem sign_c40_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c40_4 f l x s v := by
  have h_c29_4 := sign_c29_4 f l x s v hf hl hx hs hv
  have h_c39_2 := sign_c39_2 f l x s v hf hl hx hs hv
  dsimp only [c40_4]
  positivity


theorem sign_c40_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c40_5 f l x s v := by
  have h_c29_5 := sign_c29_5 f l x s v hf hl hx hs hv
  dsimp only [c40_5]
  positivity


theorem sign_c40_6 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c40_6 f l x s v := by
  have h_c29_6 := sign_c29_6 f l x s v hf hl hx hs hv
  have h_c39_3 := sign_c39_3 f l x s v hf hl hx hs hv
  dsimp only [c40_6]
  positivity


theorem sign_c40_7 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c40_7 f l x s v := by
  have h_c29_7 := sign_c29_7 f l x s v hf hl hx hs hv
  dsimp only [c40_7]
  positivity


theorem sign_c40_8 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c40_8 f l x s v := by
  have h_c29_8 := sign_c29_8 f l x s v hf hl hx hs hv
  have h_c39_4 := sign_c39_4 f l x s v hf hl hx hs hv
  dsimp only [c40_8]
  positivity


theorem sign_c40_9 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c40_9 f l x s v := by
  have h_c29_9 := sign_c29_9 f l x s v hf hl hx hs hv
  dsimp only [c40_9]
  positivity


theorem sign_c41_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_0 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c40_0 := sign_c40_0 f l x s v hf hl hx hs hv
  dsimp only [c41_0]
  positivity


theorem sign_c41_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_1 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c40_0 := sign_c40_0 f l x s v hf hl hx hs hv
  have h_c40_1 := sign_c40_1 f l x s v hf hl hx hs hv
  dsimp only [c41_1]
  positivity


theorem sign_c41_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_2 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c40_1 := sign_c40_1 f l x s v hf hl hx hs hv
  dsimp only [c41_2]
  positivity


theorem sign_c41_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_3 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c40_2 := sign_c40_2 f l x s v hf hl hx hs hv
  dsimp only [c41_3]
  positivity


theorem sign_c41_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_4 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c40_2 := sign_c40_2 f l x s v hf hl hx hs hv
  have h_c40_3 := sign_c40_3 f l x s v hf hl hx hs hv
  dsimp only [c41_4]
  positivity


theorem sign_c41_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_5 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c40_3 := sign_c40_3 f l x s v hf hl hx hs hv
  dsimp only [c41_5]
  positivity


theorem sign_c41_6 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_6 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c40_4 := sign_c40_4 f l x s v hf hl hx hs hv
  dsimp only [c41_6]
  positivity


theorem sign_c41_7 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_7 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c40_4 := sign_c40_4 f l x s v hf hl hx hs hv
  have h_c40_5 := sign_c40_5 f l x s v hf hl hx hs hv
  dsimp only [c41_7]
  positivity


theorem sign_c41_8 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_8 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c40_5 := sign_c40_5 f l x s v hf hl hx hs hv
  dsimp only [c41_8]
  positivity


theorem sign_c41_9 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_9 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c40_6 := sign_c40_6 f l x s v hf hl hx hs hv
  dsimp only [c41_9]
  positivity


theorem sign_c41_10 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_10 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c40_6 := sign_c40_6 f l x s v hf hl hx hs hv
  have h_c40_7 := sign_c40_7 f l x s v hf hl hx hs hv
  dsimp only [c41_10]
  positivity


theorem sign_c41_11 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_11 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c40_7 := sign_c40_7 f l x s v hf hl hx hs hv
  dsimp only [c41_11]
  positivity


theorem sign_c41_12 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_12 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c40_8 := sign_c40_8 f l x s v hf hl hx hs hv
  dsimp only [c41_12]
  positivity


theorem sign_c41_13 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_13 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c40_8 := sign_c40_8 f l x s v hf hl hx hs hv
  have h_c40_9 := sign_c40_9 f l x s v hf hl hx hs hv
  dsimp only [c41_13]
  positivity


theorem sign_c41_14 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c41_14 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c40_9 := sign_c40_9 f l x s v hf hl hx hs hv
  dsimp only [c41_14]
  positivity


theorem sign_c42_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0≤c42_0 f l x s v := by
  have h_c19_0 := sign_c19_0 f l x s v hf hl hx hs hv
  have h_c24_0 := sign_c24_0 f l x s v hf hl hx hs hv
  dsimp only [c42_0]
  positivity


theorem sign_c42_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c42_1 f l x s v := by
  have h_c19_1 := sign_c19_1 f l x s v hf hl hx hs hv
  have h_c24_0 := sign_c24_0 f l x s v hf hl hx hs hv
  dsimp only [c42_1]
  positivity


theorem sign_c42_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0≤c42_2 f l x s v := by
  have h_c19_0 := sign_c19_0 f l x s v hf hl hx hs hv
  have h_c24_1 := sign_c24_1 f l x s v hf hl hx hs hv
  dsimp only [c42_2]
  positivity


theorem sign_c42_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c42_3 f l x s v := by
  have h_c19_1 := sign_c19_1 f l x s v hf hl hx hs hv
  have h_c24_1 := sign_c24_1 f l x s v hf hl hx hs hv
  dsimp only [c42_3]
  positivity


theorem sign_c43_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_0 f l x s v := by
  have h_c41_0 := sign_c41_0 f l x s v hf hl hx hs hv
  have h_c42_0 := sign_c42_0 f l x s v hf hl hx hs hv
  dsimp only [c43_0]
  positivity


theorem sign_c43_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_1 f l x s v := by
  have h_c41_1 := sign_c41_1 f l x s v hf hl hx hs hv
  have h_c42_1 := sign_c42_1 f l x s v hf hl hx hs hv
  dsimp only [c43_1]
  positivity


theorem sign_c43_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_2 f l x s v := by
  have h_c41_2 := sign_c41_2 f l x s v hf hl hx hs hv
  dsimp only [c43_2]
  positivity


theorem sign_c43_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_3 f l x s v := by
  have h_c41_3 := sign_c41_3 f l x s v hf hl hx hs hv
  dsimp only [c43_3]
  positivity


theorem sign_c43_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_4 f l x s v := by
  have h_c41_4 := sign_c41_4 f l x s v hf hl hx hs hv
  dsimp only [c43_4]
  positivity


theorem sign_c43_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_5 f l x s v := by
  have h_c41_5 := sign_c41_5 f l x s v hf hl hx hs hv
  dsimp only [c43_5]
  positivity


theorem sign_c43_6 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_6 f l x s v := by
  have h_c41_6 := sign_c41_6 f l x s v hf hl hx hs hv
  dsimp only [c43_6]
  positivity


theorem sign_c43_7 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_7 f l x s v := by
  have h_c41_7 := sign_c41_7 f l x s v hf hl hx hs hv
  dsimp only [c43_7]
  positivity


theorem sign_c43_8 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_8 f l x s v := by
  have h_c41_8 := sign_c41_8 f l x s v hf hl hx hs hv
  dsimp only [c43_8]
  positivity


theorem sign_c43_9 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_9 f l x s v := by
  have h_c41_9 := sign_c41_9 f l x s v hf hl hx hs hv
  have h_c42_2 := sign_c42_2 f l x s v hf hl hx hs hv
  dsimp only [c43_9]
  positivity


theorem sign_c43_10 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_10 f l x s v := by
  have h_c41_10 := sign_c41_10 f l x s v hf hl hx hs hv
  have h_c42_3 := sign_c42_3 f l x s v hf hl hx hs hv
  dsimp only [c43_10]
  positivity


theorem sign_c43_11 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_11 f l x s v := by
  have h_c41_11 := sign_c41_11 f l x s v hf hl hx hs hv
  dsimp only [c43_11]
  positivity


theorem sign_c43_12 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_12 f l x s v := by
  have h_c41_12 := sign_c41_12 f l x s v hf hl hx hs hv
  dsimp only [c43_12]
  positivity


theorem sign_c43_13 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_13 f l x s v := by
  have h_c41_13 := sign_c41_13 f l x s v hf hl hx hs hv
  dsimp only [c43_13]
  positivity


theorem sign_c43_14 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c43_14 f l x s v := by
  have h_c41_14 := sign_c41_14 f l x s v hf hl hx hs hv
  dsimp only [c43_14]
  positivity


theorem sign_c44_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c44_0 f l x s v := by
  have h_b3 := sign_b3 f l x s v hf hl hx hs hv
  have h_c10_0 := sign_c10_0 f l x s v hf hl hx hs hv
  dsimp only [c44_0]
  positivity


theorem sign_c44_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c44_1 f l x s v := by
  have h_b3 := sign_b3 f l x s v hf hl hx hs hv
  have h_c10_1 := sign_c10_1 f l x s v hf hl hx hs hv
  dsimp only [c44_1]
  positivity


theorem sign_c45_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c45_0 f l x s v := by
  have h_b2 := sign_b2 f l x s v hf hl hx hs hv
  have h_c44_0 := sign_c44_0 f l x s v hf hl hx hs hv
  dsimp only [c45_0]
  positivity


theorem sign_c45_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c45_1 f l x s v := by
  have h_b2 := sign_b2 f l x s v hf hl hx hs hv
  have h_c44_1 := sign_c44_1 f l x s v hf hl hx hs hv
  dsimp only [c45_1]
  positivity


theorem sign_c46_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c46_0 f l x s v := by
  have h_b9 := sign_b9 f l x s v hf hl hx hs hv
  have h_c45_0 := sign_c45_0 f l x s v hf hl hx hs hv
  dsimp only [c46_0]
  positivity


theorem sign_c46_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c46_1 f l x s v := by
  have h_c45_1 := sign_c45_1 f l x s v hf hl hx hs hv
  dsimp only [c46_1]
  positivity


theorem sign_c47_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c47_0 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c46_0 := sign_c46_0 f l x s v hf hl hx hs hv
  dsimp only [c47_0]
  positivity


theorem sign_c47_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c47_1 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c46_0 := sign_c46_0 f l x s v hf hl hx hs hv
  dsimp only [c47_1]
  positivity


theorem sign_c47_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c47_2 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c46_1 := sign_c46_1 f l x s v hf hl hx hs hv
  dsimp only [c47_2]
  positivity


theorem sign_c47_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c47_3 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c46_1 := sign_c46_1 f l x s v hf hl hx hs hv
  dsimp only [c47_3]
  positivity


theorem sign_c48_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0≤c48_0 f l x s v := by
  have h_b3 := sign_b3 f l x s v hf hl hx hs hv
  have h_c19_0 := sign_c19_0 f l x s v hf hl hx hs hv
  dsimp only [c48_0]
  positivity


theorem sign_c48_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c48_1 f l x s v := by
  have h_b3 := sign_b3 f l x s v hf hl hx hs hv
  have h_c19_1 := sign_c19_1 f l x s v hf hl hx hs hv
  dsimp only [c48_1]
  positivity


theorem sign_c49_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c49_0 f l x s v := by
  have h_c47_0 := sign_c47_0 f l x s v hf hl hx hs hv
  have h_c48_0 := sign_c48_0 f l x s v hf hl hx hs hv
  dsimp only [c49_0]
  positivity


theorem sign_c49_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c49_1 f l x s v := by
  have h_c47_1 := sign_c47_1 f l x s v hf hl hx hs hv
  have h_c48_1 := sign_c48_1 f l x s v hf hl hx hs hv
  dsimp only [c49_1]
  positivity


theorem sign_c49_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c49_2 f l x s v := by
  have h_c47_2 := sign_c47_2 f l x s v hf hl hx hs hv
  dsimp only [c49_2]
  positivity


theorem sign_c49_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c49_3 f l x s v := by
  have h_c47_3 := sign_c47_3 f l x s v hf hl hx hs hv
  dsimp only [c49_3]
  positivity


theorem sign_b64 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<b64 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_b4 := sign_b4 f l x s v hf hl hx hs hv
  dsimp only [b64]
  positivity


theorem sign_c65_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c65_0 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  dsimp only [c65_0]
  positivity


theorem sign_c65_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c65_1 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  dsimp only [c65_1]
  positivity


theorem sign_c66_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c66_0 f l x s v := by
  have h_c48_0 := sign_c48_0 f l x s v hf hl hx hs hv
  have h_c65_0 := sign_c65_0 f l x s v hf hl hx hs hv
  dsimp only [c66_0]
  positivity


theorem sign_c66_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c66_1 f l x s v := by
  have h_c48_1 := sign_c48_1 f l x s v hf hl hx hs hv
  have h_c65_1 := sign_c65_1 f l x s v hf hl hx hs hv
  dsimp only [c66_1]
  positivity


theorem sign_c67_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c67_0 f l x s v := by
  have h_b64 := sign_b64 f l x s v hf hl hx hs hv
  have h_c66_0 := sign_c66_0 f l x s v hf hl hx hs hv
  dsimp only [c67_0]
  positivity


theorem sign_c67_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c67_1 f l x s v := by
  have h_b64 := sign_b64 f l x s v hf hl hx hs hv
  have h_c66_1 := sign_c66_1 f l x s v hf hl hx hs hv
  dsimp only [c67_1]
  positivity


theorem sign_c68_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c68_0 f l x s v := by
  have h_b16 := sign_b16 f l x s v hf hl hx hs hv
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  dsimp only [c68_0]
  positivity


theorem sign_c68_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c68_1 f l x s v := by
  have h_b16 := sign_b16 f l x s v hf hl hx hs hv
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  dsimp only [c68_1]
  positivity


theorem sign_c69_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c69_0 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_c10_0 := sign_c10_0 f l x s v hf hl hx hs hv
  dsimp only [c69_0]
  positivity


theorem sign_c69_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c69_1 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_c10_1 := sign_c10_1 f l x s v hf hl hx hs hv
  dsimp only [c69_1]
  positivity


theorem sign_c70_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c70_0 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c69_0 := sign_c69_0 f l x s v hf hl hx hs hv
  dsimp only [c70_0]
  positivity


theorem sign_c70_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c70_1 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c69_0 := sign_c69_0 f l x s v hf hl hx hs hv
  dsimp only [c70_1]
  positivity


theorem sign_c70_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c70_2 f l x s v := by
  have h_c13_0 := sign_c13_0 f l x s v hf hl hx hs hv
  have h_c69_1 := sign_c69_1 f l x s v hf hl hx hs hv
  dsimp only [c70_2]
  positivity


theorem sign_c70_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c70_3 f l x s v := by
  have h_c13_1 := sign_c13_1 f l x s v hf hl hx hs hv
  have h_c69_1 := sign_c69_1 f l x s v hf hl hx hs hv
  dsimp only [c70_3]
  positivity


theorem sign_c71_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c71_0 f l x s v := by
  have h_c19_0 := sign_c19_0 f l x s v hf hl hx hs hv
  have h_c70_0 := sign_c70_0 f l x s v hf hl hx hs hv
  dsimp only [c71_0]
  positivity


theorem sign_c71_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c71_1 f l x s v := by
  have h_c19_1 := sign_c19_1 f l x s v hf hl hx hs hv
  have h_c70_1 := sign_c70_1 f l x s v hf hl hx hs hv
  dsimp only [c71_1]
  positivity


theorem sign_c71_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c71_2 f l x s v := by
  have h_c70_2 := sign_c70_2 f l x s v hf hl hx hs hv
  dsimp only [c71_2]
  positivity


theorem sign_c71_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c71_3 f l x s v := by
  have h_c70_3 := sign_c70_3 f l x s v hf hl hx hs hv
  dsimp only [c71_3]
  positivity


theorem sign_c72_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c72_0 f l x s v := by
  have h_c68_0 := sign_c68_0 f l x s v hf hl hx hs hv
  have h_c71_0 := sign_c71_0 f l x s v hf hl hx hs hv
  dsimp only [c72_0]
  positivity


theorem sign_c72_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c72_1 f l x s v := by
  have h_c68_0 := sign_c68_0 f l x s v hf hl hx hs hv
  have h_c68_1 := sign_c68_1 f l x s v hf hl hx hs hv
  have h_c71_0 := sign_c71_0 f l x s v hf hl hx hs hv
  have h_c71_1 := sign_c71_1 f l x s v hf hl hx hs hv
  dsimp only [c72_1]
  positivity


theorem sign_c72_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c72_2 f l x s v := by
  have h_c68_1 := sign_c68_1 f l x s v hf hl hx hs hv
  have h_c71_1 := sign_c71_1 f l x s v hf hl hx hs hv
  dsimp only [c72_2]
  positivity


theorem sign_c72_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c72_3 f l x s v := by
  have h_c68_0 := sign_c68_0 f l x s v hf hl hx hs hv
  have h_c71_2 := sign_c71_2 f l x s v hf hl hx hs hv
  dsimp only [c72_3]
  positivity


theorem sign_c72_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c72_4 f l x s v := by
  have h_c68_0 := sign_c68_0 f l x s v hf hl hx hs hv
  have h_c68_1 := sign_c68_1 f l x s v hf hl hx hs hv
  have h_c71_2 := sign_c71_2 f l x s v hf hl hx hs hv
  have h_c71_3 := sign_c71_3 f l x s v hf hl hx hs hv
  dsimp only [c72_4]
  positivity


theorem sign_c72_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c72_5 f l x s v := by
  have h_c68_1 := sign_c68_1 f l x s v hf hl hx hs hv
  have h_c71_3 := sign_c71_3 f l x s v hf hl hx hs hv
  dsimp only [c72_5]
  positivity


theorem sign_c73_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c73_0 f l x s v := by
  have h_c67_0 := sign_c67_0 f l x s v hf hl hx hs hv
  have h_c72_0 := sign_c72_0 f l x s v hf hl hx hs hv
  dsimp only [c73_0]
  positivity


theorem sign_c73_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c73_1 f l x s v := by
  have h_c67_1 := sign_c67_1 f l x s v hf hl hx hs hv
  have h_c72_1 := sign_c72_1 f l x s v hf hl hx hs hv
  dsimp only [c73_1]
  positivity


theorem sign_c73_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c73_2 f l x s v := by
  have h_c72_2 := sign_c72_2 f l x s v hf hl hx hs hv
  dsimp only [c73_2]
  positivity


theorem sign_c73_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c73_3 f l x s v := by
  have h_c72_3 := sign_c72_3 f l x s v hf hl hx hs hv
  dsimp only [c73_3]
  positivity


theorem sign_c73_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c73_4 f l x s v := by
  have h_c72_4 := sign_c72_4 f l x s v hf hl hx hs hv
  dsimp only [c73_4]
  positivity


theorem sign_c73_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c73_5 f l x s v := by
  have h_c72_5 := sign_c72_5 f l x s v hf hl hx hs hv
  dsimp only [c73_5]
  positivity


theorem sign_c74_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c74_0 f l x s v := by
  have h_c49_0 := sign_c49_0 f l x s v hf hl hx hs hv
  have h_c5_0 := sign_c5_0 f l x s v hf hl hx hs hv
  dsimp only [c74_0]
  positivity


theorem sign_c74_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c74_1 f l x s v := by
  have h_c49_1 := sign_c49_1 f l x s v hf hl hx hs hv
  have h_c5_0 := sign_c5_0 f l x s v hf hl hx hs hv
  dsimp only [c74_1]
  positivity


theorem sign_c74_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c74_2 f l x s v := by
  have h_c49_2 := sign_c49_2 f l x s v hf hl hx hs hv
  have h_c5_0 := sign_c5_0 f l x s v hf hl hx hs hv
  dsimp only [c74_2]
  positivity


theorem sign_c74_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c74_3 f l x s v := by
  have h_c49_3 := sign_c49_3 f l x s v hf hl hx hs hv
  have h_c5_0 := sign_c5_0 f l x s v hf hl hx hs hv
  dsimp only [c74_3]
  positivity


theorem sign_c75_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c75_0 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_c74_0 := sign_c74_0 f l x s v hf hl hx hs hv
  dsimp only [c75_0]
  positivity


theorem sign_c75_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c75_1 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_c74_1 := sign_c74_1 f l x s v hf hl hx hs hv
  dsimp only [c75_1]
  positivity


theorem sign_c75_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c75_2 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_c74_2 := sign_c74_2 f l x s v hf hl hx hs hv
  dsimp only [c75_2]
  positivity


theorem sign_c75_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c75_3 f l x s v := by
  have h_b11 := sign_b11 f l x s v hf hl hx hs hv
  have h_c74_3 := sign_c74_3 f l x s v hf hl hx hs hv
  dsimp only [c75_3]
  positivity


theorem sign_c76_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c76_0 f l x s v := by
  have h_c73_0 := sign_c73_0 f l x s v hf hl hx hs hv
  dsimp only [c76_0]
  positivity


theorem sign_c76_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c76_1 f l x s v := by
  have h_c73_1 := sign_c73_1 f l x s v hf hl hx hs hv
  have h_c75_0 := sign_c75_0 f l x s v hf hl hx hs hv
  dsimp only [c76_1]
  positivity


theorem sign_c76_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c76_2 f l x s v := by
  have h_c73_2 := sign_c73_2 f l x s v hf hl hx hs hv
  have h_c75_1 := sign_c75_1 f l x s v hf hl hx hs hv
  dsimp only [c76_2]
  positivity


theorem sign_c76_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c76_3 f l x s v := by
  have h_c73_3 := sign_c73_3 f l x s v hf hl hx hs hv
  dsimp only [c76_3]
  positivity


theorem sign_c76_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c76_4 f l x s v := by
  have h_c73_4 := sign_c73_4 f l x s v hf hl hx hs hv
  have h_c75_2 := sign_c75_2 f l x s v hf hl hx hs hv
  dsimp only [c76_4]
  positivity


theorem sign_c76_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c76_5 f l x s v := by
  have h_c73_5 := sign_c73_5 f l x s v hf hl hx hs hv
  have h_c75_3 := sign_c75_3 f l x s v hf hl hx hs hv
  dsimp only [c76_5]
  positivity


theorem sign_c77_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c77_1 f l x s v := by
  have h_b16 := sign_b16 f l x s v hf hl hx hs hv
  have h_c10_1 := sign_c10_1 f l x s v hf hl hx hs hv
  dsimp only [c77_1]
  positivity


theorem sign_c78_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c78_1 f l x s v := by
  have h_c32_1 := sign_c32_1 f l x s v hf hl hx hs hv
  dsimp only [c78_1]
  positivity


theorem sign_c78_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c78_2 f l x s v := by
  have h_c32_2 := sign_c32_2 f l x s v hf hl hx hs hv
  have h_c77_1 := sign_c77_1 f l x s v hf hl hx hs hv
  dsimp only [c78_2]
  positivity


theorem sign_c78_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c78_3 f l x s v := by
  have h_c32_3 := sign_c32_3 f l x s v hf hl hx hs hv
  dsimp only [c78_3]
  positivity


theorem sign_c78_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c78_4 f l x s v := by
  have h_c32_4 := sign_c32_4 f l x s v hf hl hx hs hv
  dsimp only [c78_4]
  positivity


theorem sign_c78_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c78_5 f l x s v := by
  have h_c32_5 := sign_c32_5 f l x s v hf hl hx hs hv
  dsimp only [c78_5]
  positivity


theorem sign_c78_6 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c78_6 f l x s v := by
  have h_c32_6 := sign_c32_6 f l x s v hf hl hx hs hv
  dsimp only [c78_6]
  positivity


theorem sign_c78_7 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c78_7 f l x s v := by
  have h_c32_7 := sign_c32_7 f l x s v hf hl hx hs hv
  dsimp only [c78_7]
  positivity


theorem sign_c78_8 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c78_8 f l x s v := by
  have h_c32_8 := sign_c32_8 f l x s v hf hl hx hs hv
  dsimp only [c78_8]
  positivity


theorem sign_c78_9 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c78_9 f l x s v := by
  have h_c32_9 := sign_c32_9 f l x s v hf hl hx hs hv
  dsimp only [c78_9]
  positivity


theorem sign_c79_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_0 f l x s v := by
  have h_c43_0 := sign_c43_0 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  dsimp only [c79_0]
  positivity


theorem sign_c79_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_1 f l x s v := by
  have h_c43_0 := sign_c43_0 f l x s v hf hl hx hs hv
  have h_c43_1 := sign_c43_1 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  dsimp only [c79_1]
  positivity


theorem sign_c79_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_2 f l x s v := by
  have h_c43_1 := sign_c43_1 f l x s v hf hl hx hs hv
  have h_c43_2 := sign_c43_2 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  dsimp only [c79_2]
  positivity


theorem sign_c79_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_3 f l x s v := by
  have h_c43_2 := sign_c43_2 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  dsimp only [c79_3]
  positivity


theorem sign_c79_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_4 f l x s v := by
  have h_c43_0 := sign_c43_0 f l x s v hf hl hx hs hv
  have h_c43_3 := sign_c43_3 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  dsimp only [c79_4]
  positivity


theorem sign_c79_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_5 f l x s v := by
  have h_c43_0 := sign_c43_0 f l x s v hf hl hx hs hv
  have h_c43_1 := sign_c43_1 f l x s v hf hl hx hs hv
  have h_c43_3 := sign_c43_3 f l x s v hf hl hx hs hv
  have h_c43_4 := sign_c43_4 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  dsimp only [c79_5]
  positivity


theorem sign_c79_6 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_6 f l x s v := by
  have h_c43_1 := sign_c43_1 f l x s v hf hl hx hs hv
  have h_c43_2 := sign_c43_2 f l x s v hf hl hx hs hv
  have h_c43_4 := sign_c43_4 f l x s v hf hl hx hs hv
  have h_c43_5 := sign_c43_5 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  dsimp only [c79_6]
  positivity


theorem sign_c79_7 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_7 f l x s v := by
  have h_c43_2 := sign_c43_2 f l x s v hf hl hx hs hv
  have h_c43_5 := sign_c43_5 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  dsimp only [c79_7]
  positivity


theorem sign_c79_8 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_8 f l x s v := by
  have h_c43_3 := sign_c43_3 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  dsimp only [c79_8]
  positivity


theorem sign_c79_9 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_9 f l x s v := by
  have h_c43_3 := sign_c43_3 f l x s v hf hl hx hs hv
  have h_c43_4 := sign_c43_4 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  dsimp only [c79_9]
  positivity


theorem sign_c79_10 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_10 f l x s v := by
  have h_c43_4 := sign_c43_4 f l x s v hf hl hx hs hv
  have h_c43_5 := sign_c43_5 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  dsimp only [c79_10]
  positivity


theorem sign_c79_11 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_11 f l x s v := by
  have h_c43_5 := sign_c43_5 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  dsimp only [c79_11]
  positivity


theorem sign_c79_12 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_12 f l x s v := by
  have h_c43_0 := sign_c43_0 f l x s v hf hl hx hs hv
  have h_c43_6 := sign_c43_6 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_4 := sign_c78_4 f l x s v hf hl hx hs hv
  dsimp only [c79_12]
  positivity


theorem sign_c79_13 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_13 f l x s v := by
  have h_c43_0 := sign_c43_0 f l x s v hf hl hx hs hv
  have h_c43_1 := sign_c43_1 f l x s v hf hl hx hs hv
  have h_c43_6 := sign_c43_6 f l x s v hf hl hx hs hv
  have h_c43_7 := sign_c43_7 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_4 := sign_c78_4 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  dsimp only [c79_13]
  positivity


theorem sign_c79_14 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_14 f l x s v := by
  have h_c43_1 := sign_c43_1 f l x s v hf hl hx hs hv
  have h_c43_2 := sign_c43_2 f l x s v hf hl hx hs hv
  have h_c43_7 := sign_c43_7 f l x s v hf hl hx hs hv
  have h_c43_8 := sign_c43_8 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_4 := sign_c78_4 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  dsimp only [c79_14]
  positivity


theorem sign_c79_15 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_15 f l x s v := by
  have h_c43_2 := sign_c43_2 f l x s v hf hl hx hs hv
  have h_c43_8 := sign_c43_8 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  dsimp only [c79_15]
  positivity


theorem sign_c79_18 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_18 f l x s v := by
  have h_c43_4 := sign_c43_4 f l x s v hf hl hx hs hv
  have h_c43_5 := sign_c43_5 f l x s v hf hl hx hs hv
  have h_c43_7 := sign_c43_7 f l x s v hf hl hx hs hv
  have h_c43_8 := sign_c43_8 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  have h_c78_4 := sign_c78_4 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  dsimp only [c79_18]
  positivity


theorem sign_c79_19 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_19 f l x s v := by
  have h_c43_5 := sign_c43_5 f l x s v hf hl hx hs hv
  have h_c43_8 := sign_c43_8 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  dsimp only [c79_19]
  positivity


theorem sign_c79_20 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_20 f l x s v := by
  have h_c43_6 := sign_c43_6 f l x s v hf hl hx hs hv
  have h_c78_4 := sign_c78_4 f l x s v hf hl hx hs hv
  dsimp only [c79_20]
  positivity


theorem sign_c79_21 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_21 f l x s v := by
  have h_c43_6 := sign_c43_6 f l x s v hf hl hx hs hv
  have h_c43_7 := sign_c43_7 f l x s v hf hl hx hs hv
  have h_c78_4 := sign_c78_4 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  dsimp only [c79_21]
  positivity


theorem sign_c79_22 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_22 f l x s v := by
  have h_c43_7 := sign_c43_7 f l x s v hf hl hx hs hv
  have h_c43_8 := sign_c43_8 f l x s v hf hl hx hs hv
  have h_c78_4 := sign_c78_4 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  dsimp only [c79_22]
  positivity


theorem sign_c79_23 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_23 f l x s v := by
  have h_c43_8 := sign_c43_8 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  dsimp only [c79_23]
  positivity


theorem sign_c79_24 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_24 f l x s v := by
  have h_c43_0 := sign_c43_0 f l x s v hf hl hx hs hv
  have h_c43_9 := sign_c43_9 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  dsimp only [c79_24]
  positivity


theorem sign_c79_25 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_25 f l x s v := by
  have h_c43_0 := sign_c43_0 f l x s v hf hl hx hs hv
  have h_c43_1 := sign_c43_1 f l x s v hf hl hx hs hv
  have h_c43_10 := sign_c43_10 f l x s v hf hl hx hs hv
  have h_c43_9 := sign_c43_9 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  dsimp only [c79_25]
  positivity


theorem sign_c79_26 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_26 f l x s v := by
  have h_c43_1 := sign_c43_1 f l x s v hf hl hx hs hv
  have h_c43_10 := sign_c43_10 f l x s v hf hl hx hs hv
  have h_c43_11 := sign_c43_11 f l x s v hf hl hx hs hv
  have h_c43_2 := sign_c43_2 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  dsimp only [c79_26]
  positivity


theorem sign_c79_27 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_27 f l x s v := by
  have h_c43_11 := sign_c43_11 f l x s v hf hl hx hs hv
  have h_c43_2 := sign_c43_2 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  dsimp only [c79_27]
  positivity


theorem sign_c79_28 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_28 f l x s v := by
  have h_c43_0 := sign_c43_0 f l x s v hf hl hx hs hv
  have h_c43_12 := sign_c43_12 f l x s v hf hl hx hs hv
  have h_c43_3 := sign_c43_3 f l x s v hf hl hx hs hv
  have h_c43_9 := sign_c43_9 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  dsimp only [c79_28]
  positivity


theorem sign_c79_29 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_29 f l x s v := by
  have h_c43_0 := sign_c43_0 f l x s v hf hl hx hs hv
  have h_c43_1 := sign_c43_1 f l x s v hf hl hx hs hv
  have h_c43_10 := sign_c43_10 f l x s v hf hl hx hs hv
  have h_c43_12 := sign_c43_12 f l x s v hf hl hx hs hv
  have h_c43_13 := sign_c43_13 f l x s v hf hl hx hs hv
  have h_c43_3 := sign_c43_3 f l x s v hf hl hx hs hv
  have h_c43_4 := sign_c43_4 f l x s v hf hl hx hs hv
  have h_c43_9 := sign_c43_9 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_29]
  positivity


theorem sign_c79_30 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_30 f l x s v := by
  have h_c43_1 := sign_c43_1 f l x s v hf hl hx hs hv
  have h_c43_10 := sign_c43_10 f l x s v hf hl hx hs hv
  have h_c43_11 := sign_c43_11 f l x s v hf hl hx hs hv
  have h_c43_13 := sign_c43_13 f l x s v hf hl hx hs hv
  have h_c43_14 := sign_c43_14 f l x s v hf hl hx hs hv
  have h_c43_2 := sign_c43_2 f l x s v hf hl hx hs hv
  have h_c43_4 := sign_c43_4 f l x s v hf hl hx hs hv
  have h_c43_5 := sign_c43_5 f l x s v hf hl hx hs hv
  have h_c78_0 := sign_c78_0 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_30]
  positivity


theorem sign_c79_31 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_31 f l x s v := by
  have h_c43_11 := sign_c43_11 f l x s v hf hl hx hs hv
  have h_c43_14 := sign_c43_14 f l x s v hf hl hx hs hv
  have h_c43_2 := sign_c43_2 f l x s v hf hl hx hs hv
  have h_c43_5 := sign_c43_5 f l x s v hf hl hx hs hv
  have h_c78_1 := sign_c78_1 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_31]
  positivity


theorem sign_c79_32 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_32 f l x s v := by
  have h_c43_12 := sign_c43_12 f l x s v hf hl hx hs hv
  have h_c43_3 := sign_c43_3 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  dsimp only [c79_32]
  positivity


theorem sign_c79_33 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_33 f l x s v := by
  have h_c43_12 := sign_c43_12 f l x s v hf hl hx hs hv
  have h_c43_13 := sign_c43_13 f l x s v hf hl hx hs hv
  have h_c43_3 := sign_c43_3 f l x s v hf hl hx hs hv
  have h_c43_4 := sign_c43_4 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_33]
  positivity


theorem sign_c79_34 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_34 f l x s v := by
  have h_c43_13 := sign_c43_13 f l x s v hf hl hx hs hv
  have h_c43_14 := sign_c43_14 f l x s v hf hl hx hs hv
  have h_c43_4 := sign_c43_4 f l x s v hf hl hx hs hv
  have h_c43_5 := sign_c43_5 f l x s v hf hl hx hs hv
  have h_c78_2 := sign_c78_2 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_34]
  positivity


theorem sign_c79_35 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_35 f l x s v := by
  have h_c43_14 := sign_c43_14 f l x s v hf hl hx hs hv
  have h_c43_5 := sign_c43_5 f l x s v hf hl hx hs hv
  have h_c78_3 := sign_c78_3 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_35]
  positivity


theorem sign_c79_36 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_36 f l x s v := by
  have h_c43_6 := sign_c43_6 f l x s v hf hl hx hs hv
  have h_c43_9 := sign_c43_9 f l x s v hf hl hx hs hv
  have h_c78_4 := sign_c78_4 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  dsimp only [c79_36]
  positivity


theorem sign_c79_37 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_37 f l x s v := by
  have h_c43_10 := sign_c43_10 f l x s v hf hl hx hs hv
  have h_c43_6 := sign_c43_6 f l x s v hf hl hx hs hv
  have h_c43_7 := sign_c43_7 f l x s v hf hl hx hs hv
  have h_c43_9 := sign_c43_9 f l x s v hf hl hx hs hv
  have h_c78_4 := sign_c78_4 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  dsimp only [c79_37]
  positivity


theorem sign_c79_38 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_38 f l x s v := by
  have h_c43_10 := sign_c43_10 f l x s v hf hl hx hs hv
  have h_c43_11 := sign_c43_11 f l x s v hf hl hx hs hv
  have h_c43_7 := sign_c43_7 f l x s v hf hl hx hs hv
  have h_c43_8 := sign_c43_8 f l x s v hf hl hx hs hv
  have h_c78_4 := sign_c78_4 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  dsimp only [c79_38]
  positivity


theorem sign_c79_39 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_39 f l x s v := by
  have h_c43_11 := sign_c43_11 f l x s v hf hl hx hs hv
  have h_c43_8 := sign_c43_8 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  dsimp only [c79_39]
  positivity


theorem sign_c79_42 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_42 f l x s v := by
  have h_c43_13 := sign_c43_13 f l x s v hf hl hx hs hv
  have h_c43_14 := sign_c43_14 f l x s v hf hl hx hs hv
  have h_c43_7 := sign_c43_7 f l x s v hf hl hx hs hv
  have h_c43_8 := sign_c43_8 f l x s v hf hl hx hs hv
  have h_c78_4 := sign_c78_4 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_42]
  positivity


theorem sign_c79_43 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_43 f l x s v := by
  have h_c43_14 := sign_c43_14 f l x s v hf hl hx hs hv
  have h_c43_8 := sign_c43_8 f l x s v hf hl hx hs hv
  have h_c78_5 := sign_c78_5 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_43]
  positivity


theorem sign_c79_44 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_44 f l x s v := by
  have h_c43_9 := sign_c43_9 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  dsimp only [c79_44]
  positivity


theorem sign_c79_45 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_45 f l x s v := by
  have h_c43_10 := sign_c43_10 f l x s v hf hl hx hs hv
  have h_c43_9 := sign_c43_9 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  dsimp only [c79_45]
  positivity


theorem sign_c79_46 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_46 f l x s v := by
  have h_c43_10 := sign_c43_10 f l x s v hf hl hx hs hv
  have h_c43_11 := sign_c43_11 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  dsimp only [c79_46]
  positivity


theorem sign_c79_47 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_47 f l x s v := by
  have h_c43_11 := sign_c43_11 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  dsimp only [c79_47]
  positivity


theorem sign_c79_48 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_48 f l x s v := by
  have h_c43_12 := sign_c43_12 f l x s v hf hl hx hs hv
  have h_c43_9 := sign_c43_9 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  dsimp only [c79_48]
  positivity


theorem sign_c79_49 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_49 f l x s v := by
  have h_c43_10 := sign_c43_10 f l x s v hf hl hx hs hv
  have h_c43_12 := sign_c43_12 f l x s v hf hl hx hs hv
  have h_c43_13 := sign_c43_13 f l x s v hf hl hx hs hv
  have h_c43_9 := sign_c43_9 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_49]
  positivity


theorem sign_c79_50 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_50 f l x s v := by
  have h_c43_10 := sign_c43_10 f l x s v hf hl hx hs hv
  have h_c43_11 := sign_c43_11 f l x s v hf hl hx hs hv
  have h_c43_13 := sign_c43_13 f l x s v hf hl hx hs hv
  have h_c43_14 := sign_c43_14 f l x s v hf hl hx hs hv
  have h_c78_6 := sign_c78_6 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_50]
  positivity


theorem sign_c79_51 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_51 f l x s v := by
  have h_c43_11 := sign_c43_11 f l x s v hf hl hx hs hv
  have h_c43_14 := sign_c43_14 f l x s v hf hl hx hs hv
  have h_c78_7 := sign_c78_7 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_51]
  positivity


theorem sign_c79_52 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_52 f l x s v := by
  have h_c43_12 := sign_c43_12 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  dsimp only [c79_52]
  positivity


theorem sign_c79_53 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_53 f l x s v := by
  have h_c43_12 := sign_c43_12 f l x s v hf hl hx hs hv
  have h_c43_13 := sign_c43_13 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_53]
  positivity


theorem sign_c79_54 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_54 f l x s v := by
  have h_c43_13 := sign_c43_13 f l x s v hf hl hx hs hv
  have h_c43_14 := sign_c43_14 f l x s v hf hl hx hs hv
  have h_c78_8 := sign_c78_8 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_54]
  positivity


theorem sign_c79_55 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c79_55 f l x s v := by
  have h_c43_14 := sign_c43_14 f l x s v hf hl hx hs hv
  have h_c78_9 := sign_c78_9 f l x s v hf hl hx hs hv
  dsimp only [c79_55]
  positivity


theorem sign_c80_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_0 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c79_0 := sign_c79_0 f l x s v hf hl hx hs hv
  dsimp only [c80_0]
  positivity


theorem sign_c80_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_1 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c79_0 := sign_c79_0 f l x s v hf hl hx hs hv
  have h_c79_1 := sign_c79_1 f l x s v hf hl hx hs hv
  dsimp only [c80_1]
  positivity


theorem sign_c80_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_2 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_0 := sign_c79_0 f l x s v hf hl hx hs hv
  have h_c79_1 := sign_c79_1 f l x s v hf hl hx hs hv
  have h_c79_2 := sign_c79_2 f l x s v hf hl hx hs hv
  dsimp only [c80_2]
  positivity


theorem sign_c80_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_3 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_1 := sign_c79_1 f l x s v hf hl hx hs hv
  have h_c79_2 := sign_c79_2 f l x s v hf hl hx hs hv
  have h_c79_3 := sign_c79_3 f l x s v hf hl hx hs hv
  dsimp only [c80_3]
  positivity


theorem sign_c80_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_4 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_2 := sign_c79_2 f l x s v hf hl hx hs hv
  have h_c79_3 := sign_c79_3 f l x s v hf hl hx hs hv
  dsimp only [c80_4]
  positivity


theorem sign_c80_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_5 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_3 := sign_c79_3 f l x s v hf hl hx hs hv
  dsimp only [c80_5]
  positivity


theorem sign_c80_6 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_6 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c79_0 := sign_c79_0 f l x s v hf hl hx hs hv
  have h_c79_4 := sign_c79_4 f l x s v hf hl hx hs hv
  dsimp only [c80_6]
  positivity


theorem sign_c80_7 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_7 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c79_0 := sign_c79_0 f l x s v hf hl hx hs hv
  have h_c79_1 := sign_c79_1 f l x s v hf hl hx hs hv
  have h_c79_4 := sign_c79_4 f l x s v hf hl hx hs hv
  have h_c79_5 := sign_c79_5 f l x s v hf hl hx hs hv
  dsimp only [c80_7]
  positivity


theorem sign_c80_8 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_8 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_0 := sign_c79_0 f l x s v hf hl hx hs hv
  have h_c79_1 := sign_c79_1 f l x s v hf hl hx hs hv
  have h_c79_2 := sign_c79_2 f l x s v hf hl hx hs hv
  have h_c79_4 := sign_c79_4 f l x s v hf hl hx hs hv
  have h_c79_5 := sign_c79_5 f l x s v hf hl hx hs hv
  have h_c79_6 := sign_c79_6 f l x s v hf hl hx hs hv
  dsimp only [c80_8]
  positivity


theorem sign_c80_9 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_9 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_1 := sign_c79_1 f l x s v hf hl hx hs hv
  have h_c79_2 := sign_c79_2 f l x s v hf hl hx hs hv
  have h_c79_3 := sign_c79_3 f l x s v hf hl hx hs hv
  have h_c79_5 := sign_c79_5 f l x s v hf hl hx hs hv
  have h_c79_6 := sign_c79_6 f l x s v hf hl hx hs hv
  have h_c79_7 := sign_c79_7 f l x s v hf hl hx hs hv
  dsimp only [c80_9]
  positivity


theorem sign_c80_10 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_10 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_2 := sign_c79_2 f l x s v hf hl hx hs hv
  have h_c79_3 := sign_c79_3 f l x s v hf hl hx hs hv
  have h_c79_6 := sign_c79_6 f l x s v hf hl hx hs hv
  have h_c79_7 := sign_c79_7 f l x s v hf hl hx hs hv
  dsimp only [c80_10]
  positivity


theorem sign_c80_11 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_11 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_3 := sign_c79_3 f l x s v hf hl hx hs hv
  have h_c79_7 := sign_c79_7 f l x s v hf hl hx hs hv
  dsimp only [c80_11]
  positivity


theorem sign_c80_12 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_12 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c79_4 := sign_c79_4 f l x s v hf hl hx hs hv
  have h_c79_8 := sign_c79_8 f l x s v hf hl hx hs hv
  dsimp only [c80_12]
  positivity


theorem sign_c80_13 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_13 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c79_4 := sign_c79_4 f l x s v hf hl hx hs hv
  have h_c79_5 := sign_c79_5 f l x s v hf hl hx hs hv
  have h_c79_8 := sign_c79_8 f l x s v hf hl hx hs hv
  have h_c79_9 := sign_c79_9 f l x s v hf hl hx hs hv
  dsimp only [c80_13]
  positivity


theorem sign_c80_14 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_14 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_10 := sign_c79_10 f l x s v hf hl hx hs hv
  have h_c79_4 := sign_c79_4 f l x s v hf hl hx hs hv
  have h_c79_5 := sign_c79_5 f l x s v hf hl hx hs hv
  have h_c79_6 := sign_c79_6 f l x s v hf hl hx hs hv
  have h_c79_8 := sign_c79_8 f l x s v hf hl hx hs hv
  have h_c79_9 := sign_c79_9 f l x s v hf hl hx hs hv
  dsimp only [c80_14]
  positivity


theorem sign_c80_15 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_15 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_10 := sign_c79_10 f l x s v hf hl hx hs hv
  have h_c79_11 := sign_c79_11 f l x s v hf hl hx hs hv
  have h_c79_5 := sign_c79_5 f l x s v hf hl hx hs hv
  have h_c79_6 := sign_c79_6 f l x s v hf hl hx hs hv
  have h_c79_7 := sign_c79_7 f l x s v hf hl hx hs hv
  have h_c79_9 := sign_c79_9 f l x s v hf hl hx hs hv
  dsimp only [c80_15]
  positivity


theorem sign_c80_16 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_16 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_10 := sign_c79_10 f l x s v hf hl hx hs hv
  have h_c79_11 := sign_c79_11 f l x s v hf hl hx hs hv
  have h_c79_6 := sign_c79_6 f l x s v hf hl hx hs hv
  have h_c79_7 := sign_c79_7 f l x s v hf hl hx hs hv
  dsimp only [c80_16]
  positivity


theorem sign_c80_17 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_17 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_11 := sign_c79_11 f l x s v hf hl hx hs hv
  have h_c79_7 := sign_c79_7 f l x s v hf hl hx hs hv
  dsimp only [c80_17]
  positivity


theorem sign_c80_18 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_18 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c79_8 := sign_c79_8 f l x s v hf hl hx hs hv
  dsimp only [c80_18]
  positivity


theorem sign_c80_19 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_19 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c79_8 := sign_c79_8 f l x s v hf hl hx hs hv
  have h_c79_9 := sign_c79_9 f l x s v hf hl hx hs hv
  dsimp only [c80_19]
  positivity


theorem sign_c80_20 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_20 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_10 := sign_c79_10 f l x s v hf hl hx hs hv
  have h_c79_8 := sign_c79_8 f l x s v hf hl hx hs hv
  have h_c79_9 := sign_c79_9 f l x s v hf hl hx hs hv
  dsimp only [c80_20]
  positivity


theorem sign_c80_21 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_21 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_10 := sign_c79_10 f l x s v hf hl hx hs hv
  have h_c79_11 := sign_c79_11 f l x s v hf hl hx hs hv
  have h_c79_9 := sign_c79_9 f l x s v hf hl hx hs hv
  dsimp only [c80_21]
  positivity


theorem sign_c80_22 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_22 f l x s v := by
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_10 := sign_c79_10 f l x s v hf hl hx hs hv
  have h_c79_11 := sign_c79_11 f l x s v hf hl hx hs hv
  dsimp only [c80_22]
  positivity


theorem sign_c80_23 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_23 f l x s v := by
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_11 := sign_c79_11 f l x s v hf hl hx hs hv
  dsimp only [c80_23]
  positivity


theorem sign_c80_24 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_24 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c79_12 := sign_c79_12 f l x s v hf hl hx hs hv
  dsimp only [c80_24]
  positivity


theorem sign_c80_25 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_25 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c79_12 := sign_c79_12 f l x s v hf hl hx hs hv
  have h_c79_13 := sign_c79_13 f l x s v hf hl hx hs hv
  dsimp only [c80_25]
  positivity


theorem sign_c80_26 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_26 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_12 := sign_c79_12 f l x s v hf hl hx hs hv
  have h_c79_13 := sign_c79_13 f l x s v hf hl hx hs hv
  have h_c79_14 := sign_c79_14 f l x s v hf hl hx hs hv
  dsimp only [c80_26]
  positivity


theorem sign_c80_27 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_27 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_13 := sign_c79_13 f l x s v hf hl hx hs hv
  have h_c79_14 := sign_c79_14 f l x s v hf hl hx hs hv
  have h_c79_15 := sign_c79_15 f l x s v hf hl hx hs hv
  dsimp only [c80_27]
  positivity


theorem sign_c80_28 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_28 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_14 := sign_c79_14 f l x s v hf hl hx hs hv
  have h_c79_15 := sign_c79_15 f l x s v hf hl hx hs hv
  dsimp only [c80_28]
  positivity


theorem sign_c80_29 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_29 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_15 := sign_c79_15 f l x s v hf hl hx hs hv
  dsimp only [c80_29]
  positivity


theorem sign_c80_34 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_34 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_14 := sign_c79_14 f l x s v hf hl hx hs hv
  have h_c79_15 := sign_c79_15 f l x s v hf hl hx hs hv
  have h_c79_18 := sign_c79_18 f l x s v hf hl hx hs hv
  have h_c79_19 := sign_c79_19 f l x s v hf hl hx hs hv
  dsimp only [c80_34]
  positivity


theorem sign_c80_35 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_35 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_15 := sign_c79_15 f l x s v hf hl hx hs hv
  have h_c79_19 := sign_c79_19 f l x s v hf hl hx hs hv
  dsimp only [c80_35]
  positivity


theorem sign_c80_40 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_40 f l x s v := by
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_18 := sign_c79_18 f l x s v hf hl hx hs hv
  have h_c79_19 := sign_c79_19 f l x s v hf hl hx hs hv
  dsimp only [c80_40]
  positivity


theorem sign_c80_41 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_41 f l x s v := by
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_19 := sign_c79_19 f l x s v hf hl hx hs hv
  dsimp only [c80_41]
  positivity


theorem sign_c80_42 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_42 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c79_20 := sign_c79_20 f l x s v hf hl hx hs hv
  dsimp only [c80_42]
  positivity


theorem sign_c80_43 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_43 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c79_20 := sign_c79_20 f l x s v hf hl hx hs hv
  have h_c79_21 := sign_c79_21 f l x s v hf hl hx hs hv
  dsimp only [c80_43]
  positivity


theorem sign_c80_44 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_44 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_20 := sign_c79_20 f l x s v hf hl hx hs hv
  have h_c79_21 := sign_c79_21 f l x s v hf hl hx hs hv
  have h_c79_22 := sign_c79_22 f l x s v hf hl hx hs hv
  dsimp only [c80_44]
  positivity


theorem sign_c80_45 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_45 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_21 := sign_c79_21 f l x s v hf hl hx hs hv
  have h_c79_22 := sign_c79_22 f l x s v hf hl hx hs hv
  have h_c79_23 := sign_c79_23 f l x s v hf hl hx hs hv
  dsimp only [c80_45]
  positivity


theorem sign_c80_46 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_46 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_22 := sign_c79_22 f l x s v hf hl hx hs hv
  have h_c79_23 := sign_c79_23 f l x s v hf hl hx hs hv
  dsimp only [c80_46]
  positivity


theorem sign_c80_47 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_47 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_23 := sign_c79_23 f l x s v hf hl hx hs hv
  dsimp only [c80_47]
  positivity


theorem sign_c80_52 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_52 f l x s v := by
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_22 := sign_c79_22 f l x s v hf hl hx hs hv
  have h_c79_23 := sign_c79_23 f l x s v hf hl hx hs hv
  dsimp only [c80_52]
  positivity


theorem sign_c80_53 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_53 f l x s v := by
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_23 := sign_c79_23 f l x s v hf hl hx hs hv
  dsimp only [c80_53]
  positivity


theorem sign_c80_54 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_54 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c79_24 := sign_c79_24 f l x s v hf hl hx hs hv
  dsimp only [c80_54]
  positivity


theorem sign_c80_55 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_55 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c79_24 := sign_c79_24 f l x s v hf hl hx hs hv
  have h_c79_25 := sign_c79_25 f l x s v hf hl hx hs hv
  dsimp only [c80_55]
  positivity


theorem sign_c80_56 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_56 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_24 := sign_c79_24 f l x s v hf hl hx hs hv
  have h_c79_25 := sign_c79_25 f l x s v hf hl hx hs hv
  have h_c79_26 := sign_c79_26 f l x s v hf hl hx hs hv
  dsimp only [c80_56]
  positivity


theorem sign_c80_57 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_57 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_25 := sign_c79_25 f l x s v hf hl hx hs hv
  have h_c79_26 := sign_c79_26 f l x s v hf hl hx hs hv
  have h_c79_27 := sign_c79_27 f l x s v hf hl hx hs hv
  dsimp only [c80_57]
  positivity


theorem sign_c80_58 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_58 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_26 := sign_c79_26 f l x s v hf hl hx hs hv
  have h_c79_27 := sign_c79_27 f l x s v hf hl hx hs hv
  dsimp only [c80_58]
  positivity


theorem sign_c80_59 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_59 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_27 := sign_c79_27 f l x s v hf hl hx hs hv
  dsimp only [c80_59]
  positivity


theorem sign_c80_60 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_60 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c79_24 := sign_c79_24 f l x s v hf hl hx hs hv
  have h_c79_28 := sign_c79_28 f l x s v hf hl hx hs hv
  dsimp only [c80_60]
  positivity


theorem sign_c80_61 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_61 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c79_24 := sign_c79_24 f l x s v hf hl hx hs hv
  have h_c79_25 := sign_c79_25 f l x s v hf hl hx hs hv
  have h_c79_28 := sign_c79_28 f l x s v hf hl hx hs hv
  have h_c79_29 := sign_c79_29 f l x s v hf hl hx hs hv
  dsimp only [c80_61]
  positivity


theorem sign_c80_62 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_62 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_24 := sign_c79_24 f l x s v hf hl hx hs hv
  have h_c79_25 := sign_c79_25 f l x s v hf hl hx hs hv
  have h_c79_26 := sign_c79_26 f l x s v hf hl hx hs hv
  have h_c79_28 := sign_c79_28 f l x s v hf hl hx hs hv
  have h_c79_29 := sign_c79_29 f l x s v hf hl hx hs hv
  have h_c79_30 := sign_c79_30 f l x s v hf hl hx hs hv
  dsimp only [c80_62]
  positivity


theorem sign_c80_63 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_63 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_25 := sign_c79_25 f l x s v hf hl hx hs hv
  have h_c79_26 := sign_c79_26 f l x s v hf hl hx hs hv
  have h_c79_27 := sign_c79_27 f l x s v hf hl hx hs hv
  have h_c79_29 := sign_c79_29 f l x s v hf hl hx hs hv
  have h_c79_30 := sign_c79_30 f l x s v hf hl hx hs hv
  have h_c79_31 := sign_c79_31 f l x s v hf hl hx hs hv
  dsimp only [c80_63]
  positivity


theorem sign_c80_64 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_64 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_26 := sign_c79_26 f l x s v hf hl hx hs hv
  have h_c79_27 := sign_c79_27 f l x s v hf hl hx hs hv
  have h_c79_30 := sign_c79_30 f l x s v hf hl hx hs hv
  have h_c79_31 := sign_c79_31 f l x s v hf hl hx hs hv
  dsimp only [c80_64]
  positivity


theorem sign_c80_65 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_65 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_27 := sign_c79_27 f l x s v hf hl hx hs hv
  have h_c79_31 := sign_c79_31 f l x s v hf hl hx hs hv
  dsimp only [c80_65]
  positivity


theorem sign_c80_66 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_66 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c79_28 := sign_c79_28 f l x s v hf hl hx hs hv
  have h_c79_32 := sign_c79_32 f l x s v hf hl hx hs hv
  dsimp only [c80_66]
  positivity


theorem sign_c80_67 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_67 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c79_28 := sign_c79_28 f l x s v hf hl hx hs hv
  have h_c79_29 := sign_c79_29 f l x s v hf hl hx hs hv
  have h_c79_32 := sign_c79_32 f l x s v hf hl hx hs hv
  have h_c79_33 := sign_c79_33 f l x s v hf hl hx hs hv
  dsimp only [c80_67]
  positivity


theorem sign_c80_68 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_68 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_28 := sign_c79_28 f l x s v hf hl hx hs hv
  have h_c79_29 := sign_c79_29 f l x s v hf hl hx hs hv
  have h_c79_30 := sign_c79_30 f l x s v hf hl hx hs hv
  have h_c79_32 := sign_c79_32 f l x s v hf hl hx hs hv
  have h_c79_33 := sign_c79_33 f l x s v hf hl hx hs hv
  have h_c79_34 := sign_c79_34 f l x s v hf hl hx hs hv
  dsimp only [c80_68]
  positivity


theorem sign_c80_69 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_69 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_29 := sign_c79_29 f l x s v hf hl hx hs hv
  have h_c79_30 := sign_c79_30 f l x s v hf hl hx hs hv
  have h_c79_31 := sign_c79_31 f l x s v hf hl hx hs hv
  have h_c79_33 := sign_c79_33 f l x s v hf hl hx hs hv
  have h_c79_34 := sign_c79_34 f l x s v hf hl hx hs hv
  have h_c79_35 := sign_c79_35 f l x s v hf hl hx hs hv
  dsimp only [c80_69]
  positivity


theorem sign_c80_70 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_70 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_30 := sign_c79_30 f l x s v hf hl hx hs hv
  have h_c79_31 := sign_c79_31 f l x s v hf hl hx hs hv
  have h_c79_34 := sign_c79_34 f l x s v hf hl hx hs hv
  have h_c79_35 := sign_c79_35 f l x s v hf hl hx hs hv
  dsimp only [c80_70]
  positivity


theorem sign_c80_71 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_71 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_31 := sign_c79_31 f l x s v hf hl hx hs hv
  have h_c79_35 := sign_c79_35 f l x s v hf hl hx hs hv
  dsimp only [c80_71]
  positivity


theorem sign_c80_72 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_72 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c79_32 := sign_c79_32 f l x s v hf hl hx hs hv
  dsimp only [c80_72]
  positivity


theorem sign_c80_73 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_73 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c79_32 := sign_c79_32 f l x s v hf hl hx hs hv
  have h_c79_33 := sign_c79_33 f l x s v hf hl hx hs hv
  dsimp only [c80_73]
  positivity


theorem sign_c80_74 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_74 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_32 := sign_c79_32 f l x s v hf hl hx hs hv
  have h_c79_33 := sign_c79_33 f l x s v hf hl hx hs hv
  have h_c79_34 := sign_c79_34 f l x s v hf hl hx hs hv
  dsimp only [c80_74]
  positivity


theorem sign_c80_75 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_75 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_33 := sign_c79_33 f l x s v hf hl hx hs hv
  have h_c79_34 := sign_c79_34 f l x s v hf hl hx hs hv
  have h_c79_35 := sign_c79_35 f l x s v hf hl hx hs hv
  dsimp only [c80_75]
  positivity


theorem sign_c80_76 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_76 f l x s v := by
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_34 := sign_c79_34 f l x s v hf hl hx hs hv
  have h_c79_35 := sign_c79_35 f l x s v hf hl hx hs hv
  dsimp only [c80_76]
  positivity


theorem sign_c80_77 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_77 f l x s v := by
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_35 := sign_c79_35 f l x s v hf hl hx hs hv
  dsimp only [c80_77]
  positivity


theorem sign_c80_78 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_78 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c79_36 := sign_c79_36 f l x s v hf hl hx hs hv
  dsimp only [c80_78]
  positivity


theorem sign_c80_79 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_79 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c79_36 := sign_c79_36 f l x s v hf hl hx hs hv
  have h_c79_37 := sign_c79_37 f l x s v hf hl hx hs hv
  dsimp only [c80_79]
  positivity


theorem sign_c80_80 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_80 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_36 := sign_c79_36 f l x s v hf hl hx hs hv
  have h_c79_37 := sign_c79_37 f l x s v hf hl hx hs hv
  have h_c79_38 := sign_c79_38 f l x s v hf hl hx hs hv
  dsimp only [c80_80]
  positivity


theorem sign_c80_81 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_81 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_37 := sign_c79_37 f l x s v hf hl hx hs hv
  have h_c79_38 := sign_c79_38 f l x s v hf hl hx hs hv
  have h_c79_39 := sign_c79_39 f l x s v hf hl hx hs hv
  dsimp only [c80_81]
  positivity


theorem sign_c80_82 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_82 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_38 := sign_c79_38 f l x s v hf hl hx hs hv
  have h_c79_39 := sign_c79_39 f l x s v hf hl hx hs hv
  dsimp only [c80_82]
  positivity


theorem sign_c80_83 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_83 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_39 := sign_c79_39 f l x s v hf hl hx hs hv
  dsimp only [c80_83]
  positivity


theorem sign_c80_88 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_88 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_38 := sign_c79_38 f l x s v hf hl hx hs hv
  have h_c79_39 := sign_c79_39 f l x s v hf hl hx hs hv
  have h_c79_42 := sign_c79_42 f l x s v hf hl hx hs hv
  have h_c79_43 := sign_c79_43 f l x s v hf hl hx hs hv
  dsimp only [c80_88]
  positivity


theorem sign_c80_89 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_89 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_39 := sign_c79_39 f l x s v hf hl hx hs hv
  have h_c79_43 := sign_c79_43 f l x s v hf hl hx hs hv
  dsimp only [c80_89]
  positivity


theorem sign_c80_94 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_94 f l x s v := by
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_42 := sign_c79_42 f l x s v hf hl hx hs hv
  have h_c79_43 := sign_c79_43 f l x s v hf hl hx hs hv
  dsimp only [c80_94]
  positivity


theorem sign_c80_95 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_95 f l x s v := by
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_43 := sign_c79_43 f l x s v hf hl hx hs hv
  dsimp only [c80_95]
  positivity


theorem sign_c80_96 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_96 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c79_44 := sign_c79_44 f l x s v hf hl hx hs hv
  dsimp only [c80_96]
  positivity


theorem sign_c80_97 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_97 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c79_44 := sign_c79_44 f l x s v hf hl hx hs hv
  have h_c79_45 := sign_c79_45 f l x s v hf hl hx hs hv
  dsimp only [c80_97]
  positivity


theorem sign_c80_98 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_98 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_44 := sign_c79_44 f l x s v hf hl hx hs hv
  have h_c79_45 := sign_c79_45 f l x s v hf hl hx hs hv
  have h_c79_46 := sign_c79_46 f l x s v hf hl hx hs hv
  dsimp only [c80_98]
  positivity


theorem sign_c80_99 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_99 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_45 := sign_c79_45 f l x s v hf hl hx hs hv
  have h_c79_46 := sign_c79_46 f l x s v hf hl hx hs hv
  have h_c79_47 := sign_c79_47 f l x s v hf hl hx hs hv
  dsimp only [c80_99]
  positivity


theorem sign_c80_100 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_100 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_46 := sign_c79_46 f l x s v hf hl hx hs hv
  have h_c79_47 := sign_c79_47 f l x s v hf hl hx hs hv
  dsimp only [c80_100]
  positivity


theorem sign_c80_101 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_101 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c79_47 := sign_c79_47 f l x s v hf hl hx hs hv
  dsimp only [c80_101]
  positivity


theorem sign_c80_102 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_102 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c79_44 := sign_c79_44 f l x s v hf hl hx hs hv
  have h_c79_48 := sign_c79_48 f l x s v hf hl hx hs hv
  dsimp only [c80_102]
  positivity


theorem sign_c80_103 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_103 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c79_44 := sign_c79_44 f l x s v hf hl hx hs hv
  have h_c79_45 := sign_c79_45 f l x s v hf hl hx hs hv
  have h_c79_48 := sign_c79_48 f l x s v hf hl hx hs hv
  have h_c79_49 := sign_c79_49 f l x s v hf hl hx hs hv
  dsimp only [c80_103]
  positivity


theorem sign_c80_104 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_104 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_44 := sign_c79_44 f l x s v hf hl hx hs hv
  have h_c79_45 := sign_c79_45 f l x s v hf hl hx hs hv
  have h_c79_46 := sign_c79_46 f l x s v hf hl hx hs hv
  have h_c79_48 := sign_c79_48 f l x s v hf hl hx hs hv
  have h_c79_49 := sign_c79_49 f l x s v hf hl hx hs hv
  have h_c79_50 := sign_c79_50 f l x s v hf hl hx hs hv
  dsimp only [c80_104]
  positivity


theorem sign_c80_105 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_105 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_45 := sign_c79_45 f l x s v hf hl hx hs hv
  have h_c79_46 := sign_c79_46 f l x s v hf hl hx hs hv
  have h_c79_47 := sign_c79_47 f l x s v hf hl hx hs hv
  have h_c79_49 := sign_c79_49 f l x s v hf hl hx hs hv
  have h_c79_50 := sign_c79_50 f l x s v hf hl hx hs hv
  have h_c79_51 := sign_c79_51 f l x s v hf hl hx hs hv
  dsimp only [c80_105]
  positivity


theorem sign_c80_106 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_106 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_46 := sign_c79_46 f l x s v hf hl hx hs hv
  have h_c79_47 := sign_c79_47 f l x s v hf hl hx hs hv
  have h_c79_50 := sign_c79_50 f l x s v hf hl hx hs hv
  have h_c79_51 := sign_c79_51 f l x s v hf hl hx hs hv
  dsimp only [c80_106]
  positivity


theorem sign_c80_107 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_107 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_47 := sign_c79_47 f l x s v hf hl hx hs hv
  have h_c79_51 := sign_c79_51 f l x s v hf hl hx hs hv
  dsimp only [c80_107]
  positivity


theorem sign_c80_108 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_108 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c79_48 := sign_c79_48 f l x s v hf hl hx hs hv
  have h_c79_52 := sign_c79_52 f l x s v hf hl hx hs hv
  dsimp only [c80_108]
  positivity


theorem sign_c80_109 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_109 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c79_48 := sign_c79_48 f l x s v hf hl hx hs hv
  have h_c79_49 := sign_c79_49 f l x s v hf hl hx hs hv
  have h_c79_52 := sign_c79_52 f l x s v hf hl hx hs hv
  have h_c79_53 := sign_c79_53 f l x s v hf hl hx hs hv
  dsimp only [c80_109]
  positivity


theorem sign_c80_110 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_110 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_48 := sign_c79_48 f l x s v hf hl hx hs hv
  have h_c79_49 := sign_c79_49 f l x s v hf hl hx hs hv
  have h_c79_50 := sign_c79_50 f l x s v hf hl hx hs hv
  have h_c79_52 := sign_c79_52 f l x s v hf hl hx hs hv
  have h_c79_53 := sign_c79_53 f l x s v hf hl hx hs hv
  have h_c79_54 := sign_c79_54 f l x s v hf hl hx hs hv
  dsimp only [c80_110]
  positivity


theorem sign_c80_111 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_111 f l x s v := by
  have h_c76_0 := sign_c76_0 f l x s v hf hl hx hs hv
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_49 := sign_c79_49 f l x s v hf hl hx hs hv
  have h_c79_50 := sign_c79_50 f l x s v hf hl hx hs hv
  have h_c79_51 := sign_c79_51 f l x s v hf hl hx hs hv
  have h_c79_53 := sign_c79_53 f l x s v hf hl hx hs hv
  have h_c79_54 := sign_c79_54 f l x s v hf hl hx hs hv
  have h_c79_55 := sign_c79_55 f l x s v hf hl hx hs hv
  dsimp only [c80_111]
  positivity


theorem sign_c80_112 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_112 f l x s v := by
  have h_c76_1 := sign_c76_1 f l x s v hf hl hx hs hv
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_50 := sign_c79_50 f l x s v hf hl hx hs hv
  have h_c79_51 := sign_c79_51 f l x s v hf hl hx hs hv
  have h_c79_54 := sign_c79_54 f l x s v hf hl hx hs hv
  have h_c79_55 := sign_c79_55 f l x s v hf hl hx hs hv
  dsimp only [c80_112]
  positivity


theorem sign_c80_113 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_113 f l x s v := by
  have h_c76_2 := sign_c76_2 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_51 := sign_c79_51 f l x s v hf hl hx hs hv
  have h_c79_55 := sign_c79_55 f l x s v hf hl hx hs hv
  dsimp only [c80_113]
  positivity


theorem sign_c80_114 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_114 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c79_52 := sign_c79_52 f l x s v hf hl hx hs hv
  dsimp only [c80_114]
  positivity


theorem sign_c80_115 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_115 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c79_52 := sign_c79_52 f l x s v hf hl hx hs hv
  have h_c79_53 := sign_c79_53 f l x s v hf hl hx hs hv
  dsimp only [c80_115]
  positivity


theorem sign_c80_116 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_116 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_52 := sign_c79_52 f l x s v hf hl hx hs hv
  have h_c79_53 := sign_c79_53 f l x s v hf hl hx hs hv
  have h_c79_54 := sign_c79_54 f l x s v hf hl hx hs hv
  dsimp only [c80_116]
  positivity


theorem sign_c80_117 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_117 f l x s v := by
  have h_c76_3 := sign_c76_3 f l x s v hf hl hx hs hv
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_53 := sign_c79_53 f l x s v hf hl hx hs hv
  have h_c79_54 := sign_c79_54 f l x s v hf hl hx hs hv
  have h_c79_55 := sign_c79_55 f l x s v hf hl hx hs hv
  dsimp only [c80_117]
  positivity


theorem sign_c80_118 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_118 f l x s v := by
  have h_c76_4 := sign_c76_4 f l x s v hf hl hx hs hv
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_54 := sign_c79_54 f l x s v hf hl hx hs hv
  have h_c79_55 := sign_c79_55 f l x s v hf hl hx hs hv
  dsimp only [c80_118]
  positivity


theorem sign_c80_119 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c80_119 f l x s v := by
  have h_c76_5 := sign_c76_5 f l x s v hf hl hx hs hv
  have h_c79_55 := sign_c79_55 f l x s v hf hl hx hs hv
  dsimp only [c80_119]
  positivity


theorem sign_c88_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_0 f l x s v := by
  have h_c80_0 := sign_c80_0 f l x s v hf hl hx hs hv
  dsimp only [c88_0]
  positivity


theorem sign_c88_1 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_1 f l x s v := by
  have h_c80_1 := sign_c80_1 f l x s v hf hl hx hs hv
  dsimp only [c88_1]
  positivity


theorem sign_c88_2 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_2 f l x s v := by
  have h_c80_2 := sign_c80_2 f l x s v hf hl hx hs hv
  dsimp only [c88_2]
  positivity


theorem sign_c88_3 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_3 f l x s v := by
  have h_c80_3 := sign_c80_3 f l x s v hf hl hx hs hv
  dsimp only [c88_3]
  positivity


theorem sign_c88_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_4 f l x s v := by
  have h_c80_4 := sign_c80_4 f l x s v hf hl hx hs hv
  dsimp only [c88_4]
  positivity


theorem sign_c88_5 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_5 f l x s v := by
  have h_c80_5 := sign_c80_5 f l x s v hf hl hx hs hv
  dsimp only [c88_5]
  positivity


theorem sign_c88_6 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_6 f l x s v := by
  have h_c80_6 := sign_c80_6 f l x s v hf hl hx hs hv
  dsimp only [c88_6]
  positivity


theorem sign_c88_7 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_7 f l x s v := by
  have h_c80_7 := sign_c80_7 f l x s v hf hl hx hs hv
  dsimp only [c88_7]
  positivity


theorem sign_c88_8 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_8 f l x s v := by
  have h_c80_8 := sign_c80_8 f l x s v hf hl hx hs hv
  dsimp only [c88_8]
  positivity


theorem sign_c88_9 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_9 f l x s v := by
  have h_c80_9 := sign_c80_9 f l x s v hf hl hx hs hv
  dsimp only [c88_9]
  positivity


theorem sign_c88_10 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_10 f l x s v := by
  have h_c80_10 := sign_c80_10 f l x s v hf hl hx hs hv
  dsimp only [c88_10]
  positivity


theorem sign_c88_11 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_11 f l x s v := by
  have h_c80_11 := sign_c80_11 f l x s v hf hl hx hs hv
  dsimp only [c88_11]
  positivity


theorem sign_c88_12 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_12 f l x s v := by
  have h_c80_12 := sign_c80_12 f l x s v hf hl hx hs hv
  dsimp only [c88_12]
  positivity


theorem sign_c88_13 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_13 f l x s v := by
  have h_c80_13 := sign_c80_13 f l x s v hf hl hx hs hv
  dsimp only [c88_13]
  positivity


theorem sign_c88_14 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_14 f l x s v := by
  have h_c80_14 := sign_c80_14 f l x s v hf hl hx hs hv
  dsimp only [c88_14]
  positivity


theorem sign_c88_15 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_15 f l x s v := by
  have h_c80_15 := sign_c80_15 f l x s v hf hl hx hs hv
  dsimp only [c88_15]
  positivity


theorem sign_c88_16 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_16 f l x s v := by
  have h_c80_16 := sign_c80_16 f l x s v hf hl hx hs hv
  dsimp only [c88_16]
  positivity


theorem sign_c88_17 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_17 f l x s v := by
  have h_c80_17 := sign_c80_17 f l x s v hf hl hx hs hv
  dsimp only [c88_17]
  positivity


theorem sign_c88_18 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_18 f l x s v := by
  have h_c80_18 := sign_c80_18 f l x s v hf hl hx hs hv
  dsimp only [c88_18]
  positivity


theorem sign_c88_19 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_19 f l x s v := by
  have h_c80_19 := sign_c80_19 f l x s v hf hl hx hs hv
  dsimp only [c88_19]
  positivity


theorem sign_c88_20 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_20 f l x s v := by
  have h_c80_20 := sign_c80_20 f l x s v hf hl hx hs hv
  dsimp only [c88_20]
  positivity


theorem sign_c88_21 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_21 f l x s v := by
  have h_c80_21 := sign_c80_21 f l x s v hf hl hx hs hv
  dsimp only [c88_21]
  positivity


theorem sign_c88_22 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_22 f l x s v := by
  have h_c80_22 := sign_c80_22 f l x s v hf hl hx hs hv
  dsimp only [c88_22]
  positivity


theorem sign_c88_23 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_23 f l x s v := by
  have h_c80_23 := sign_c80_23 f l x s v hf hl hx hs hv
  dsimp only [c88_23]
  positivity


theorem sign_c88_24 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_24 f l x s v := by
  have h_c80_24 := sign_c80_24 f l x s v hf hl hx hs hv
  dsimp only [c88_24]
  positivity


theorem sign_c88_25 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_25 f l x s v := by
  have h_c80_25 := sign_c80_25 f l x s v hf hl hx hs hv
  dsimp only [c88_25]
  positivity


theorem sign_c88_26 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_26 f l x s v := by
  have h_c80_26 := sign_c80_26 f l x s v hf hl hx hs hv
  dsimp only [c88_26]
  positivity


theorem sign_c88_27 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_27 f l x s v := by
  have h_c80_27 := sign_c80_27 f l x s v hf hl hx hs hv
  dsimp only [c88_27]
  positivity


theorem sign_c88_28 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_28 f l x s v := by
  have h_c80_28 := sign_c80_28 f l x s v hf hl hx hs hv
  dsimp only [c88_28]
  positivity


theorem sign_c88_29 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_29 f l x s v := by
  have h_c80_29 := sign_c80_29 f l x s v hf hl hx hs hv
  dsimp only [c88_29]
  positivity


theorem sign_c88_34 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_34 f l x s v := by
  have h_c80_34 := sign_c80_34 f l x s v hf hl hx hs hv
  have h_c87_4 := sign_c87_4 f l x s v hf hl hx hs hv
  dsimp only [c88_34]
  positivity


theorem sign_c88_35 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_35 f l x s v := by
  have h_c80_35 := sign_c80_35 f l x s v hf hl hx hs hv
  dsimp only [c88_35]
  positivity


theorem sign_c88_40 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_40 f l x s v := by
  have h_c80_40 := sign_c80_40 f l x s v hf hl hx hs hv
  have h_c87_9 := sign_c87_9 f l x s v hf hl hx hs hv
  dsimp only [c88_40]
  positivity


theorem sign_c88_41 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_41 f l x s v := by
  have h_c80_41 := sign_c80_41 f l x s v hf hl hx hs hv
  dsimp only [c88_41]
  positivity


theorem sign_c88_42 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_42 f l x s v := by
  have h_c80_42 := sign_c80_42 f l x s v hf hl hx hs hv
  dsimp only [c88_42]
  positivity


theorem sign_c88_43 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_43 f l x s v := by
  have h_c80_43 := sign_c80_43 f l x s v hf hl hx hs hv
  dsimp only [c88_43]
  positivity


theorem sign_c88_44 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_44 f l x s v := by
  have h_c80_44 := sign_c80_44 f l x s v hf hl hx hs hv
  dsimp only [c88_44]
  positivity


theorem sign_c88_45 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_45 f l x s v := by
  have h_c80_45 := sign_c80_45 f l x s v hf hl hx hs hv
  dsimp only [c88_45]
  positivity


theorem sign_c88_46 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_46 f l x s v := by
  have h_c80_46 := sign_c80_46 f l x s v hf hl hx hs hv
  dsimp only [c88_46]
  positivity


theorem sign_c88_47 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_47 f l x s v := by
  have h_c80_47 := sign_c80_47 f l x s v hf hl hx hs hv
  dsimp only [c88_47]
  positivity


theorem sign_c88_52 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_52 f l x s v := by
  have h_c80_52 := sign_c80_52 f l x s v hf hl hx hs hv
  have h_c87_14 := sign_c87_14 f l x s v hf hl hx hs hv
  dsimp only [c88_52]
  positivity


theorem sign_c88_53 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_53 f l x s v := by
  have h_c80_53 := sign_c80_53 f l x s v hf hl hx hs hv
  dsimp only [c88_53]
  positivity


theorem sign_c88_54 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_54 f l x s v := by
  have h_c80_54 := sign_c80_54 f l x s v hf hl hx hs hv
  dsimp only [c88_54]
  positivity


theorem sign_c88_55 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_55 f l x s v := by
  have h_c80_55 := sign_c80_55 f l x s v hf hl hx hs hv
  dsimp only [c88_55]
  positivity


theorem sign_c88_56 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_56 f l x s v := by
  have h_c80_56 := sign_c80_56 f l x s v hf hl hx hs hv
  dsimp only [c88_56]
  positivity


theorem sign_c88_57 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_57 f l x s v := by
  have h_c80_57 := sign_c80_57 f l x s v hf hl hx hs hv
  dsimp only [c88_57]
  positivity


theorem sign_c88_58 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_58 f l x s v := by
  have h_c80_58 := sign_c80_58 f l x s v hf hl hx hs hv
  dsimp only [c88_58]
  positivity


theorem sign_c88_59 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_59 f l x s v := by
  have h_c80_59 := sign_c80_59 f l x s v hf hl hx hs hv
  dsimp only [c88_59]
  positivity


theorem sign_c88_60 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_60 f l x s v := by
  have h_c80_60 := sign_c80_60 f l x s v hf hl hx hs hv
  dsimp only [c88_60]
  positivity


theorem sign_c88_61 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_61 f l x s v := by
  have h_c80_61 := sign_c80_61 f l x s v hf hl hx hs hv
  dsimp only [c88_61]
  positivity


theorem sign_c88_62 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_62 f l x s v := by
  have h_c80_62 := sign_c80_62 f l x s v hf hl hx hs hv
  dsimp only [c88_62]
  positivity


theorem sign_c88_63 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_63 f l x s v := by
  have h_c80_63 := sign_c80_63 f l x s v hf hl hx hs hv
  dsimp only [c88_63]
  positivity


theorem sign_c88_64 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_64 f l x s v := by
  have h_c80_64 := sign_c80_64 f l x s v hf hl hx hs hv
  dsimp only [c88_64]
  positivity


theorem sign_c88_65 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_65 f l x s v := by
  have h_c80_65 := sign_c80_65 f l x s v hf hl hx hs hv
  dsimp only [c88_65]
  positivity


theorem sign_c88_66 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_66 f l x s v := by
  have h_c80_66 := sign_c80_66 f l x s v hf hl hx hs hv
  dsimp only [c88_66]
  positivity


theorem sign_c88_67 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_67 f l x s v := by
  have h_c80_67 := sign_c80_67 f l x s v hf hl hx hs hv
  dsimp only [c88_67]
  positivity


theorem sign_c88_68 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_68 f l x s v := by
  have h_c80_68 := sign_c80_68 f l x s v hf hl hx hs hv
  dsimp only [c88_68]
  positivity


theorem sign_c88_69 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_69 f l x s v := by
  have h_c80_69 := sign_c80_69 f l x s v hf hl hx hs hv
  dsimp only [c88_69]
  positivity


theorem sign_c88_70 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_70 f l x s v := by
  have h_c80_70 := sign_c80_70 f l x s v hf hl hx hs hv
  dsimp only [c88_70]
  positivity


theorem sign_c88_71 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_71 f l x s v := by
  have h_c80_71 := sign_c80_71 f l x s v hf hl hx hs hv
  dsimp only [c88_71]
  positivity


theorem sign_c88_72 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_72 f l x s v := by
  have h_c80_72 := sign_c80_72 f l x s v hf hl hx hs hv
  dsimp only [c88_72]
  positivity


theorem sign_c88_73 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_73 f l x s v := by
  have h_c80_73 := sign_c80_73 f l x s v hf hl hx hs hv
  dsimp only [c88_73]
  positivity


theorem sign_c88_74 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_74 f l x s v := by
  have h_c80_74 := sign_c80_74 f l x s v hf hl hx hs hv
  dsimp only [c88_74]
  positivity


theorem sign_c88_75 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_75 f l x s v := by
  have h_c80_75 := sign_c80_75 f l x s v hf hl hx hs hv
  dsimp only [c88_75]
  positivity


theorem sign_c88_76 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_76 f l x s v := by
  have h_c80_76 := sign_c80_76 f l x s v hf hl hx hs hv
  dsimp only [c88_76]
  positivity


theorem sign_c88_77 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_77 f l x s v := by
  have h_c80_77 := sign_c80_77 f l x s v hf hl hx hs hv
  dsimp only [c88_77]
  positivity


theorem sign_c88_78 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_78 f l x s v := by
  have h_c80_78 := sign_c80_78 f l x s v hf hl hx hs hv
  dsimp only [c88_78]
  positivity


theorem sign_c88_79 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_79 f l x s v := by
  have h_c80_79 := sign_c80_79 f l x s v hf hl hx hs hv
  dsimp only [c88_79]
  positivity


theorem sign_c88_80 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_80 f l x s v := by
  have h_c80_80 := sign_c80_80 f l x s v hf hl hx hs hv
  dsimp only [c88_80]
  positivity


theorem sign_c88_81 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_81 f l x s v := by
  have h_c80_81 := sign_c80_81 f l x s v hf hl hx hs hv
  dsimp only [c88_81]
  positivity


theorem sign_c88_82 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_82 f l x s v := by
  have h_c80_82 := sign_c80_82 f l x s v hf hl hx hs hv
  dsimp only [c88_82]
  positivity


theorem sign_c88_83 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_83 f l x s v := by
  have h_c80_83 := sign_c80_83 f l x s v hf hl hx hs hv
  dsimp only [c88_83]
  positivity


theorem sign_c88_88 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_88 f l x s v := by
  have h_c80_88 := sign_c80_88 f l x s v hf hl hx hs hv
  have h_c87_19 := sign_c87_19 f l x s v hf hl hx hs hv
  dsimp only [c88_88]
  positivity


theorem sign_c88_89 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_89 f l x s v := by
  have h_c80_89 := sign_c80_89 f l x s v hf hl hx hs hv
  dsimp only [c88_89]
  positivity


theorem sign_c88_94 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_94 f l x s v := by
  have h_c80_94 := sign_c80_94 f l x s v hf hl hx hs hv
  have h_c87_24 := sign_c87_24 f l x s v hf hl hx hs hv
  dsimp only [c88_94]
  positivity


theorem sign_c88_95 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_95 f l x s v := by
  have h_c80_95 := sign_c80_95 f l x s v hf hl hx hs hv
  dsimp only [c88_95]
  positivity


theorem sign_c88_96 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_96 f l x s v := by
  have h_c80_96 := sign_c80_96 f l x s v hf hl hx hs hv
  dsimp only [c88_96]
  positivity


theorem sign_c88_97 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_97 f l x s v := by
  have h_c80_97 := sign_c80_97 f l x s v hf hl hx hs hv
  dsimp only [c88_97]
  positivity


theorem sign_c88_98 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_98 f l x s v := by
  have h_c80_98 := sign_c80_98 f l x s v hf hl hx hs hv
  dsimp only [c88_98]
  positivity


theorem sign_c88_99 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_99 f l x s v := by
  have h_c80_99 := sign_c80_99 f l x s v hf hl hx hs hv
  dsimp only [c88_99]
  positivity


theorem sign_c88_100 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_100 f l x s v := by
  have h_c80_100 := sign_c80_100 f l x s v hf hl hx hs hv
  dsimp only [c88_100]
  positivity


theorem sign_c88_101 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_101 f l x s v := by
  have h_c80_101 := sign_c80_101 f l x s v hf hl hx hs hv
  dsimp only [c88_101]
  positivity


theorem sign_c88_102 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_102 f l x s v := by
  have h_c80_102 := sign_c80_102 f l x s v hf hl hx hs hv
  dsimp only [c88_102]
  positivity


theorem sign_c88_103 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_103 f l x s v := by
  have h_c80_103 := sign_c80_103 f l x s v hf hl hx hs hv
  dsimp only [c88_103]
  positivity


theorem sign_c88_104 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_104 f l x s v := by
  have h_c80_104 := sign_c80_104 f l x s v hf hl hx hs hv
  dsimp only [c88_104]
  positivity


theorem sign_c88_105 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_105 f l x s v := by
  have h_c80_105 := sign_c80_105 f l x s v hf hl hx hs hv
  dsimp only [c88_105]
  positivity


theorem sign_c88_106 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_106 f l x s v := by
  have h_c80_106 := sign_c80_106 f l x s v hf hl hx hs hv
  dsimp only [c88_106]
  positivity


theorem sign_c88_107 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_107 f l x s v := by
  have h_c80_107 := sign_c80_107 f l x s v hf hl hx hs hv
  dsimp only [c88_107]
  positivity


theorem sign_c88_108 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_108 f l x s v := by
  have h_c80_108 := sign_c80_108 f l x s v hf hl hx hs hv
  dsimp only [c88_108]
  positivity


theorem sign_c88_109 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_109 f l x s v := by
  have h_c80_109 := sign_c80_109 f l x s v hf hl hx hs hv
  dsimp only [c88_109]
  positivity


theorem sign_c88_110 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_110 f l x s v := by
  have h_c80_110 := sign_c80_110 f l x s v hf hl hx hs hv
  dsimp only [c88_110]
  positivity


theorem sign_c88_111 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_111 f l x s v := by
  have h_c80_111 := sign_c80_111 f l x s v hf hl hx hs hv
  dsimp only [c88_111]
  positivity


theorem sign_c88_112 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_112 f l x s v := by
  have h_c80_112 := sign_c80_112 f l x s v hf hl hx hs hv
  dsimp only [c88_112]
  positivity


theorem sign_c88_113 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_113 f l x s v := by
  have h_c80_113 := sign_c80_113 f l x s v hf hl hx hs hv
  dsimp only [c88_113]
  positivity


theorem sign_c88_114 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_114 f l x s v := by
  have h_c80_114 := sign_c80_114 f l x s v hf hl hx hs hv
  dsimp only [c88_114]
  positivity


theorem sign_c88_115 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_115 f l x s v := by
  have h_c80_115 := sign_c80_115 f l x s v hf hl hx hs hv
  dsimp only [c88_115]
  positivity


theorem sign_c88_116 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_116 f l x s v := by
  have h_c80_116 := sign_c80_116 f l x s v hf hl hx hs hv
  dsimp only [c88_116]
  positivity


theorem sign_c88_117 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_117 f l x s v := by
  have h_c80_117 := sign_c80_117 f l x s v hf hl hx hs hv
  dsimp only [c88_117]
  positivity


theorem sign_c88_118 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_118 f l x s v := by
  have h_c80_118 := sign_c80_118 f l x s v hf hl hx hs hv
  dsimp only [c88_118]
  positivity


theorem sign_c88_119 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_119 f l x s v := by
  have h_c80_119 := sign_c80_119 f l x s v hf hl hx hs hv
  dsimp only [c88_119]
  positivity


theorem lowge_positive (a E f l x y z s v : ℝ) (ha:0<a) (hE:0<E) (hf:0<f) (hl:0<l) (hx:0<x) (hy:0<y) (hz:0<z) (hs:0≤s) (hv:0≤v) : 0<n88 a E f l x y z s v := by
  have h_c88_0 := sign_c88_0 f l x s v hf hl hx hs hv
  have h_c88_1 := sign_c88_1 f l x s v hf hl hx hs hv
  have h_c88_2 := sign_c88_2 f l x s v hf hl hx hs hv
  have h_c88_3 := sign_c88_3 f l x s v hf hl hx hs hv
  have h_c88_4 := sign_c88_4 f l x s v hf hl hx hs hv
  have h_c88_5 := sign_c88_5 f l x s v hf hl hx hs hv
  have h_c88_6 := sign_c88_6 f l x s v hf hl hx hs hv
  have h_c88_7 := sign_c88_7 f l x s v hf hl hx hs hv
  have h_c88_8 := sign_c88_8 f l x s v hf hl hx hs hv
  have h_c88_9 := sign_c88_9 f l x s v hf hl hx hs hv
  have h_c88_10 := sign_c88_10 f l x s v hf hl hx hs hv
  have h_c88_11 := sign_c88_11 f l x s v hf hl hx hs hv
  have h_c88_12 := sign_c88_12 f l x s v hf hl hx hs hv
  have h_c88_13 := sign_c88_13 f l x s v hf hl hx hs hv
  have h_c88_14 := sign_c88_14 f l x s v hf hl hx hs hv
  have h_c88_15 := sign_c88_15 f l x s v hf hl hx hs hv
  have h_c88_16 := sign_c88_16 f l x s v hf hl hx hs hv
  have h_c88_17 := sign_c88_17 f l x s v hf hl hx hs hv
  have h_c88_18 := sign_c88_18 f l x s v hf hl hx hs hv
  have h_c88_19 := sign_c88_19 f l x s v hf hl hx hs hv
  have h_c88_20 := sign_c88_20 f l x s v hf hl hx hs hv
  have h_c88_21 := sign_c88_21 f l x s v hf hl hx hs hv
  have h_c88_22 := sign_c88_22 f l x s v hf hl hx hs hv
  have h_c88_23 := sign_c88_23 f l x s v hf hl hx hs hv
  have h_c88_24 := sign_c88_24 f l x s v hf hl hx hs hv
  have h_c88_25 := sign_c88_25 f l x s v hf hl hx hs hv
  have h_c88_26 := sign_c88_26 f l x s v hf hl hx hs hv
  have h_c88_27 := sign_c88_27 f l x s v hf hl hx hs hv
  have h_c88_28 := sign_c88_28 f l x s v hf hl hx hs hv
  have h_c88_29 := sign_c88_29 f l x s v hf hl hx hs hv
  have h_c88_30 := sign_c88_30 f l x s v hf hl hx hs hv
  have h_c88_31 := sign_c88_31 f l x s v hf hl hx hs hv
  have h_c88_32 := sign_c88_32 f l x s v hf hl hx hs hv
  have h_c88_33 := sign_c88_33 f l x s v hf hl hx hs hv
  have h_c88_34 := sign_c88_34 f l x s v hf hl hx hs hv
  have h_c88_35 := sign_c88_35 f l x s v hf hl hx hs hv
  have h_c88_36 := sign_c88_36 f l x s v hf hl hx hs hv
  have h_c88_37 := sign_c88_37 f l x s v hf hl hx hs hv
  have h_c88_38 := sign_c88_38 f l x s v hf hl hx hs hv
  have h_c88_39 := sign_c88_39 f l x s v hf hl hx hs hv
  have h_c88_40 := sign_c88_40 f l x s v hf hl hx hs hv
  have h_c88_41 := sign_c88_41 f l x s v hf hl hx hs hv
  have h_c88_42 := sign_c88_42 f l x s v hf hl hx hs hv
  have h_c88_43 := sign_c88_43 f l x s v hf hl hx hs hv
  have h_c88_44 := sign_c88_44 f l x s v hf hl hx hs hv
  have h_c88_45 := sign_c88_45 f l x s v hf hl hx hs hv
  have h_c88_46 := sign_c88_46 f l x s v hf hl hx hs hv
  have h_c88_47 := sign_c88_47 f l x s v hf hl hx hs hv
  have h_c88_48 := sign_c88_48 f l x s v hf hl hx hs hv
  have h_c88_49 := sign_c88_49 f l x s v hf hl hx hs hv
  have h_c88_50 := sign_c88_50 f l x s v hf hl hx hs hv
  have h_c88_51 := sign_c88_51 f l x s v hf hl hx hs hv
  have h_c88_52 := sign_c88_52 f l x s v hf hl hx hs hv
  have h_c88_53 := sign_c88_53 f l x s v hf hl hx hs hv
  have h_c88_54 := sign_c88_54 f l x s v hf hl hx hs hv
  have h_c88_55 := sign_c88_55 f l x s v hf hl hx hs hv
  have h_c88_56 := sign_c88_56 f l x s v hf hl hx hs hv
  have h_c88_57 := sign_c88_57 f l x s v hf hl hx hs hv
  have h_c88_58 := sign_c88_58 f l x s v hf hl hx hs hv
  have h_c88_59 := sign_c88_59 f l x s v hf hl hx hs hv
  have h_c88_60 := sign_c88_60 f l x s v hf hl hx hs hv
  have h_c88_61 := sign_c88_61 f l x s v hf hl hx hs hv
  have h_c88_62 := sign_c88_62 f l x s v hf hl hx hs hv
  have h_c88_63 := sign_c88_63 f l x s v hf hl hx hs hv
  have h_c88_64 := sign_c88_64 f l x s v hf hl hx hs hv
  have h_c88_65 := sign_c88_65 f l x s v hf hl hx hs hv
  have h_c88_66 := sign_c88_66 f l x s v hf hl hx hs hv
  have h_c88_67 := sign_c88_67 f l x s v hf hl hx hs hv
  have h_c88_68 := sign_c88_68 f l x s v hf hl hx hs hv
  have h_c88_69 := sign_c88_69 f l x s v hf hl hx hs hv
  have h_c88_70 := sign_c88_70 f l x s v hf hl hx hs hv
  have h_c88_71 := sign_c88_71 f l x s v hf hl hx hs hv
  have h_c88_72 := sign_c88_72 f l x s v hf hl hx hs hv
  have h_c88_73 := sign_c88_73 f l x s v hf hl hx hs hv
  have h_c88_74 := sign_c88_74 f l x s v hf hl hx hs hv
  have h_c88_75 := sign_c88_75 f l x s v hf hl hx hs hv
  have h_c88_76 := sign_c88_76 f l x s v hf hl hx hs hv
  have h_c88_77 := sign_c88_77 f l x s v hf hl hx hs hv
  have h_c88_78 := sign_c88_78 f l x s v hf hl hx hs hv
  have h_c88_79 := sign_c88_79 f l x s v hf hl hx hs hv
  have h_c88_80 := sign_c88_80 f l x s v hf hl hx hs hv
  have h_c88_81 := sign_c88_81 f l x s v hf hl hx hs hv
  have h_c88_82 := sign_c88_82 f l x s v hf hl hx hs hv
  have h_c88_83 := sign_c88_83 f l x s v hf hl hx hs hv
  have h_c88_84 := sign_c88_84 f l x s v hf hl hx hs hv
  have h_c88_85 := sign_c88_85 f l x s v hf hl hx hs hv
  have h_c88_86 := sign_c88_86 f l x s v hf hl hx hs hv
  have h_c88_87 := sign_c88_87 f l x s v hf hl hx hs hv
  have h_c88_88 := sign_c88_88 f l x s v hf hl hx hs hv
  have h_c88_89 := sign_c88_89 f l x s v hf hl hx hs hv
  have h_c88_90 := sign_c88_90 f l x s v hf hl hx hs hv
  have h_c88_91 := sign_c88_91 f l x s v hf hl hx hs hv
  have h_c88_92 := sign_c88_92 f l x s v hf hl hx hs hv
  have h_c88_93 := sign_c88_93 f l x s v hf hl hx hs hv
  have h_c88_94 := sign_c88_94 f l x s v hf hl hx hs hv
  have h_c88_95 := sign_c88_95 f l x s v hf hl hx hs hv
  have h_c88_96 := sign_c88_96 f l x s v hf hl hx hs hv
  have h_c88_97 := sign_c88_97 f l x s v hf hl hx hs hv
  have h_c88_98 := sign_c88_98 f l x s v hf hl hx hs hv
  have h_c88_99 := sign_c88_99 f l x s v hf hl hx hs hv
  have h_c88_100 := sign_c88_100 f l x s v hf hl hx hs hv
  have h_c88_101 := sign_c88_101 f l x s v hf hl hx hs hv
  have h_c88_102 := sign_c88_102 f l x s v hf hl hx hs hv
  have h_c88_103 := sign_c88_103 f l x s v hf hl hx hs hv
  have h_c88_104 := sign_c88_104 f l x s v hf hl hx hs hv
  have h_c88_105 := sign_c88_105 f l x s v hf hl hx hs hv
  have h_c88_106 := sign_c88_106 f l x s v hf hl hx hs hv
  have h_c88_107 := sign_c88_107 f l x s v hf hl hx hs hv
  have h_c88_108 := sign_c88_108 f l x s v hf hl hx hs hv
  have h_c88_109 := sign_c88_109 f l x s v hf hl hx hs hv
  have h_c88_110 := sign_c88_110 f l x s v hf hl hx hs hv
  have h_c88_111 := sign_c88_111 f l x s v hf hl hx hs hv
  have h_c88_112 := sign_c88_112 f l x s v hf hl hx hs hv
  have h_c88_113 := sign_c88_113 f l x s v hf hl hx hs hv
  have h_c88_114 := sign_c88_114 f l x s v hf hl hx hs hv
  have h_c88_115 := sign_c88_115 f l x s v hf hl hx hs hv
  have h_c88_116 := sign_c88_116 f l x s v hf hl hx hs hv
  have h_c88_117 := sign_c88_117 f l x s v hf hl hx hs hv
  have h_c88_118 := sign_c88_118 f l x s v hf hl hx hs hv
  have h_c88_119 := sign_c88_119 f l x s v hf hl hx hs hv
  rw [n88_eq]
  unfold p88
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
