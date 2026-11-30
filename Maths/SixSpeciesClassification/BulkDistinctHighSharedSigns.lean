import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientComposition6

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation0

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation1

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation2

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation3

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation4

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation5

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation6

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation7

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation8

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation9

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation10

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation11

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation12

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation13

import Maths.SixSpeciesClassification.BulkDistinctHighSharedSignsCancellation14

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c0_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c0_0 f g l u s := by
  dsimp only [c0_0]
  positivity


theorem sign_c1_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c1_0 f g l u s := by
  dsimp only [c1_0]
  positivity


theorem sign_b2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b2 f g l u s := by
  dsimp only [b2]
  positivity


theorem sign_b3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b3 f g l u s := by
  dsimp only [b3]
  positivity


theorem sign_b4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b4 f g l u s := by
  dsimp only [b4]
  positivity


theorem sign_b5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b5 f g l u s := by
  dsimp only [b5]
  positivity


theorem sign_c6_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c6_0 f g l u s := by
  dsimp only [c6_0]
  positivity


theorem sign_b7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤b7 f g l u s := by
  dsimp only [b7]
  positivity


theorem sign_c8_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c8_0 f g l u s := by
  dsimp only [c8_0]
  positivity


theorem sign_b9 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b9 f g l u s := by
  dsimp only [b9]
  positivity


theorem sign_c10_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c10_0 f g l u s := by
  have h_b9 := sign_b9 f g l u s hf hg hl hu hs
  dsimp only [c10_0]
  positivity


theorem sign_c10_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c10_1 f g l u s := by
  have h_c1_0 := sign_c1_0 f g l u s hf hg hl hu hs
  dsimp only [c10_1]
  positivity


theorem sign_b11 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b11 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_b9 := sign_b9 f g l u s hf hg hl hu hs
  dsimp only [b11]
  positivity


theorem sign_b12 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b12 f g l u s := by
  have h_b5 := sign_b5 f g l u s hf hg hl hu hs
  have h_b9 := sign_b9 f g l u s hf hg hl hu hs
  dsimp only [b12]
  positivity


theorem sign_b13 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b13 f g l u s := by
  have h_b7 := sign_b7 f g l u s hf hg hl hu hs
  have h_b9 := sign_b9 f g l u s hf hg hl hu hs
  dsimp only [b13]
  positivity


theorem sign_b14 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b14 f g l u s := by
  have h_b3 := sign_b3 f g l u s hf hg hl hu hs
  have h_b4 := sign_b4 f g l u s hf hg hl hu hs
  dsimp only [b14]
  positivity


theorem sign_b15 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b15 f g l u s := by
  have h_b11 := sign_b11 f g l u s hf hg hl hu hs
  have h_b14 := sign_b14 f g l u s hf hg hl hu hs
  dsimp only [b15]
  positivity


theorem sign_c16_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c16_0 f g l u s := by
  have h_b11 := sign_b11 f g l u s hf hg hl hu hs
  have h_c8_0 := sign_c8_0 f g l u s hf hg hl hu hs
  dsimp only [c16_0]
  positivity


theorem sign_c17_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c17_0 f g l u s := by
  have h_b15 := sign_b15 f g l u s hf hg hl hu hs
  dsimp only [c17_0]
  positivity


theorem sign_c17_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c17_1 f g l u s := by
  have h_c16_0 := sign_c16_0 f g l u s hf hg hl hu hs
  dsimp only [c17_1]
  positivity


theorem sign_c18_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c18_0 f g l u s := by
  have h_b7 := sign_b7 f g l u s hf hg hl hu hs
  dsimp only [c18_0]
  positivity


theorem sign_c18_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c18_1 f g l u s := by
  have h_c0_0 := sign_c0_0 f g l u s hf hg hl hu hs
  dsimp only [c18_1]
  positivity


theorem sign_c19_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c19_0 f g l u s := by
  have h_c17_0 := sign_c17_0 f g l u s hf hg hl hu hs
  have h_c18_0 := sign_c18_0 f g l u s hf hg hl hu hs
  dsimp only [c19_0]
  positivity


theorem sign_c19_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c19_1 f g l u s := by
  have h_c17_1 := sign_c17_1 f g l u s hf hg hl hu hs
  have h_c18_0 := sign_c18_0 f g l u s hf hg hl hu hs
  dsimp only [c19_1]
  positivity


theorem sign_c19_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c19_2 f g l u s := by
  have h_c17_0 := sign_c17_0 f g l u s hf hg hl hu hs
  have h_c18_1 := sign_c18_1 f g l u s hf hg hl hu hs
  dsimp only [c19_2]
  positivity


theorem sign_c19_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c19_3 f g l u s := by
  have h_c17_1 := sign_c17_1 f g l u s hf hg hl hu hs
  have h_c18_1 := sign_c18_1 f g l u s hf hg hl hu hs
  dsimp only [c19_3]
  positivity


theorem sign_b20 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b20 f g l u s := by
  have h_b11 := sign_b11 f g l u s hf hg hl hu hs
  have h_b4 := sign_b4 f g l u s hf hg hl hu hs
  dsimp only [b20]
  positivity


theorem sign_b21 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b21 f g l u s := by
  have h_b13 := sign_b13 f g l u s hf hg hl hu hs
  have h_b20 := sign_b20 f g l u s hf hg hl hu hs
  dsimp only [b21]
  positivity


theorem sign_c22_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c22_0 f g l u s := by
  have h_b21 := sign_b21 f g l u s hf hg hl hu hs
  have h_c19_0 := sign_c19_0 f g l u s hf hg hl hu hs
  dsimp only [c22_0]
  positivity


theorem sign_c22_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c22_1 f g l u s := by
  have h_c19_1 := sign_c19_1 f g l u s hf hg hl hu hs
  dsimp only [c22_1]
  positivity


theorem sign_c22_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c22_2 f g l u s := by
  have h_c19_2 := sign_c19_2 f g l u s hf hg hl hu hs
  dsimp only [c22_2]
  positivity


theorem sign_c22_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c22_3 f g l u s := by
  have h_c19_3 := sign_c19_3 f g l u s hf hg hl hu hs
  dsimp only [c22_3]
  positivity


theorem sign_c23_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c23_0 f g l u s := by
  have h_c10_0 := sign_c10_0 f g l u s hf hg hl hu hs
  have h_c22_0 := sign_c22_0 f g l u s hf hg hl hu hs
  dsimp only [c23_0]
  positivity


theorem sign_c23_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c23_1 f g l u s := by
  have h_c10_0 := sign_c10_0 f g l u s hf hg hl hu hs
  have h_c22_1 := sign_c22_1 f g l u s hf hg hl hu hs
  dsimp only [c23_1]
  positivity


theorem sign_c23_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c23_2 f g l u s := by
  have h_c10_1 := sign_c10_1 f g l u s hf hg hl hu hs
  have h_c22_0 := sign_c22_0 f g l u s hf hg hl hu hs
  dsimp only [c23_2]
  positivity


theorem sign_c23_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c23_3 f g l u s := by
  have h_c10_1 := sign_c10_1 f g l u s hf hg hl hu hs
  have h_c22_1 := sign_c22_1 f g l u s hf hg hl hu hs
  dsimp only [c23_3]
  positivity


theorem sign_c23_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c23_4 f g l u s := by
  have h_c10_0 := sign_c10_0 f g l u s hf hg hl hu hs
  have h_c22_2 := sign_c22_2 f g l u s hf hg hl hu hs
  dsimp only [c23_4]
  positivity


theorem sign_c23_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c23_5 f g l u s := by
  have h_c10_0 := sign_c10_0 f g l u s hf hg hl hu hs
  have h_c22_3 := sign_c22_3 f g l u s hf hg hl hu hs
  dsimp only [c23_5]
  positivity


theorem sign_c23_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c23_6 f g l u s := by
  have h_c10_1 := sign_c10_1 f g l u s hf hg hl hu hs
  have h_c22_2 := sign_c22_2 f g l u s hf hg hl hu hs
  dsimp only [c23_6]
  positivity


theorem sign_c23_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c23_7 f g l u s := by
  have h_c10_1 := sign_c10_1 f g l u s hf hg hl hu hs
  have h_c22_3 := sign_c22_3 f g l u s hf hg hl hu hs
  dsimp only [c23_7]
  positivity


theorem sign_c24_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c24_0 f g l u s := by
  have h_b11 := sign_b11 f g l u s hf hg hl hu hs
  have h_c6_0 := sign_c6_0 f g l u s hf hg hl hu hs
  dsimp only [c24_0]
  positivity


theorem sign_c25_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c25_0 f g l u s := by
  have h_b13 := sign_b13 f g l u s hf hg hl hu hs
  have h_c24_0 := sign_c24_0 f g l u s hf hg hl hu hs
  dsimp only [c25_0]
  positivity


theorem sign_c26_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c26_0 f g l u s := by
  have h_c23_0 := sign_c23_0 f g l u s hf hg hl hu hs
  dsimp only [c26_0]
  positivity


theorem sign_c26_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c26_1 f g l u s := by
  have h_c23_1 := sign_c23_1 f g l u s hf hg hl hu hs
  dsimp only [c26_1]
  positivity


theorem sign_c26_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c26_2 f g l u s := by
  have h_c23_2 := sign_c23_2 f g l u s hf hg hl hu hs
  dsimp only [c26_2]
  positivity


theorem sign_c26_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c26_3 f g l u s := by
  have h_c23_3 := sign_c23_3 f g l u s hf hg hl hu hs
  dsimp only [c26_3]
  positivity


theorem sign_c26_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c26_4 f g l u s := by
  have h_c25_0 := sign_c25_0 f g l u s hf hg hl hu hs
  dsimp only [c26_4]
  positivity


theorem sign_c26_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c26_5 f g l u s := by
  have h_c23_4 := sign_c23_4 f g l u s hf hg hl hu hs
  dsimp only [c26_5]
  positivity


theorem sign_c26_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c26_6 f g l u s := by
  have h_c23_5 := sign_c23_5 f g l u s hf hg hl hu hs
  dsimp only [c26_6]
  positivity


theorem sign_c26_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c26_7 f g l u s := by
  have h_c23_6 := sign_c23_6 f g l u s hf hg hl hu hs
  dsimp only [c26_7]
  positivity


theorem sign_c26_8 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c26_8 f g l u s := by
  have h_c23_7 := sign_c23_7 f g l u s hf hg hl hu hs
  dsimp only [c26_8]
  positivity


theorem sign_c27_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c27_0 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c26_0 := sign_c26_0 f g l u s hf hg hl hu hs
  dsimp only [c27_0]
  positivity


theorem sign_c27_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c27_1 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c26_1 := sign_c26_1 f g l u s hf hg hl hu hs
  dsimp only [c27_1]
  positivity


theorem sign_c27_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c27_2 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c26_2 := sign_c26_2 f g l u s hf hg hl hu hs
  dsimp only [c27_2]
  positivity


theorem sign_c27_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c27_3 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c26_3 := sign_c26_3 f g l u s hf hg hl hu hs
  dsimp only [c27_3]
  positivity


theorem sign_c27_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c27_4 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c26_4 := sign_c26_4 f g l u s hf hg hl hu hs
  dsimp only [c27_4]
  positivity


theorem sign_c27_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c27_5 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c26_5 := sign_c26_5 f g l u s hf hg hl hu hs
  dsimp only [c27_5]
  positivity


theorem sign_c27_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c27_6 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c26_6 := sign_c26_6 f g l u s hf hg hl hu hs
  dsimp only [c27_6]
  positivity


theorem sign_c27_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c27_7 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c26_7 := sign_c26_7 f g l u s hf hg hl hu hs
  dsimp only [c27_7]
  positivity


theorem sign_c27_8 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c27_8 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c26_8 := sign_c26_8 f g l u s hf hg hl hu hs
  dsimp only [c27_8]
  positivity


theorem sign_c31_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c31_1 f g l u s := by
  have h_c27_1 := sign_c27_1 f g l u s hf hg hl hu hs
  dsimp only [c31_1]
  positivity


theorem sign_c31_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c31_2 f g l u s := by
  have h_c27_2 := sign_c27_2 f g l u s hf hg hl hu hs
  dsimp only [c31_2]
  positivity


theorem sign_c31_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c31_3 f g l u s := by
  have h_c27_3 := sign_c27_3 f g l u s hf hg hl hu hs
  dsimp only [c31_3]
  positivity


theorem sign_c31_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c31_4 f g l u s := by
  have h_c27_4 := sign_c27_4 f g l u s hf hg hl hu hs
  dsimp only [c31_4]
  positivity


theorem sign_c31_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c31_5 f g l u s := by
  have h_c27_5 := sign_c27_5 f g l u s hf hg hl hu hs
  dsimp only [c31_5]
  positivity


theorem sign_c31_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c31_6 f g l u s := by
  have h_c27_6 := sign_c27_6 f g l u s hf hg hl hu hs
  dsimp only [c31_6]
  positivity


theorem sign_c31_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c31_7 f g l u s := by
  have h_c27_7 := sign_c27_7 f g l u s hf hg hl hu hs
  dsimp only [c31_7]
  positivity


theorem sign_c31_8 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c31_8 f g l u s := by
  have h_c27_8 := sign_c27_8 f g l u s hf hg hl hu hs
  dsimp only [c31_8]
  positivity


theorem sign_c32_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c32_0 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c10_0 := sign_c10_0 f g l u s hf hg hl hu hs
  dsimp only [c32_0]
  positivity


theorem sign_c32_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c32_1 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c10_1 := sign_c10_1 f g l u s hf hg hl hu hs
  dsimp only [c32_1]
  positivity


theorem sign_c33_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c33_0 f g l u s := by
  have h_c22_0 := sign_c22_0 f g l u s hf hg hl hu hs
  have h_c32_0 := sign_c32_0 f g l u s hf hg hl hu hs
  dsimp only [c33_0]
  positivity


theorem sign_c33_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c33_1 f g l u s := by
  have h_c22_1 := sign_c22_1 f g l u s hf hg hl hu hs
  have h_c32_0 := sign_c32_0 f g l u s hf hg hl hu hs
  dsimp only [c33_1]
  positivity


theorem sign_c33_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c33_2 f g l u s := by
  have h_c22_0 := sign_c22_0 f g l u s hf hg hl hu hs
  have h_c32_1 := sign_c32_1 f g l u s hf hg hl hu hs
  dsimp only [c33_2]
  positivity


theorem sign_c33_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c33_3 f g l u s := by
  have h_c22_1 := sign_c22_1 f g l u s hf hg hl hu hs
  have h_c32_1 := sign_c32_1 f g l u s hf hg hl hu hs
  dsimp only [c33_3]
  positivity


theorem sign_c33_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c33_4 f g l u s := by
  have h_c22_2 := sign_c22_2 f g l u s hf hg hl hu hs
  have h_c32_0 := sign_c32_0 f g l u s hf hg hl hu hs
  dsimp only [c33_4]
  positivity


theorem sign_c33_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c33_5 f g l u s := by
  have h_c22_3 := sign_c22_3 f g l u s hf hg hl hu hs
  have h_c32_0 := sign_c32_0 f g l u s hf hg hl hu hs
  dsimp only [c33_5]
  positivity


theorem sign_c33_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c33_6 f g l u s := by
  have h_c22_2 := sign_c22_2 f g l u s hf hg hl hu hs
  have h_c32_1 := sign_c32_1 f g l u s hf hg hl hu hs
  dsimp only [c33_6]
  positivity


theorem sign_c33_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c33_7 f g l u s := by
  have h_c22_3 := sign_c22_3 f g l u s hf hg hl hu hs
  have h_c32_1 := sign_c32_1 f g l u s hf hg hl hu hs
  dsimp only [c33_7]
  positivity


theorem sign_c34_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c34_0 f g l u s := by
  have h_c33_0 := sign_c33_0 f g l u s hf hg hl hu hs
  dsimp only [c34_0]
  positivity


theorem sign_c34_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c34_1 f g l u s := by
  have h_c33_1 := sign_c33_1 f g l u s hf hg hl hu hs
  dsimp only [c34_1]
  positivity


theorem sign_c34_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c34_2 f g l u s := by
  have h_c33_2 := sign_c33_2 f g l u s hf hg hl hu hs
  dsimp only [c34_2]
  positivity


theorem sign_c34_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c34_3 f g l u s := by
  have h_c33_3 := sign_c33_3 f g l u s hf hg hl hu hs
  dsimp only [c34_3]
  positivity


theorem sign_c34_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c34_4 f g l u s := by
  have h_c25_0 := sign_c25_0 f g l u s hf hg hl hu hs
  dsimp only [c34_4]
  positivity


theorem sign_c34_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c34_5 f g l u s := by
  have h_c33_4 := sign_c33_4 f g l u s hf hg hl hu hs
  dsimp only [c34_5]
  positivity


theorem sign_c34_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c34_6 f g l u s := by
  have h_c33_5 := sign_c33_5 f g l u s hf hg hl hu hs
  dsimp only [c34_6]
  positivity


theorem sign_c34_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c34_7 f g l u s := by
  have h_c33_6 := sign_c33_6 f g l u s hf hg hl hu hs
  dsimp only [c34_7]
  positivity


theorem sign_c34_8 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c34_8 f g l u s := by
  have h_c33_7 := sign_c33_7 f g l u s hf hg hl hu hs
  dsimp only [c34_8]
  positivity


theorem sign_c35_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c35_0 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_c34_0 := sign_c34_0 f g l u s hf hg hl hu hs
  dsimp only [c35_0]
  positivity


theorem sign_c35_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c35_1 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_c34_1 := sign_c34_1 f g l u s hf hg hl hu hs
  dsimp only [c35_1]
  positivity


theorem sign_c35_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c35_2 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_c34_2 := sign_c34_2 f g l u s hf hg hl hu hs
  dsimp only [c35_2]
  positivity


theorem sign_c35_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c35_3 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_c34_3 := sign_c34_3 f g l u s hf hg hl hu hs
  dsimp only [c35_3]
  positivity


theorem sign_c35_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c35_4 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_c34_4 := sign_c34_4 f g l u s hf hg hl hu hs
  dsimp only [c35_4]
  positivity


theorem sign_c35_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c35_5 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_c34_5 := sign_c34_5 f g l u s hf hg hl hu hs
  dsimp only [c35_5]
  positivity


theorem sign_c35_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c35_6 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_c34_6 := sign_c34_6 f g l u s hf hg hl hu hs
  dsimp only [c35_6]
  positivity


theorem sign_c35_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c35_7 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_c34_7 := sign_c34_7 f g l u s hf hg hl hu hs
  dsimp only [c35_7]
  positivity


theorem sign_c35_8 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c35_8 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_c34_8 := sign_c34_8 f g l u s hf hg hl hu hs
  dsimp only [c35_8]
  positivity


theorem sign_c36_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c36_0 f g l u s := by
  have h_c27_0 := sign_c27_0 f g l u s hf hg hl hu hs
  have h_c35_0 := sign_c35_0 f g l u s hf hg hl hu hs
  dsimp only [c36_0]
  positivity


theorem sign_c36_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c36_1 f g l u s := by
  have h_c27_1 := sign_c27_1 f g l u s hf hg hl hu hs
  have h_c35_1 := sign_c35_1 f g l u s hf hg hl hu hs
  dsimp only [c36_1]
  positivity


theorem sign_c36_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c36_2 f g l u s := by
  have h_c27_2 := sign_c27_2 f g l u s hf hg hl hu hs
  have h_c35_2 := sign_c35_2 f g l u s hf hg hl hu hs
  dsimp only [c36_2]
  positivity


theorem sign_c36_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c36_3 f g l u s := by
  have h_c27_3 := sign_c27_3 f g l u s hf hg hl hu hs
  have h_c35_3 := sign_c35_3 f g l u s hf hg hl hu hs
  dsimp only [c36_3]
  positivity


theorem sign_c36_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c36_4 f g l u s := by
  have h_c27_4 := sign_c27_4 f g l u s hf hg hl hu hs
  have h_c35_4 := sign_c35_4 f g l u s hf hg hl hu hs
  dsimp only [c36_4]
  positivity


theorem sign_c36_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c36_5 f g l u s := by
  have h_c27_5 := sign_c27_5 f g l u s hf hg hl hu hs
  have h_c35_5 := sign_c35_5 f g l u s hf hg hl hu hs
  dsimp only [c36_5]
  positivity


theorem sign_c36_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c36_6 f g l u s := by
  have h_c27_6 := sign_c27_6 f g l u s hf hg hl hu hs
  have h_c35_6 := sign_c35_6 f g l u s hf hg hl hu hs
  dsimp only [c36_6]
  positivity


theorem sign_c36_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c36_7 f g l u s := by
  have h_c27_7 := sign_c27_7 f g l u s hf hg hl hu hs
  have h_c35_7 := sign_c35_7 f g l u s hf hg hl hu hs
  dsimp only [c36_7]
  positivity


theorem sign_c36_8 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c36_8 f g l u s := by
  have h_c27_8 := sign_c27_8 f g l u s hf hg hl hu hs
  have h_c35_8 := sign_c35_8 f g l u s hf hg hl hu hs
  dsimp only [c36_8]
  positivity


theorem sign_b37 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b37 f g l u s := by
  have h_b3 := sign_b3 f g l u s hf hg hl hu hs
  have h_b5 := sign_b5 f g l u s hf hg hl hu hs
  dsimp only [b37]
  positivity


theorem sign_c38_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c38_0 f g l u s := by
  have h_b37 := sign_b37 f g l u s hf hg hl hu hs
  have h_c22_0 := sign_c22_0 f g l u s hf hg hl hu hs
  dsimp only [c38_0]
  positivity


theorem sign_c38_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c38_1 f g l u s := by
  have h_b37 := sign_b37 f g l u s hf hg hl hu hs
  have h_c22_1 := sign_c22_1 f g l u s hf hg hl hu hs
  dsimp only [c38_1]
  positivity


theorem sign_c38_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c38_2 f g l u s := by
  have h_b37 := sign_b37 f g l u s hf hg hl hu hs
  have h_c22_2 := sign_c22_2 f g l u s hf hg hl hu hs
  dsimp only [c38_2]
  positivity


theorem sign_c38_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c38_3 f g l u s := by
  have h_b37 := sign_b37 f g l u s hf hg hl hu hs
  have h_c22_3 := sign_c22_3 f g l u s hf hg hl hu hs
  dsimp only [c38_3]
  positivity


theorem sign_c39_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c39_0 f g l u s := by
  have h_c36_0 := sign_c36_0 f g l u s hf hg hl hu hs
  have h_c38_0 := sign_c38_0 f g l u s hf hg hl hu hs
  dsimp only [c39_0]
  positivity


theorem sign_c39_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c39_1 f g l u s := by
  have h_c36_1 := sign_c36_1 f g l u s hf hg hl hu hs
  have h_c38_1 := sign_c38_1 f g l u s hf hg hl hu hs
  dsimp only [c39_1]
  positivity


theorem sign_c39_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c39_2 f g l u s := by
  have h_c36_2 := sign_c36_2 f g l u s hf hg hl hu hs
  dsimp only [c39_2]
  positivity


theorem sign_c39_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c39_3 f g l u s := by
  have h_c36_3 := sign_c36_3 f g l u s hf hg hl hu hs
  dsimp only [c39_3]
  positivity


theorem sign_c39_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c39_4 f g l u s := by
  have h_c36_4 := sign_c36_4 f g l u s hf hg hl hu hs
  dsimp only [c39_4]
  positivity


theorem sign_c39_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c39_5 f g l u s := by
  have h_c36_5 := sign_c36_5 f g l u s hf hg hl hu hs
  have h_c38_2 := sign_c38_2 f g l u s hf hg hl hu hs
  dsimp only [c39_5]
  positivity


theorem sign_c39_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c39_6 f g l u s := by
  have h_c36_6 := sign_c36_6 f g l u s hf hg hl hu hs
  have h_c38_3 := sign_c38_3 f g l u s hf hg hl hu hs
  dsimp only [c39_6]
  positivity


theorem sign_c39_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c39_7 f g l u s := by
  have h_c36_7 := sign_c36_7 f g l u s hf hg hl hu hs
  dsimp only [c39_7]
  positivity


theorem sign_c39_8 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c39_8 f g l u s := by
  have h_c36_8 := sign_c36_8 f g l u s hf hg hl hu hs
  dsimp only [c39_8]
  positivity


theorem sign_c40_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c40_0 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_c10_0 := sign_c10_0 f g l u s hf hg hl hu hs
  dsimp only [c40_0]
  positivity


theorem sign_c40_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c40_1 f g l u s := by
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  have h_c10_1 := sign_c10_1 f g l u s hf hg hl hu hs
  dsimp only [c40_1]
  positivity


theorem sign_c41_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c41_0 f g l u s := by
  have h_b3 := sign_b3 f g l u s hf hg hl hu hs
  have h_c40_0 := sign_c40_0 f g l u s hf hg hl hu hs
  dsimp only [c41_0]
  positivity


theorem sign_c41_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c41_1 f g l u s := by
  have h_c40_1 := sign_c40_1 f g l u s hf hg hl hu hs
  dsimp only [c41_1]
  positivity


theorem sign_b59 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b59 f g l u s := by
  have h_b14 := sign_b14 f g l u s hf hg hl hu hs
  have h_b9 := sign_b9 f g l u s hf hg hl hu hs
  dsimp only [b59]
  positivity


theorem sign_b60 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b60 f g l u s := by
  have h_b11 := sign_b11 f g l u s hf hg hl hu hs
  have h_b59 := sign_b59 f g l u s hf hg hl hu hs
  dsimp only [b60]
  positivity


theorem sign_c61_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c61_0 f g l u s := by
  have h_c10_0 := sign_c10_0 f g l u s hf hg hl hu hs
  have h_c17_0 := sign_c17_0 f g l u s hf hg hl hu hs
  dsimp only [c61_0]
  positivity


theorem sign_c61_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c61_1 f g l u s := by
  have h_c10_0 := sign_c10_0 f g l u s hf hg hl hu hs
  have h_c17_1 := sign_c17_1 f g l u s hf hg hl hu hs
  dsimp only [c61_1]
  positivity


theorem sign_c61_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c61_2 f g l u s := by
  have h_c10_1 := sign_c10_1 f g l u s hf hg hl hu hs
  have h_c17_0 := sign_c17_0 f g l u s hf hg hl hu hs
  dsimp only [c61_2]
  positivity


theorem sign_c61_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c61_3 f g l u s := by
  have h_c10_1 := sign_c10_1 f g l u s hf hg hl hu hs
  have h_c17_1 := sign_c17_1 f g l u s hf hg hl hu hs
  dsimp only [c61_3]
  positivity


theorem sign_c62_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c62_0 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c61_0 := sign_c61_0 f g l u s hf hg hl hu hs
  dsimp only [c62_0]
  positivity


theorem sign_c62_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c62_1 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c61_1 := sign_c61_1 f g l u s hf hg hl hu hs
  dsimp only [c62_1]
  positivity


theorem sign_c62_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c62_2 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c61_2 := sign_c61_2 f g l u s hf hg hl hu hs
  dsimp only [c62_2]
  positivity


theorem sign_c62_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c62_3 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c61_3 := sign_c61_3 f g l u s hf hg hl hu hs
  dsimp only [c62_3]
  positivity


theorem sign_c63_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c63_0 f g l u s := by
  have h_b60 := sign_b60 f g l u s hf hg hl hu hs
  have h_c62_0 := sign_c62_0 f g l u s hf hg hl hu hs
  dsimp only [c63_0]
  positivity


theorem sign_c63_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c63_1 f g l u s := by
  have h_c62_1 := sign_c62_1 f g l u s hf hg hl hu hs
  dsimp only [c63_1]
  positivity


theorem sign_c63_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c63_2 f g l u s := by
  have h_c62_2 := sign_c62_2 f g l u s hf hg hl hu hs
  dsimp only [c63_2]
  positivity


theorem sign_c63_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c63_3 f g l u s := by
  have h_c62_3 := sign_c62_3 f g l u s hf hg hl hu hs
  dsimp only [c63_3]
  positivity


theorem sign_b64 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<b64 f g l u s := by
  have h_b11 := sign_b11 f g l u s hf hg hl hu hs
  have h_b2 := sign_b2 f g l u s hf hg hl hu hs
  dsimp only [b64]
  positivity


theorem sign_c65_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c65_0 f g l u s := by
  have h_c17_0 := sign_c17_0 f g l u s hf hg hl hu hs
  have h_c41_0 := sign_c41_0 f g l u s hf hg hl hu hs
  dsimp only [c65_0]
  positivity


theorem sign_c65_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c65_1 f g l u s := by
  have h_c17_1 := sign_c17_1 f g l u s hf hg hl hu hs
  have h_c41_0 := sign_c41_0 f g l u s hf hg hl hu hs
  dsimp only [c65_1]
  positivity


theorem sign_c65_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c65_2 f g l u s := by
  have h_c17_0 := sign_c17_0 f g l u s hf hg hl hu hs
  have h_c41_1 := sign_c41_1 f g l u s hf hg hl hu hs
  dsimp only [c65_2]
  positivity


theorem sign_c65_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c65_3 f g l u s := by
  have h_c17_1 := sign_c17_1 f g l u s hf hg hl hu hs
  have h_c41_1 := sign_c41_1 f g l u s hf hg hl hu hs
  dsimp only [c65_3]
  positivity


theorem sign_c66_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c66_0 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c65_0 := sign_c65_0 f g l u s hf hg hl hu hs
  dsimp only [c66_0]
  positivity


theorem sign_c66_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c66_1 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c65_1 := sign_c65_1 f g l u s hf hg hl hu hs
  dsimp only [c66_1]
  positivity


theorem sign_c66_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c66_2 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c65_2 := sign_c65_2 f g l u s hf hg hl hu hs
  dsimp only [c66_2]
  positivity


theorem sign_c66_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c66_3 f g l u s := by
  have h_b12 := sign_b12 f g l u s hf hg hl hu hs
  have h_c65_3 := sign_c65_3 f g l u s hf hg hl hu hs
  dsimp only [c66_3]
  positivity


theorem sign_c67_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c67_0 f g l u s := by
  have h_b64 := sign_b64 f g l u s hf hg hl hu hs
  have h_c66_0 := sign_c66_0 f g l u s hf hg hl hu hs
  dsimp only [c67_0]
  positivity


theorem sign_c67_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c67_1 f g l u s := by
  have h_c66_1 := sign_c66_1 f g l u s hf hg hl hu hs
  dsimp only [c67_1]
  positivity


theorem sign_c67_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c67_2 f g l u s := by
  have h_c66_2 := sign_c66_2 f g l u s hf hg hl hu hs
  dsimp only [c67_2]
  positivity


theorem sign_c67_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c67_3 f g l u s := by
  have h_c66_3 := sign_c66_3 f g l u s hf hg hl hu hs
  dsimp only [c67_3]
  positivity


theorem sign_c68_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c68_0 f g l u s := by
  have h_b5 := sign_b5 f g l u s hf hg hl hu hs
  have h_c10_0 := sign_c10_0 f g l u s hf hg hl hu hs
  dsimp only [c68_0]
  positivity


theorem sign_c68_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c68_1 f g l u s := by
  have h_b5 := sign_b5 f g l u s hf hg hl hu hs
  have h_c10_1 := sign_c10_1 f g l u s hf hg hl hu hs
  dsimp only [c68_1]
  positivity


theorem sign_c69_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c69_1 f g l u s := by
  have h_c17_1 := sign_c17_1 f g l u s hf hg hl hu hs
  have h_c68_0 := sign_c68_0 f g l u s hf hg hl hu hs
  dsimp only [c69_1]
  positivity


theorem sign_c69_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c69_2 f g l u s := by
  have h_c17_0 := sign_c17_0 f g l u s hf hg hl hu hs
  have h_c68_1 := sign_c68_1 f g l u s hf hg hl hu hs
  dsimp only [c69_2]
  positivity


theorem sign_c69_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c69_3 f g l u s := by
  have h_c17_1 := sign_c17_1 f g l u s hf hg hl hu hs
  have h_c68_1 := sign_c68_1 f g l u s hf hg hl hu hs
  dsimp only [c69_3]
  positivity


theorem sign_c70_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c70_1 f g l u s := by
  have h_c31_1 := sign_c31_1 f g l u s hf hg hl hu hs
  have h_c69_1 := sign_c69_1 f g l u s hf hg hl hu hs
  dsimp only [c70_1]
  positivity


theorem sign_c70_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c70_2 f g l u s := by
  have h_c31_2 := sign_c31_2 f g l u s hf hg hl hu hs
  have h_c69_2 := sign_c69_2 f g l u s hf hg hl hu hs
  dsimp only [c70_2]
  positivity


theorem sign_c70_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c70_3 f g l u s := by
  have h_c31_3 := sign_c31_3 f g l u s hf hg hl hu hs
  have h_c69_3 := sign_c69_3 f g l u s hf hg hl hu hs
  dsimp only [c70_3]
  positivity


theorem sign_c70_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c70_4 f g l u s := by
  have h_c31_4 := sign_c31_4 f g l u s hf hg hl hu hs
  dsimp only [c70_4]
  positivity


theorem sign_c70_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c70_5 f g l u s := by
  have h_c31_5 := sign_c31_5 f g l u s hf hg hl hu hs
  dsimp only [c70_5]
  positivity


theorem sign_c70_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c70_6 f g l u s := by
  have h_c31_6 := sign_c31_6 f g l u s hf hg hl hu hs
  dsimp only [c70_6]
  positivity


theorem sign_c70_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c70_7 f g l u s := by
  have h_c31_7 := sign_c31_7 f g l u s hf hg hl hu hs
  dsimp only [c70_7]
  positivity


theorem sign_c70_8 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c70_8 f g l u s := by
  have h_c31_8 := sign_c31_8 f g l u s hf hg hl hu hs
  dsimp only [c70_8]
  positivity


theorem sign_c71_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_0 f g l u s := by
  have h_c39_0 := sign_c39_0 f g l u s hf hg hl hu hs
  have h_c70_0 := sign_c70_0 f g l u s hf hg hl hu hs
  dsimp only [c71_0]
  positivity


theorem sign_c71_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_1 f g l u s := by
  have h_c39_0 := sign_c39_0 f g l u s hf hg hl hu hs
  have h_c39_1 := sign_c39_1 f g l u s hf hg hl hu hs
  have h_c70_0 := sign_c70_0 f g l u s hf hg hl hu hs
  have h_c70_1 := sign_c70_1 f g l u s hf hg hl hu hs
  dsimp only [c71_1]
  positivity


theorem sign_c71_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c71_2 f g l u s := by
  have h_c39_1 := sign_c39_1 f g l u s hf hg hl hu hs
  have h_c70_1 := sign_c70_1 f g l u s hf hg hl hu hs
  dsimp only [c71_2]
  positivity


theorem sign_c71_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_3 f g l u s := by
  have h_c39_0 := sign_c39_0 f g l u s hf hg hl hu hs
  have h_c39_2 := sign_c39_2 f g l u s hf hg hl hu hs
  have h_c70_0 := sign_c70_0 f g l u s hf hg hl hu hs
  have h_c70_2 := sign_c70_2 f g l u s hf hg hl hu hs
  dsimp only [c71_3]
  positivity


theorem sign_c71_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_4 f g l u s := by
  have h_c39_0 := sign_c39_0 f g l u s hf hg hl hu hs
  have h_c39_1 := sign_c39_1 f g l u s hf hg hl hu hs
  have h_c39_2 := sign_c39_2 f g l u s hf hg hl hu hs
  have h_c39_3 := sign_c39_3 f g l u s hf hg hl hu hs
  have h_c70_0 := sign_c70_0 f g l u s hf hg hl hu hs
  have h_c70_1 := sign_c70_1 f g l u s hf hg hl hu hs
  have h_c70_2 := sign_c70_2 f g l u s hf hg hl hu hs
  have h_c70_3 := sign_c70_3 f g l u s hf hg hl hu hs
  dsimp only [c71_4]
  positivity


theorem sign_c71_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c71_5 f g l u s := by
  have h_c39_1 := sign_c39_1 f g l u s hf hg hl hu hs
  have h_c39_3 := sign_c39_3 f g l u s hf hg hl hu hs
  have h_c70_1 := sign_c70_1 f g l u s hf hg hl hu hs
  have h_c70_3 := sign_c70_3 f g l u s hf hg hl hu hs
  dsimp only [c71_5]
  positivity


theorem sign_c71_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_6 f g l u s := by
  have h_c39_2 := sign_c39_2 f g l u s hf hg hl hu hs
  have h_c70_2 := sign_c70_2 f g l u s hf hg hl hu hs
  dsimp only [c71_6]
  positivity


theorem sign_c71_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_7 f g l u s := by
  have h_c39_2 := sign_c39_2 f g l u s hf hg hl hu hs
  have h_c39_3 := sign_c39_3 f g l u s hf hg hl hu hs
  have h_c70_2 := sign_c70_2 f g l u s hf hg hl hu hs
  have h_c70_3 := sign_c70_3 f g l u s hf hg hl hu hs
  dsimp only [c71_7]
  positivity


theorem sign_c71_8 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c71_8 f g l u s := by
  have h_c39_3 := sign_c39_3 f g l u s hf hg hl hu hs
  have h_c70_3 := sign_c70_3 f g l u s hf hg hl hu hs
  dsimp only [c71_8]
  positivity


theorem sign_c71_9 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_9 f g l u s := by
  have h_c39_0 := sign_c39_0 f g l u s hf hg hl hu hs
  have h_c39_4 := sign_c39_4 f g l u s hf hg hl hu hs
  have h_c70_0 := sign_c70_0 f g l u s hf hg hl hu hs
  have h_c70_4 := sign_c70_4 f g l u s hf hg hl hu hs
  dsimp only [c71_9]
  positivity


theorem sign_c71_10 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_10 f g l u s := by
  have h_c39_1 := sign_c39_1 f g l u s hf hg hl hu hs
  have h_c39_4 := sign_c39_4 f g l u s hf hg hl hu hs
  have h_c70_1 := sign_c70_1 f g l u s hf hg hl hu hs
  have h_c70_4 := sign_c70_4 f g l u s hf hg hl hu hs
  dsimp only [c71_10]
  positivity


theorem sign_c71_12 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_12 f g l u s := by
  have h_c39_3 := sign_c39_3 f g l u s hf hg hl hu hs
  have h_c39_4 := sign_c39_4 f g l u s hf hg hl hu hs
  have h_c70_3 := sign_c70_3 f g l u s hf hg hl hu hs
  have h_c70_4 := sign_c70_4 f g l u s hf hg hl hu hs
  dsimp only [c71_12]
  positivity


theorem sign_c71_13 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_13 f g l u s := by
  have h_c39_4 := sign_c39_4 f g l u s hf hg hl hu hs
  have h_c70_4 := sign_c70_4 f g l u s hf hg hl hu hs
  dsimp only [c71_13]
  positivity


theorem sign_c71_14 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_14 f g l u s := by
  have h_c39_0 := sign_c39_0 f g l u s hf hg hl hu hs
  have h_c39_5 := sign_c39_5 f g l u s hf hg hl hu hs
  have h_c70_0 := sign_c70_0 f g l u s hf hg hl hu hs
  have h_c70_5 := sign_c70_5 f g l u s hf hg hl hu hs
  dsimp only [c71_14]
  positivity


theorem sign_c71_15 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_15 f g l u s := by
  have h_c39_0 := sign_c39_0 f g l u s hf hg hl hu hs
  have h_c39_1 := sign_c39_1 f g l u s hf hg hl hu hs
  have h_c39_5 := sign_c39_5 f g l u s hf hg hl hu hs
  have h_c39_6 := sign_c39_6 f g l u s hf hg hl hu hs
  have h_c70_0 := sign_c70_0 f g l u s hf hg hl hu hs
  have h_c70_1 := sign_c70_1 f g l u s hf hg hl hu hs
  have h_c70_5 := sign_c70_5 f g l u s hf hg hl hu hs
  have h_c70_6 := sign_c70_6 f g l u s hf hg hl hu hs
  dsimp only [c71_15]
  positivity


theorem sign_c71_16 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_16 f g l u s := by
  have h_c39_1 := sign_c39_1 f g l u s hf hg hl hu hs
  have h_c39_6 := sign_c39_6 f g l u s hf hg hl hu hs
  have h_c70_1 := sign_c70_1 f g l u s hf hg hl hu hs
  have h_c70_6 := sign_c70_6 f g l u s hf hg hl hu hs
  dsimp only [c71_16]
  positivity


theorem sign_c71_17 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_17 f g l u s := by
  have h_c39_0 := sign_c39_0 f g l u s hf hg hl hu hs
  have h_c39_2 := sign_c39_2 f g l u s hf hg hl hu hs
  have h_c39_5 := sign_c39_5 f g l u s hf hg hl hu hs
  have h_c39_7 := sign_c39_7 f g l u s hf hg hl hu hs
  have h_c70_0 := sign_c70_0 f g l u s hf hg hl hu hs
  have h_c70_2 := sign_c70_2 f g l u s hf hg hl hu hs
  have h_c70_5 := sign_c70_5 f g l u s hf hg hl hu hs
  have h_c70_7 := sign_c70_7 f g l u s hf hg hl hu hs
  dsimp only [c71_17]
  positivity


theorem sign_c71_18 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_18 f g l u s := by
  have h_c39_0 := sign_c39_0 f g l u s hf hg hl hu hs
  have h_c39_1 := sign_c39_1 f g l u s hf hg hl hu hs
  have h_c39_2 := sign_c39_2 f g l u s hf hg hl hu hs
  have h_c39_3 := sign_c39_3 f g l u s hf hg hl hu hs
  have h_c39_5 := sign_c39_5 f g l u s hf hg hl hu hs
  have h_c39_6 := sign_c39_6 f g l u s hf hg hl hu hs
  have h_c39_7 := sign_c39_7 f g l u s hf hg hl hu hs
  have h_c39_8 := sign_c39_8 f g l u s hf hg hl hu hs
  have h_c70_0 := sign_c70_0 f g l u s hf hg hl hu hs
  have h_c70_1 := sign_c70_1 f g l u s hf hg hl hu hs
  have h_c70_2 := sign_c70_2 f g l u s hf hg hl hu hs
  have h_c70_3 := sign_c70_3 f g l u s hf hg hl hu hs
  have h_c70_5 := sign_c70_5 f g l u s hf hg hl hu hs
  have h_c70_6 := sign_c70_6 f g l u s hf hg hl hu hs
  have h_c70_7 := sign_c70_7 f g l u s hf hg hl hu hs
  have h_c70_8 := sign_c70_8 f g l u s hf hg hl hu hs
  dsimp only [c71_18]
  positivity


theorem sign_c71_19 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_19 f g l u s := by
  have h_c39_1 := sign_c39_1 f g l u s hf hg hl hu hs
  have h_c39_3 := sign_c39_3 f g l u s hf hg hl hu hs
  have h_c39_6 := sign_c39_6 f g l u s hf hg hl hu hs
  have h_c39_8 := sign_c39_8 f g l u s hf hg hl hu hs
  have h_c70_1 := sign_c70_1 f g l u s hf hg hl hu hs
  have h_c70_3 := sign_c70_3 f g l u s hf hg hl hu hs
  have h_c70_6 := sign_c70_6 f g l u s hf hg hl hu hs
  have h_c70_8 := sign_c70_8 f g l u s hf hg hl hu hs
  dsimp only [c71_19]
  positivity


theorem sign_c71_20 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_20 f g l u s := by
  have h_c39_2 := sign_c39_2 f g l u s hf hg hl hu hs
  have h_c39_7 := sign_c39_7 f g l u s hf hg hl hu hs
  have h_c70_2 := sign_c70_2 f g l u s hf hg hl hu hs
  have h_c70_7 := sign_c70_7 f g l u s hf hg hl hu hs
  dsimp only [c71_20]
  positivity


theorem sign_c71_21 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_21 f g l u s := by
  have h_c39_2 := sign_c39_2 f g l u s hf hg hl hu hs
  have h_c39_3 := sign_c39_3 f g l u s hf hg hl hu hs
  have h_c39_7 := sign_c39_7 f g l u s hf hg hl hu hs
  have h_c39_8 := sign_c39_8 f g l u s hf hg hl hu hs
  have h_c70_2 := sign_c70_2 f g l u s hf hg hl hu hs
  have h_c70_3 := sign_c70_3 f g l u s hf hg hl hu hs
  have h_c70_7 := sign_c70_7 f g l u s hf hg hl hu hs
  have h_c70_8 := sign_c70_8 f g l u s hf hg hl hu hs
  dsimp only [c71_21]
  positivity


theorem sign_c71_22 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_22 f g l u s := by
  have h_c39_3 := sign_c39_3 f g l u s hf hg hl hu hs
  have h_c39_8 := sign_c39_8 f g l u s hf hg hl hu hs
  have h_c70_3 := sign_c70_3 f g l u s hf hg hl hu hs
  have h_c70_8 := sign_c70_8 f g l u s hf hg hl hu hs
  dsimp only [c71_22]
  positivity


theorem sign_c71_23 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_23 f g l u s := by
  have h_c39_4 := sign_c39_4 f g l u s hf hg hl hu hs
  have h_c39_5 := sign_c39_5 f g l u s hf hg hl hu hs
  have h_c70_4 := sign_c70_4 f g l u s hf hg hl hu hs
  have h_c70_5 := sign_c70_5 f g l u s hf hg hl hu hs
  dsimp only [c71_23]
  positivity


theorem sign_c71_24 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_24 f g l u s := by
  have h_c39_4 := sign_c39_4 f g l u s hf hg hl hu hs
  have h_c39_6 := sign_c39_6 f g l u s hf hg hl hu hs
  have h_c70_4 := sign_c70_4 f g l u s hf hg hl hu hs
  have h_c70_6 := sign_c70_6 f g l u s hf hg hl hu hs
  dsimp only [c71_24]
  positivity


theorem sign_c71_26 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_26 f g l u s := by
  have h_c39_4 := sign_c39_4 f g l u s hf hg hl hu hs
  have h_c39_8 := sign_c39_8 f g l u s hf hg hl hu hs
  have h_c70_4 := sign_c70_4 f g l u s hf hg hl hu hs
  have h_c70_8 := sign_c70_8 f g l u s hf hg hl hu hs
  dsimp only [c71_26]
  positivity


theorem sign_c71_27 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_27 f g l u s := by
  have h_c39_5 := sign_c39_5 f g l u s hf hg hl hu hs
  have h_c70_5 := sign_c70_5 f g l u s hf hg hl hu hs
  dsimp only [c71_27]
  positivity


theorem sign_c71_28 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_28 f g l u s := by
  have h_c39_5 := sign_c39_5 f g l u s hf hg hl hu hs
  have h_c39_6 := sign_c39_6 f g l u s hf hg hl hu hs
  have h_c70_5 := sign_c70_5 f g l u s hf hg hl hu hs
  have h_c70_6 := sign_c70_6 f g l u s hf hg hl hu hs
  dsimp only [c71_28]
  positivity


theorem sign_c71_29 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_29 f g l u s := by
  have h_c39_6 := sign_c39_6 f g l u s hf hg hl hu hs
  have h_c70_6 := sign_c70_6 f g l u s hf hg hl hu hs
  dsimp only [c71_29]
  positivity


theorem sign_c71_30 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_30 f g l u s := by
  have h_c39_5 := sign_c39_5 f g l u s hf hg hl hu hs
  have h_c39_7 := sign_c39_7 f g l u s hf hg hl hu hs
  have h_c70_5 := sign_c70_5 f g l u s hf hg hl hu hs
  have h_c70_7 := sign_c70_7 f g l u s hf hg hl hu hs
  dsimp only [c71_30]
  positivity


theorem sign_c71_31 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_31 f g l u s := by
  have h_c39_5 := sign_c39_5 f g l u s hf hg hl hu hs
  have h_c39_6 := sign_c39_6 f g l u s hf hg hl hu hs
  have h_c39_7 := sign_c39_7 f g l u s hf hg hl hu hs
  have h_c39_8 := sign_c39_8 f g l u s hf hg hl hu hs
  have h_c70_5 := sign_c70_5 f g l u s hf hg hl hu hs
  have h_c70_6 := sign_c70_6 f g l u s hf hg hl hu hs
  have h_c70_7 := sign_c70_7 f g l u s hf hg hl hu hs
  have h_c70_8 := sign_c70_8 f g l u s hf hg hl hu hs
  dsimp only [c71_31]
  positivity


theorem sign_c71_32 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_32 f g l u s := by
  have h_c39_6 := sign_c39_6 f g l u s hf hg hl hu hs
  have h_c39_8 := sign_c39_8 f g l u s hf hg hl hu hs
  have h_c70_6 := sign_c70_6 f g l u s hf hg hl hu hs
  have h_c70_8 := sign_c70_8 f g l u s hf hg hl hu hs
  dsimp only [c71_32]
  positivity


theorem sign_c71_33 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_33 f g l u s := by
  have h_c39_7 := sign_c39_7 f g l u s hf hg hl hu hs
  have h_c70_7 := sign_c70_7 f g l u s hf hg hl hu hs
  dsimp only [c71_33]
  positivity


theorem sign_c71_34 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_34 f g l u s := by
  have h_c39_7 := sign_c39_7 f g l u s hf hg hl hu hs
  have h_c39_8 := sign_c39_8 f g l u s hf hg hl hu hs
  have h_c70_7 := sign_c70_7 f g l u s hf hg hl hu hs
  have h_c70_8 := sign_c70_8 f g l u s hf hg hl hu hs
  dsimp only [c71_34]
  positivity


theorem sign_c71_35 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c71_35 f g l u s := by
  have h_c39_8 := sign_c39_8 f g l u s hf hg hl hu hs
  have h_c70_8 := sign_c70_8 f g l u s hf hg hl hu hs
  dsimp only [c71_35]
  positivity


theorem sign_c72_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c72_0 f g l u s := by
  have h_c63_0 := sign_c63_0 f g l u s hf hg hl hu hs
  have h_c67_0 := sign_c67_0 f g l u s hf hg hl hu hs
  dsimp only [c72_0]
  positivity


theorem sign_c72_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c72_1 f g l u s := by
  have h_c63_1 := sign_c63_1 f g l u s hf hg hl hu hs
  have h_c67_1 := sign_c67_1 f g l u s hf hg hl hu hs
  dsimp only [c72_1]
  positivity


theorem sign_c72_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c72_2 f g l u s := by
  have h_c63_2 := sign_c63_2 f g l u s hf hg hl hu hs
  have h_c67_2 := sign_c67_2 f g l u s hf hg hl hu hs
  dsimp only [c72_2]
  positivity


theorem sign_c72_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c72_3 f g l u s := by
  have h_c63_3 := sign_c63_3 f g l u s hf hg hl hu hs
  have h_c67_3 := sign_c67_3 f g l u s hf hg hl hu hs
  dsimp only [c72_3]
  positivity


theorem sign_c73_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_0 f g l u s := by
  have h_c71_0 := sign_c71_0 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  dsimp only [c73_0]
  positivity


theorem sign_c73_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_1 f g l u s := by
  have h_c71_0 := sign_c71_0 f g l u s hf hg hl hu hs
  have h_c71_1 := sign_c71_1 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_1]
  positivity


theorem sign_c73_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_2 f g l u s := by
  have h_c71_1 := sign_c71_1 f g l u s hf hg hl hu hs
  have h_c71_2 := sign_c71_2 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_2]
  positivity


theorem sign_c73_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c73_3 f g l u s := by
  have h_c71_2 := sign_c71_2 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_3]
  positivity


theorem sign_c73_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_4 f g l u s := by
  have h_c71_0 := sign_c71_0 f g l u s hf hg hl hu hs
  have h_c71_3 := sign_c71_3 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  dsimp only [c73_4]
  positivity


theorem sign_c73_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_5 f g l u s := by
  have h_c71_0 := sign_c71_0 f g l u s hf hg hl hu hs
  have h_c71_1 := sign_c71_1 f g l u s hf hg hl hu hs
  have h_c71_3 := sign_c71_3 f g l u s hf hg hl hu hs
  have h_c71_4 := sign_c71_4 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_5]
  positivity


theorem sign_c73_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_6 f g l u s := by
  have h_c71_1 := sign_c71_1 f g l u s hf hg hl hu hs
  have h_c71_2 := sign_c71_2 f g l u s hf hg hl hu hs
  have h_c71_4 := sign_c71_4 f g l u s hf hg hl hu hs
  have h_c71_5 := sign_c71_5 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_6]
  positivity


theorem sign_c73_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c73_7 f g l u s := by
  have h_c71_2 := sign_c71_2 f g l u s hf hg hl hu hs
  have h_c71_5 := sign_c71_5 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_7]
  positivity


theorem sign_c73_8 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_8 f g l u s := by
  have h_c71_3 := sign_c71_3 f g l u s hf hg hl hu hs
  have h_c71_6 := sign_c71_6 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  dsimp only [c73_8]
  positivity


theorem sign_c73_9 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_9 f g l u s := by
  have h_c71_3 := sign_c71_3 f g l u s hf hg hl hu hs
  have h_c71_4 := sign_c71_4 f g l u s hf hg hl hu hs
  have h_c71_6 := sign_c71_6 f g l u s hf hg hl hu hs
  have h_c71_7 := sign_c71_7 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_9]
  positivity


theorem sign_c73_10 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_10 f g l u s := by
  have h_c71_4 := sign_c71_4 f g l u s hf hg hl hu hs
  have h_c71_5 := sign_c71_5 f g l u s hf hg hl hu hs
  have h_c71_7 := sign_c71_7 f g l u s hf hg hl hu hs
  have h_c71_8 := sign_c71_8 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_10]
  positivity


theorem sign_c73_11 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c73_11 f g l u s := by
  have h_c71_5 := sign_c71_5 f g l u s hf hg hl hu hs
  have h_c71_8 := sign_c71_8 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_11]
  positivity


theorem sign_c73_12 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_12 f g l u s := by
  have h_c71_6 := sign_c71_6 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  dsimp only [c73_12]
  positivity


theorem sign_c73_13 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_13 f g l u s := by
  have h_c71_6 := sign_c71_6 f g l u s hf hg hl hu hs
  have h_c71_7 := sign_c71_7 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_13]
  positivity


theorem sign_c73_14 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_14 f g l u s := by
  have h_c71_7 := sign_c71_7 f g l u s hf hg hl hu hs
  have h_c71_8 := sign_c71_8 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_14]
  positivity


theorem sign_c73_15 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c73_15 f g l u s := by
  have h_c71_8 := sign_c71_8 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_15]
  positivity


theorem sign_c73_16 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_16 f g l u s := by
  have h_c71_9 := sign_c71_9 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  dsimp only [c73_16]
  positivity


theorem sign_c73_17 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_17 f g l u s := by
  have h_c71_10 := sign_c71_10 f g l u s hf hg hl hu hs
  have h_c71_9 := sign_c71_9 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_17]
  positivity


theorem sign_c73_18 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_18 f g l u s := by
  have h_c71_10 := sign_c71_10 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_18]
  positivity


theorem sign_c73_21 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_21 f g l u s := by
  have h_c71_10 := sign_c71_10 f g l u s hf hg hl hu hs
  have h_c71_12 := sign_c71_12 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_21]
  positivity


theorem sign_c73_24 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_24 f g l u s := by
  have h_c71_12 := sign_c71_12 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_24]
  positivity


theorem sign_c73_25 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_25 f g l u s := by
  have h_c71_13 := sign_c71_13 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  dsimp only [c73_25]
  positivity


theorem sign_c73_26 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_26 f g l u s := by
  have h_c71_13 := sign_c71_13 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_26]
  positivity


theorem sign_c73_28 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_28 f g l u s := by
  have h_c71_13 := sign_c71_13 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_28]
  positivity


theorem sign_c73_29 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_29 f g l u s := by
  have h_c71_14 := sign_c71_14 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  dsimp only [c73_29]
  positivity


theorem sign_c73_30 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_30 f g l u s := by
  have h_c71_14 := sign_c71_14 f g l u s hf hg hl hu hs
  have h_c71_15 := sign_c71_15 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_30]
  positivity


theorem sign_c73_31 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_31 f g l u s := by
  have h_c71_15 := sign_c71_15 f g l u s hf hg hl hu hs
  have h_c71_16 := sign_c71_16 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_31]
  positivity


theorem sign_c73_32 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_32 f g l u s := by
  have h_c71_16 := sign_c71_16 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_32]
  positivity


theorem sign_c73_33 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_33 f g l u s := by
  have h_c71_14 := sign_c71_14 f g l u s hf hg hl hu hs
  have h_c71_17 := sign_c71_17 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  dsimp only [c73_33]
  positivity


theorem sign_c73_34 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_34 f g l u s := by
  have h_c71_14 := sign_c71_14 f g l u s hf hg hl hu hs
  have h_c71_15 := sign_c71_15 f g l u s hf hg hl hu hs
  have h_c71_17 := sign_c71_17 f g l u s hf hg hl hu hs
  have h_c71_18 := sign_c71_18 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_34]
  positivity


theorem sign_c73_35 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_35 f g l u s := by
  have h_c71_15 := sign_c71_15 f g l u s hf hg hl hu hs
  have h_c71_16 := sign_c71_16 f g l u s hf hg hl hu hs
  have h_c71_18 := sign_c71_18 f g l u s hf hg hl hu hs
  have h_c71_19 := sign_c71_19 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_35]
  positivity


theorem sign_c73_36 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_36 f g l u s := by
  have h_c71_16 := sign_c71_16 f g l u s hf hg hl hu hs
  have h_c71_19 := sign_c71_19 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_36]
  positivity


theorem sign_c73_37 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_37 f g l u s := by
  have h_c71_17 := sign_c71_17 f g l u s hf hg hl hu hs
  have h_c71_20 := sign_c71_20 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  dsimp only [c73_37]
  positivity


theorem sign_c73_38 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_38 f g l u s := by
  have h_c71_17 := sign_c71_17 f g l u s hf hg hl hu hs
  have h_c71_18 := sign_c71_18 f g l u s hf hg hl hu hs
  have h_c71_20 := sign_c71_20 f g l u s hf hg hl hu hs
  have h_c71_21 := sign_c71_21 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_38]
  positivity


theorem sign_c73_39 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_39 f g l u s := by
  have h_c71_18 := sign_c71_18 f g l u s hf hg hl hu hs
  have h_c71_19 := sign_c71_19 f g l u s hf hg hl hu hs
  have h_c71_21 := sign_c71_21 f g l u s hf hg hl hu hs
  have h_c71_22 := sign_c71_22 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_39]
  positivity


theorem sign_c73_40 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_40 f g l u s := by
  have h_c71_19 := sign_c71_19 f g l u s hf hg hl hu hs
  have h_c71_22 := sign_c71_22 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_40]
  positivity


theorem sign_c73_41 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_41 f g l u s := by
  have h_c71_20 := sign_c71_20 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  dsimp only [c73_41]
  positivity


theorem sign_c73_42 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_42 f g l u s := by
  have h_c71_20 := sign_c71_20 f g l u s hf hg hl hu hs
  have h_c71_21 := sign_c71_21 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_42]
  positivity


theorem sign_c73_43 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_43 f g l u s := by
  have h_c71_21 := sign_c71_21 f g l u s hf hg hl hu hs
  have h_c71_22 := sign_c71_22 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_43]
  positivity


theorem sign_c73_44 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_44 f g l u s := by
  have h_c71_22 := sign_c71_22 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_44]
  positivity


theorem sign_c73_45 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_45 f g l u s := by
  have h_c71_23 := sign_c71_23 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  dsimp only [c73_45]
  positivity


theorem sign_c73_46 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_46 f g l u s := by
  have h_c71_23 := sign_c71_23 f g l u s hf hg hl hu hs
  have h_c71_24 := sign_c71_24 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_46]
  positivity


theorem sign_c73_47 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_47 f g l u s := by
  have h_c71_24 := sign_c71_24 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_47]
  positivity


theorem sign_c73_50 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_50 f g l u s := by
  have h_c71_24 := sign_c71_24 f g l u s hf hg hl hu hs
  have h_c71_26 := sign_c71_26 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_50]
  positivity


theorem sign_c73_53 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_53 f g l u s := by
  have h_c71_26 := sign_c71_26 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_53]
  positivity


theorem sign_c73_54 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_54 f g l u s := by
  have h_c71_27 := sign_c71_27 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  dsimp only [c73_54]
  positivity


theorem sign_c73_55 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_55 f g l u s := by
  have h_c71_27 := sign_c71_27 f g l u s hf hg hl hu hs
  have h_c71_28 := sign_c71_28 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_55]
  positivity


theorem sign_c73_56 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_56 f g l u s := by
  have h_c71_28 := sign_c71_28 f g l u s hf hg hl hu hs
  have h_c71_29 := sign_c71_29 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_56]
  positivity


theorem sign_c73_57 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_57 f g l u s := by
  have h_c71_29 := sign_c71_29 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  dsimp only [c73_57]
  positivity


theorem sign_c73_58 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_58 f g l u s := by
  have h_c71_27 := sign_c71_27 f g l u s hf hg hl hu hs
  have h_c71_30 := sign_c71_30 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  dsimp only [c73_58]
  positivity


theorem sign_c73_59 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_59 f g l u s := by
  have h_c71_27 := sign_c71_27 f g l u s hf hg hl hu hs
  have h_c71_28 := sign_c71_28 f g l u s hf hg hl hu hs
  have h_c71_30 := sign_c71_30 f g l u s hf hg hl hu hs
  have h_c71_31 := sign_c71_31 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_59]
  positivity


theorem sign_c73_60 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_60 f g l u s := by
  have h_c71_28 := sign_c71_28 f g l u s hf hg hl hu hs
  have h_c71_29 := sign_c71_29 f g l u s hf hg hl hu hs
  have h_c71_31 := sign_c71_31 f g l u s hf hg hl hu hs
  have h_c71_32 := sign_c71_32 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_60]
  positivity


theorem sign_c73_61 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_61 f g l u s := by
  have h_c71_29 := sign_c71_29 f g l u s hf hg hl hu hs
  have h_c71_32 := sign_c71_32 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_61]
  positivity


theorem sign_c73_62 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_62 f g l u s := by
  have h_c71_30 := sign_c71_30 f g l u s hf hg hl hu hs
  have h_c71_33 := sign_c71_33 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  dsimp only [c73_62]
  positivity


theorem sign_c73_63 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_63 f g l u s := by
  have h_c71_30 := sign_c71_30 f g l u s hf hg hl hu hs
  have h_c71_31 := sign_c71_31 f g l u s hf hg hl hu hs
  have h_c71_33 := sign_c71_33 f g l u s hf hg hl hu hs
  have h_c71_34 := sign_c71_34 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_63]
  positivity


theorem sign_c73_64 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_64 f g l u s := by
  have h_c71_31 := sign_c71_31 f g l u s hf hg hl hu hs
  have h_c71_32 := sign_c71_32 f g l u s hf hg hl hu hs
  have h_c71_34 := sign_c71_34 f g l u s hf hg hl hu hs
  have h_c71_35 := sign_c71_35 f g l u s hf hg hl hu hs
  have h_c72_0 := sign_c72_0 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_64]
  positivity


theorem sign_c73_65 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_65 f g l u s := by
  have h_c71_32 := sign_c71_32 f g l u s hf hg hl hu hs
  have h_c71_35 := sign_c71_35 f g l u s hf hg hl hu hs
  have h_c72_1 := sign_c72_1 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_65]
  positivity


theorem sign_c73_66 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_66 f g l u s := by
  have h_c71_33 := sign_c71_33 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  dsimp only [c73_66]
  positivity


theorem sign_c73_67 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_67 f g l u s := by
  have h_c71_33 := sign_c71_33 f g l u s hf hg hl hu hs
  have h_c71_34 := sign_c71_34 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_67]
  positivity


theorem sign_c73_68 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_68 f g l u s := by
  have h_c71_34 := sign_c71_34 f g l u s hf hg hl hu hs
  have h_c71_35 := sign_c71_35 f g l u s hf hg hl hu hs
  have h_c72_2 := sign_c72_2 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_68]
  positivity


theorem sign_c73_69 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c73_69 f g l u s := by
  have h_c71_35 := sign_c71_35 f g l u s hf hg hl hu hs
  have h_c72_3 := sign_c72_3 f g l u s hf hg hl hu hs
  dsimp only [c73_69]
  positivity


theorem sign_c81_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_0 f g l u s := by
  have h_c73_0 := sign_c73_0 f g l u s hf hg hl hu hs
  dsimp only [c81_0]
  positivity


theorem sign_c81_1 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_1 f g l u s := by
  have h_c73_1 := sign_c73_1 f g l u s hf hg hl hu hs
  dsimp only [c81_1]
  positivity


theorem sign_c81_2 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_2 f g l u s := by
  have h_c73_2 := sign_c73_2 f g l u s hf hg hl hu hs
  dsimp only [c81_2]
  positivity


theorem sign_c81_3 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c81_3 f g l u s := by
  have h_c73_3 := sign_c73_3 f g l u s hf hg hl hu hs
  dsimp only [c81_3]
  positivity


theorem sign_c81_4 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_4 f g l u s := by
  have h_c73_4 := sign_c73_4 f g l u s hf hg hl hu hs
  dsimp only [c81_4]
  positivity


theorem sign_c81_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_5 f g l u s := by
  have h_c73_5 := sign_c73_5 f g l u s hf hg hl hu hs
  dsimp only [c81_5]
  positivity


theorem sign_c81_6 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_6 f g l u s := by
  have h_c73_6 := sign_c73_6 f g l u s hf hg hl hu hs
  dsimp only [c81_6]
  positivity


theorem sign_c81_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c81_7 f g l u s := by
  have h_c73_7 := sign_c73_7 f g l u s hf hg hl hu hs
  dsimp only [c81_7]
  positivity


theorem sign_c81_8 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_8 f g l u s := by
  have h_c73_8 := sign_c73_8 f g l u s hf hg hl hu hs
  dsimp only [c81_8]
  positivity


theorem sign_c81_9 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_9 f g l u s := by
  have h_c73_9 := sign_c73_9 f g l u s hf hg hl hu hs
  dsimp only [c81_9]
  positivity


theorem sign_c81_10 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_10 f g l u s := by
  have h_c73_10 := sign_c73_10 f g l u s hf hg hl hu hs
  dsimp only [c81_10]
  positivity


theorem sign_c81_11 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c81_11 f g l u s := by
  have h_c73_11 := sign_c73_11 f g l u s hf hg hl hu hs
  dsimp only [c81_11]
  positivity


theorem sign_c81_12 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_12 f g l u s := by
  have h_c73_12 := sign_c73_12 f g l u s hf hg hl hu hs
  dsimp only [c81_12]
  positivity


theorem sign_c81_13 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_13 f g l u s := by
  have h_c73_13 := sign_c73_13 f g l u s hf hg hl hu hs
  dsimp only [c81_13]
  positivity


theorem sign_c81_14 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_14 f g l u s := by
  have h_c73_14 := sign_c73_14 f g l u s hf hg hl hu hs
  dsimp only [c81_14]
  positivity


theorem sign_c81_15 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c81_15 f g l u s := by
  have h_c73_15 := sign_c73_15 f g l u s hf hg hl hu hs
  dsimp only [c81_15]
  positivity


theorem sign_c81_16 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_16 f g l u s := by
  have h_c73_16 := sign_c73_16 f g l u s hf hg hl hu hs
  dsimp only [c81_16]
  positivity


theorem sign_c81_17 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_17 f g l u s := by
  have h_c73_17 := sign_c73_17 f g l u s hf hg hl hu hs
  dsimp only [c81_17]
  positivity


theorem sign_c81_18 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_18 f g l u s := by
  have h_c73_18 := sign_c73_18 f g l u s hf hg hl hu hs
  dsimp only [c81_18]
  positivity


theorem sign_c81_21 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_21 f g l u s := by
  have h_c73_21 := sign_c73_21 f g l u s hf hg hl hu hs
  have h_c80_2 := sign_c80_2 f g l u s hf hg hl hu hs
  dsimp only [c81_21]
  positivity


theorem sign_c81_24 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_24 f g l u s := by
  have h_c73_24 := sign_c73_24 f g l u s hf hg hl hu hs
  have h_c80_5 := sign_c80_5 f g l u s hf hg hl hu hs
  dsimp only [c81_24]
  positivity


theorem sign_c81_25 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_25 f g l u s := by
  have h_c73_25 := sign_c73_25 f g l u s hf hg hl hu hs
  dsimp only [c81_25]
  positivity


theorem sign_c81_26 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_26 f g l u s := by
  have h_c73_26 := sign_c73_26 f g l u s hf hg hl hu hs
  dsimp only [c81_26]
  positivity


theorem sign_c81_28 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_28 f g l u s := by
  have h_c73_28 := sign_c73_28 f g l u s hf hg hl hu hs
  have h_c80_7 := sign_c80_7 f g l u s hf hg hl hu hs
  dsimp only [c81_28]
  positivity


theorem sign_c81_29 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_29 f g l u s := by
  have h_c73_29 := sign_c73_29 f g l u s hf hg hl hu hs
  dsimp only [c81_29]
  positivity


theorem sign_c81_30 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_30 f g l u s := by
  have h_c73_30 := sign_c73_30 f g l u s hf hg hl hu hs
  dsimp only [c81_30]
  positivity


theorem sign_c81_31 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_31 f g l u s := by
  have h_c73_31 := sign_c73_31 f g l u s hf hg hl hu hs
  dsimp only [c81_31]
  positivity


theorem sign_c81_32 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_32 f g l u s := by
  have h_c73_32 := sign_c73_32 f g l u s hf hg hl hu hs
  dsimp only [c81_32]
  positivity


theorem sign_c81_33 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_33 f g l u s := by
  have h_c73_33 := sign_c73_33 f g l u s hf hg hl hu hs
  dsimp only [c81_33]
  positivity


theorem sign_c81_34 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_34 f g l u s := by
  have h_c73_34 := sign_c73_34 f g l u s hf hg hl hu hs
  dsimp only [c81_34]
  positivity


theorem sign_c81_35 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_35 f g l u s := by
  have h_c73_35 := sign_c73_35 f g l u s hf hg hl hu hs
  dsimp only [c81_35]
  positivity


theorem sign_c81_36 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_36 f g l u s := by
  have h_c73_36 := sign_c73_36 f g l u s hf hg hl hu hs
  dsimp only [c81_36]
  positivity


theorem sign_c81_37 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_37 f g l u s := by
  have h_c73_37 := sign_c73_37 f g l u s hf hg hl hu hs
  dsimp only [c81_37]
  positivity


theorem sign_c81_38 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_38 f g l u s := by
  have h_c73_38 := sign_c73_38 f g l u s hf hg hl hu hs
  dsimp only [c81_38]
  positivity


theorem sign_c81_39 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_39 f g l u s := by
  have h_c73_39 := sign_c73_39 f g l u s hf hg hl hu hs
  dsimp only [c81_39]
  positivity


theorem sign_c81_40 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_40 f g l u s := by
  have h_c73_40 := sign_c73_40 f g l u s hf hg hl hu hs
  dsimp only [c81_40]
  positivity


theorem sign_c81_41 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_41 f g l u s := by
  have h_c73_41 := sign_c73_41 f g l u s hf hg hl hu hs
  dsimp only [c81_41]
  positivity


theorem sign_c81_42 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_42 f g l u s := by
  have h_c73_42 := sign_c73_42 f g l u s hf hg hl hu hs
  dsimp only [c81_42]
  positivity


theorem sign_c81_43 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_43 f g l u s := by
  have h_c73_43 := sign_c73_43 f g l u s hf hg hl hu hs
  dsimp only [c81_43]
  positivity


theorem sign_c81_44 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_44 f g l u s := by
  have h_c73_44 := sign_c73_44 f g l u s hf hg hl hu hs
  dsimp only [c81_44]
  positivity


theorem sign_c81_45 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_45 f g l u s := by
  have h_c73_45 := sign_c73_45 f g l u s hf hg hl hu hs
  dsimp only [c81_45]
  positivity


theorem sign_c81_46 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_46 f g l u s := by
  have h_c73_46 := sign_c73_46 f g l u s hf hg hl hu hs
  dsimp only [c81_46]
  positivity


theorem sign_c81_47 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_47 f g l u s := by
  have h_c73_47 := sign_c73_47 f g l u s hf hg hl hu hs
  dsimp only [c81_47]
  positivity


theorem sign_c81_50 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_50 f g l u s := by
  have h_c73_50 := sign_c73_50 f g l u s hf hg hl hu hs
  have h_c80_10 := sign_c80_10 f g l u s hf hg hl hu hs
  dsimp only [c81_50]
  positivity


theorem sign_c81_53 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_53 f g l u s := by
  have h_c73_53 := sign_c73_53 f g l u s hf hg hl hu hs
  have h_c80_13 := sign_c80_13 f g l u s hf hg hl hu hs
  dsimp only [c81_53]
  positivity


theorem sign_c81_54 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_54 f g l u s := by
  have h_c73_54 := sign_c73_54 f g l u s hf hg hl hu hs
  dsimp only [c81_54]
  positivity


theorem sign_c81_55 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_55 f g l u s := by
  have h_c73_55 := sign_c73_55 f g l u s hf hg hl hu hs
  dsimp only [c81_55]
  positivity


theorem sign_c81_56 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_56 f g l u s := by
  have h_c73_56 := sign_c73_56 f g l u s hf hg hl hu hs
  dsimp only [c81_56]
  positivity


theorem sign_c81_57 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_57 f g l u s := by
  have h_c73_57 := sign_c73_57 f g l u s hf hg hl hu hs
  dsimp only [c81_57]
  positivity


theorem sign_c81_58 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_58 f g l u s := by
  have h_c73_58 := sign_c73_58 f g l u s hf hg hl hu hs
  dsimp only [c81_58]
  positivity


theorem sign_c81_59 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_59 f g l u s := by
  have h_c73_59 := sign_c73_59 f g l u s hf hg hl hu hs
  dsimp only [c81_59]
  positivity


theorem sign_c81_60 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_60 f g l u s := by
  have h_c73_60 := sign_c73_60 f g l u s hf hg hl hu hs
  dsimp only [c81_60]
  positivity


theorem sign_c81_61 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_61 f g l u s := by
  have h_c73_61 := sign_c73_61 f g l u s hf hg hl hu hs
  dsimp only [c81_61]
  positivity


theorem sign_c81_62 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_62 f g l u s := by
  have h_c73_62 := sign_c73_62 f g l u s hf hg hl hu hs
  dsimp only [c81_62]
  positivity


theorem sign_c81_63 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_63 f g l u s := by
  have h_c73_63 := sign_c73_63 f g l u s hf hg hl hu hs
  dsimp only [c81_63]
  positivity


theorem sign_c81_64 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_64 f g l u s := by
  have h_c73_64 := sign_c73_64 f g l u s hf hg hl hu hs
  dsimp only [c81_64]
  positivity


theorem sign_c81_65 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_65 f g l u s := by
  have h_c73_65 := sign_c73_65 f g l u s hf hg hl hu hs
  dsimp only [c81_65]
  positivity


theorem sign_c81_66 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_66 f g l u s := by
  have h_c73_66 := sign_c73_66 f g l u s hf hg hl hu hs
  dsimp only [c81_66]
  positivity


theorem sign_c81_67 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_67 f g l u s := by
  have h_c73_67 := sign_c73_67 f g l u s hf hg hl hu hs
  dsimp only [c81_67]
  positivity


theorem sign_c81_68 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_68 f g l u s := by
  have h_c73_68 := sign_c73_68 f g l u s hf hg hl hu hs
  dsimp only [c81_68]
  positivity


theorem sign_c81_69 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_69 f g l u s := by
  have h_c73_69 := sign_c73_69 f g l u s hf hg hl hu hs
  dsimp only [c81_69]
  positivity


theorem high_positive (a E f g l u z s w : ℝ) (ha:0<a) (hE:0<E) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hz:0<z) (hs:0≤s) (hw:0≤w) : 0<n81 a E f g l u z s w := by
  have h_c81_0 := sign_c81_0 f g l u s hf hg hl hu hs
  have h_c81_1 := sign_c81_1 f g l u s hf hg hl hu hs
  have h_c81_2 := sign_c81_2 f g l u s hf hg hl hu hs
  have h_c81_3 := sign_c81_3 f g l u s hf hg hl hu hs
  have h_c81_4 := sign_c81_4 f g l u s hf hg hl hu hs
  have h_c81_5 := sign_c81_5 f g l u s hf hg hl hu hs
  have h_c81_6 := sign_c81_6 f g l u s hf hg hl hu hs
  have h_c81_7 := sign_c81_7 f g l u s hf hg hl hu hs
  have h_c81_8 := sign_c81_8 f g l u s hf hg hl hu hs
  have h_c81_9 := sign_c81_9 f g l u s hf hg hl hu hs
  have h_c81_10 := sign_c81_10 f g l u s hf hg hl hu hs
  have h_c81_11 := sign_c81_11 f g l u s hf hg hl hu hs
  have h_c81_12 := sign_c81_12 f g l u s hf hg hl hu hs
  have h_c81_13 := sign_c81_13 f g l u s hf hg hl hu hs
  have h_c81_14 := sign_c81_14 f g l u s hf hg hl hu hs
  have h_c81_15 := sign_c81_15 f g l u s hf hg hl hu hs
  have h_c81_16 := sign_c81_16 f g l u s hf hg hl hu hs
  have h_c81_17 := sign_c81_17 f g l u s hf hg hl hu hs
  have h_c81_18 := sign_c81_18 f g l u s hf hg hl hu hs
  have h_c81_19 := sign_c81_19 f g l u s hf hg hl hu hs
  have h_c81_20 := sign_c81_20 f g l u s hf hg hl hu hs
  have h_c81_21 := sign_c81_21 f g l u s hf hg hl hu hs
  have h_c81_22 := sign_c81_22 f g l u s hf hg hl hu hs
  have h_c81_23 := sign_c81_23 f g l u s hf hg hl hu hs
  have h_c81_24 := sign_c81_24 f g l u s hf hg hl hu hs
  have h_c81_25 := sign_c81_25 f g l u s hf hg hl hu hs
  have h_c81_26 := sign_c81_26 f g l u s hf hg hl hu hs
  have h_c81_27 := sign_c81_27 f g l u s hf hg hl hu hs
  have h_c81_28 := sign_c81_28 f g l u s hf hg hl hu hs
  have h_c81_29 := sign_c81_29 f g l u s hf hg hl hu hs
  have h_c81_30 := sign_c81_30 f g l u s hf hg hl hu hs
  have h_c81_31 := sign_c81_31 f g l u s hf hg hl hu hs
  have h_c81_32 := sign_c81_32 f g l u s hf hg hl hu hs
  have h_c81_33 := sign_c81_33 f g l u s hf hg hl hu hs
  have h_c81_34 := sign_c81_34 f g l u s hf hg hl hu hs
  have h_c81_35 := sign_c81_35 f g l u s hf hg hl hu hs
  have h_c81_36 := sign_c81_36 f g l u s hf hg hl hu hs
  have h_c81_37 := sign_c81_37 f g l u s hf hg hl hu hs
  have h_c81_38 := sign_c81_38 f g l u s hf hg hl hu hs
  have h_c81_39 := sign_c81_39 f g l u s hf hg hl hu hs
  have h_c81_40 := sign_c81_40 f g l u s hf hg hl hu hs
  have h_c81_41 := sign_c81_41 f g l u s hf hg hl hu hs
  have h_c81_42 := sign_c81_42 f g l u s hf hg hl hu hs
  have h_c81_43 := sign_c81_43 f g l u s hf hg hl hu hs
  have h_c81_44 := sign_c81_44 f g l u s hf hg hl hu hs
  have h_c81_45 := sign_c81_45 f g l u s hf hg hl hu hs
  have h_c81_46 := sign_c81_46 f g l u s hf hg hl hu hs
  have h_c81_47 := sign_c81_47 f g l u s hf hg hl hu hs
  have h_c81_48 := sign_c81_48 f g l u s hf hg hl hu hs
  have h_c81_49 := sign_c81_49 f g l u s hf hg hl hu hs
  have h_c81_50 := sign_c81_50 f g l u s hf hg hl hu hs
  have h_c81_51 := sign_c81_51 f g l u s hf hg hl hu hs
  have h_c81_52 := sign_c81_52 f g l u s hf hg hl hu hs
  have h_c81_53 := sign_c81_53 f g l u s hf hg hl hu hs
  have h_c81_54 := sign_c81_54 f g l u s hf hg hl hu hs
  have h_c81_55 := sign_c81_55 f g l u s hf hg hl hu hs
  have h_c81_56 := sign_c81_56 f g l u s hf hg hl hu hs
  have h_c81_57 := sign_c81_57 f g l u s hf hg hl hu hs
  have h_c81_58 := sign_c81_58 f g l u s hf hg hl hu hs
  have h_c81_59 := sign_c81_59 f g l u s hf hg hl hu hs
  have h_c81_60 := sign_c81_60 f g l u s hf hg hl hu hs
  have h_c81_61 := sign_c81_61 f g l u s hf hg hl hu hs
  have h_c81_62 := sign_c81_62 f g l u s hf hg hl hu hs
  have h_c81_63 := sign_c81_63 f g l u s hf hg hl hu hs
  have h_c81_64 := sign_c81_64 f g l u s hf hg hl hu hs
  have h_c81_65 := sign_c81_65 f g l u s hf hg hl hu hs
  have h_c81_66 := sign_c81_66 f g l u s hf hg hl hu hs
  have h_c81_67 := sign_c81_67 f g l u s hf hg hl hu hs
  have h_c81_68 := sign_c81_68 f g l u s hf hg hl hu hs
  have h_c81_69 := sign_c81_69 f g l u s hf hg hl hu hs
  rw [n81_eq]
  unfold p81
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
