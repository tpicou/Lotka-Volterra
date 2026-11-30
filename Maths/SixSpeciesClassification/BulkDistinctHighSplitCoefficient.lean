import Maths.SixSpeciesClassification.BulkDistinctHighSharedSigns
namespace Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient
theorem high_positive (a E f g l u z s w : ℝ) (ha:0<a) (hE:0<E) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hz:0<z) (hs:0≤s) (hw:0≤w) : 0<n81 a E f g l u z s w := by
  exact Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns.high_positive a E f g l u z s w ha hE hf hg hl hu hz hs hw
end Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient
