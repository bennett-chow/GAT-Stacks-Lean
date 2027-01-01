import IndexTheory.SpinCIndex.Applications.ComplexExteriorHomology
import IndexTheory.SpinCIndex.Applications.ComplexThomCoefficientNormalization

/-!
# The normalized positive integral model class has the actual curvature image

Actual real relative dimension one and the nonzero coefficient-one test cycle
prove injectivity of evaluation on that cycle. The earlier original integral
cap comparison then identifies the canonical forward coefficient image of
EVERY positively normalized integral model class with the fixed flat curvature
class. Positivity is an explicit original cap/augmentation hypothesis, not a
curvature-image hypothesis. This local model result does not assert global
bundle relative uniqueness or identify a separately defined owner class.
-/

noncomputable section
open Set Module DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ComplexThomModelComparison
open IndexTheory.DeRham ComplexThomTestSimplex ComplexThomIntegralTestCycle
open ComplexExteriorHomology ComplexThomCoefficientNormalization IntegralSmoothCohomologyMap
open IntegralParamOrientation

theorem testRelativeCycle_spans
    (z : relHomology 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) 2) :
    ∃ r : ℝ, r • testRelativeCycle = z := by
  apply (finrank_eq_one_iff_of_nonzero' testRelativeCycle testRelativeCycle_ne_zero).mp
    (by simpa using exteriorHomology_finrank 2) z

theorem relativeClass_ext_testCycle
    (a b : relCohomology 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) 2)
    (h : relKroneckerPairing 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) 2 a testRelativeCycle =
      relKroneckerPairing 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) 2 b testRelativeCycle) :
    a = b := by
  apply relKroneckerPairing_injective
  apply LinearMap.ext
  intro z
  obtain ⟨r,rfl⟩ := testRelativeCycle_spans z
  rw [map_smul, map_smul, h]

theorem relativeClass_eq_curvature_of_pairing_one
    (a : relCohomology 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) 2)
    (h : relKroneckerPairing 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) 2 a testRelativeCycle = 1) :
    a = ComplexCutoffRelativeClass.curvatureRelativeClass :=
  relativeClass_ext_testCycle a _ (h.trans curvatureRelativeClass_pairing_one.symm)

/-- The actual normalized integral MODEL coefficient image equals the flat curvature class. -/
theorem forward_relative_image_of_positive_normalization
    (a : integralRelativeCohomology 2 ({(0 : ℂ)}ᶜ : Set ℂ))
    (ha : integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute ({(0 : ℂ)}ᶜ : Set ℂ) 2 0 a
        (orientedModelLocalClass complexOrientation 0)) = 1) :
    relativeMap 𝓘(ℝ, ℂ) (ComplexCutoffRelativeClass.exterior : Set ℂ) 2
      (integralRelativeCohomologyMap 2 (ContinuousMap.id ℂ) exterior_subset_punctured a) =
        ComplexCutoffRelativeClass.curvatureRelativeClass :=
  relativeClass_ext_testCycle _ _ (forward_coefficient_pairing_eq_curvature a ha)

end IndexTheory.SpinCIndex.ComplexThomModelComparison
