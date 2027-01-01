import IndexTheory.SpinCIndex.Applications.ComplexThomIntegralTestCycle
import IndexTheory.SpinCIndex.Applications.IntegralSmoothRelativeEvaluation

/-!
# Forward integral coefficient normalization on the actual positive cycle

The canonical coefficient image of any original punctured-plane integral
relative class evaluates on the actual exterior test cycle as its original
cap/augmentation against the positive local orientation class. A positive
normalization therefore gives the same `+1` value as the analytic curvature
class. Equality of this single value is explicitly NOT promoted to equality
of cohomology classes; real relative uniqueness remains necessary.
-/

noncomputable section
open Set CategoryTheory DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ComplexThomCoefficientNormalization
open IndexTheory.DeRham ComplexThomTestSimplex ComplexThomIntegralTestCycle
open IntegralParamOrientation IntegralSmoothCohomologyMap

/-- Evaluate the FORWARD coefficient image on the actual positive test cycle. -/
theorem forward_coefficient_pairing
    (a : integralRelativeCohomology 2 ({(0 : ℂ)}ᶜ : Set ℂ)) :
    relKroneckerPairing 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) 2
      (relativeMap 𝓘(ℝ, ℂ) (ComplexCutoffRelativeClass.exterior : Set ℂ) 2
        (integralRelativeCohomologyMap 2 (ContinuousMap.id ℂ) exterior_subset_punctured a))
      testRelativeCycle =
      (integralZeroAugmentation
        (integralRelativeCohomologyCapToAbsolute ({(0 : ℂ)}ᶜ : Set ℂ) 2 0 a
          (orientedModelLocalClass complexOrientation 0)) : ℝ) := by
  have he := IntegralSmoothRelativeEvaluation.relativeMap_pairing_eq_cap
    (ComplexCutoffRelativeClass.exterior : Set ℂ) 1
    (integralRelativeCohomologyMap 2 (ContinuousMap.id ℂ) exterior_subset_punctured a)
    largeBallParam.simplex largeSimplex_faces_in_exterior
  change _ = (integralZeroAugmentation
    (integralRelativeCohomologyCapToAbsolute (ComplexCutoffRelativeClass.exterior : Set ℂ) 2 0
      (integralRelativeCohomologyMap 2 (ContinuousMap.id ℂ) exterior_subset_punctured a)
      integralTestRelativeCycle) : ℝ) at he
  have hn := integralRelativeCohomologyCapToAbsolute_natural 2 0
    (ContinuousMap.id ℂ) exterior_subset_punctured a integralTestRelativeCycle
  rw [integralSingularHomologyMap_id, LinearMap.id_apply,
    integralTestRelativeCycle_to_local] at hn
  exact he.trans (congrArg (fun z => (integralZeroAugmentation z : ℝ)) hn)

/-- Positive integral normalization gives the same +1 value as the actual curvature class.
This proves equality of values, not equality of relative cohomology classes. -/
theorem forward_coefficient_pairing_eq_curvature
    (a : integralRelativeCohomology 2 ({(0 : ℂ)}ᶜ : Set ℂ))
    (ha : integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute ({(0 : ℂ)}ᶜ : Set ℂ) 2 0 a
        (orientedModelLocalClass complexOrientation 0)) = 1) :
    relKroneckerPairing 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) 2
      (relativeMap 𝓘(ℝ, ℂ) (ComplexCutoffRelativeClass.exterior : Set ℂ) 2
        (integralRelativeCohomologyMap 2 (ContinuousMap.id ℂ) exterior_subset_punctured a))
      testRelativeCycle =
    relKroneckerPairing 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) 2
      ComplexCutoffRelativeClass.curvatureRelativeClass testRelativeCycle := by
  rw [forward_coefficient_pairing, ha, Int.cast_one, curvatureRelativeClass_pairing_one]

end IndexTheory.SpinCIndex.ComplexThomCoefficientNormalization
