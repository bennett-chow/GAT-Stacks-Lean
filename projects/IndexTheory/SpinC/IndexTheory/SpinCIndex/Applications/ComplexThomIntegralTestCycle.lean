import IndexTheory.SpinCIndex.Applications.ComplexThomTestSimplex
import IndexTheory.SpinCIndex.Applications.IntegralParamOrientation

/-!
# The same positive complex test simplex with integral coefficients

The original coefficient-one integral relative class maps to the same smooth
real test cycle. Forward restriction from the radius-two exterior to the
punctured plane is the independently constructed positive local orientation
class. This fixes the orientation before evaluating any curvature form.
The integral Thom cohomology image is a separate, still open comparison.
-/

noncomputable section
open Set TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ComplexThomIntegralTestCycle
open IndexTheory.DeRham ComplexThomTestSimplex IntegralSmoothRelativeSimplex
open IntegralRealRelativeHomology SmoothRealRelativeHomology IntegralParamOrientation

/-- The original integer coefficient-one class of the very same positive test simplex. -/
def integralTestRelativeCycle : integralRelativeHomology 2
    (ComplexCutoffRelativeClass.exterior : Set ℂ) :=
  integralSmoothRelativeClass 1 _ largeBallParam.simplex largeSimplex_faces_in_exterior

theorem coefficient_integralTestRelativeCycle :
    coefficientRelativeHomology 2 (ComplexCutoffRelativeClass.exterior : Set ℂ)
      integralTestRelativeCycle =
    localSmoothToRealHomology 𝓘(ℝ, ℂ) ComplexCutoffRelativeClass.exterior 2
      ((locRelHomologyEquiv _ _ 2).symm testRelativeCycle) := by
  rw [integralTestRelativeCycle, coefficientRelativeHomology_integralSmoothRelativeClass,
    testRelativeCycle, LinearEquiv.symm_apply_apply]
  rfl

theorem exterior_subset_punctured : (ComplexCutoffRelativeClass.exterior : Set ℂ) ⊆
    ({(0 : ℂ)}ᶜ : Set ℂ) := by
  intro z hz heq
  change z = 0 at heq
  change 2 < ‖z‖ at hz
  rw [heq, norm_zero] at hz
  norm_num at hz

theorem zero_mem_largeBall : (0 : ℂ) ∈ largeBallParam.ballImage (3 / 8) := by
  refine ⟨0, Metric.mem_closedBall_self (by norm_num), ?_⟩
  exact map_zero largeCoordinates

/-- Forward restriction to the puncture is the independent positive integral local class. -/
theorem integralTestRelativeCycle_to_local :
    integralRelativeHomologyMap 2 (ContinuousMap.id ℂ) exterior_subset_punctured
      integralTestRelativeCycle = orientedModelLocalClass complexOrientation 0 := by
  rw [integralTestRelativeCycle, IntegralRelativeRestriction.integralSmoothRelativeClass_mono]
  exact (orientedModelLocalClass_eq_of_mem_ball complexOrientation largeBallParam
    (by norm_num) zero_mem_largeBall).symm

theorem integralTestRelativeCycle_ne_zero : integralTestRelativeCycle ≠ 0 := by
  intro h
  have he := coefficient_integralTestRelativeCycle
  rw [h, map_zero] at he
  have hz := (localSmoothToRealHomology_bijective 𝓘(ℝ, ℂ)
    ComplexCutoffRelativeClass.exterior 2).injective
    ((map_zero _).trans he)
  have ht : testRelativeCycle = 0 := by
    have ht := congrArg (locRelHomologyEquiv 𝓘(ℝ, ℂ)
      (ComplexCutoffRelativeClass.exterior : Set ℂ) 2) hz
    simpa using ht.symm
  exact testRelativeCycle_ne_zero ht

end IndexTheory.SpinCIndex.ComplexThomIntegralTestCycle
