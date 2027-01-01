import SpinCIndex.CanonicalDeterminant.Air.ProComplexCalibrationCanonical
import IndexTheory.SpinCIndex.Applications.ComplexPositiveModelCalibration
import IndexTheory.SpinCIndex.Applications.ComplexThomModelComparison

/-!
# The retained Pro positive integral model has the actual curvature image

This ordinary external client uses the immutable retained Pro local Thom
source and the already accepted positive calibration. Its two successive
standard coordinate transports are literally the x+i*y transport used by
the independent positive local orientation class. The model coefficient-image
comparison therefore applies without a normalization hypothesis. The sign is
retained in positiveThomClass; no claim that calibrationSign=+1 is made.
This is the local model comparison, not global determinant gluing.
-/

noncomputable section
open CategoryTheory Set DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace SpinCIndexProComplexModelImage
open IndexTheory.SpinCIndex ComplexThomTestSimplex ComplexThomIntegralTestCycle
open IntegralParamOrientation ComplexPositiveModelCalibration IntegralEuclideanModelSimplex
open SpinCIndexProComplexCalibration

/-- The owner's positively calibrated generator is the same independent positive local class. -/
theorem positiveGenerator_eq_positiveLocalClass :
    positiveGenerator = orientedModelLocalClass complexOrientation 0 := by
  rw [positiveLocalClass_eq_standard_image]
  unfold positiveGenerator complexModelIso integralEuclideanModelSimplex integralEuclideanModelIso
  change integralRelativeHomologyMap 2
    (⟨Complex.orthonormalBasisOneI.repr.symm.toHomeomorph,
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.continuous⟩ :
      C(EuclideanSpace ℝ (Fin 2), ℂ))
    (by
      intro x hx h
      exact hx (Complex.orthonormalBasisOneI.repr.symm.injective (h.trans (map_zero _).symm)))
    (integralRelativeHomologyMap 2
      (⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph.symm,
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph.symm.continuous⟩ :
        C((Fin 2 → ℝ), EuclideanSpace ℝ (Fin 2)))
      (by
        intro x hx h
        exact hx ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.injective
          (h.trans (map_zero _).symm)))
      (IntegralModelSimplex.integralModelSimplex 1)) = _
  rw [← LinearMap.comp_apply]
  erw [← integralRelativeHomologyMap_comp]
  rfl

/-- The actual positive integral class from the retained Pro source has the proved model image. -/
theorem positiveThomClass_forward_curvature_image :
    IntegralSmoothCohomologyMap.relativeMap 𝓘(ℝ, ℂ)
      (ComplexCutoffRelativeClass.exterior : Set ℂ) 2
      (integralRelativeCohomologyMap 2 (ContinuousMap.id ℂ) exterior_subset_punctured
        positiveThomClass) = ComplexCutoffRelativeClass.curvatureRelativeClass := by
  apply ComplexThomModelComparison.forward_relative_image_of_positive_normalization
  rw [← positiveGenerator_eq_positiveLocalClass]
  exact positiveThomClass_cap_positiveGenerator

end SpinCIndexProComplexModelImage
