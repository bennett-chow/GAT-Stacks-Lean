import IndexTheory.Integration.EuclideanVolumeForm
import IndexTheory.Integration.TopFormIntegral
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Euclidean volume calibration for top-form integration -/
noncomputable section
open Manifold Set Metric MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure

namespace IndexTheory

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin 4)) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin 4)) := ⟨rfl⟩

/-- The standard oriented four-ball has volume π²/2, with either orientation
represented by its own positive orthonormal frame and corresponding top form. -/
theorem integralTopFormOn_constant_unitBall_four
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) :
    integralTopFormOn euclideanMetric
      (ManifoldOrientation.modelSpace b.toBasis.orientation (by simp))
      (DifferentialForm.constant b.toBasis.continuousDet)
      (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) = Real.pi ^ 2 / 2 := by
  rw [← metricVolumeForm_euclidean b]
  simp only [integralTopFormOn, topFormDensity_volumeForm,
    riemannianVolumeMeasure_euclideanMetric]
  have hvol := InnerProductSpace.volume_closedBall_of_dim_even
    (E := EuclideanSpace ℝ (Fin 4)) (k := 2) (by simp) (0 : EuclideanSpace ℝ (Fin 4)) 1
  simp only [ENNReal.ofReal_one, one_pow, one_mul] at hvol
  change (∫ _ in closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (1 : ℝ) ∂volume) = _
  rw [integral_const]
  simp only [MeasureTheory.Measure.real, Measure.restrict_apply_univ, hvol,
    smul_eq_mul, mul_one]
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num

end IndexTheory
