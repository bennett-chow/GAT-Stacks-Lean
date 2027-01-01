import IndexTheory.Geometry.CurvatureScaling4
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # Four-dimensional curvature energy under constant metric scaling -/

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Constant positive scaling preserves integrability with respect to the
actual Riemannian measure, including after restriction to any set. -/
theorem integrableOn_scaleMetric_iff (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (f : M → ℝ) (K : Set M) :
    IntegrableOn f K (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M)
      (scaleMetric c hc g)) ↔
      IntegrableOn f K (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) := by
  unfold IntegrableOn
  rw [volume_scaleMetric, Measure.restrict_smul]
  apply integrable_smul_measure
  · positivity
  · finiteness

/-- Finiteness of the full-tensor Riemann energy survives constant metric
scaling; the equality of totalized integrals is not used as a substitute. -/
theorem integrableOn_riemannNormSq_scaleMetric_iff (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (K : Set M) :
    IntegrableOn (riemannNormSq (scaleMetric c hc g)) K
      (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) (scaleMetric c hc g)) ↔
      IntegrableOn (riemannNormSq g) K
        (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) := by
  rw [show riemannNormSq (scaleMetric c hc g) = (fun x => c⁻¹ ^ 2 * riemannNormSq g x) from
    funext (riemannNormSq_scaleMetric c hc g), integrableOn_scaleMetric_iff]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero (ne_of_gt hc)))) _

/-- The actual normalized Euler density is integrable for the scaled metric
exactly when it is integrable for the original one. -/
theorem integrableOn_metricEulerDensity4_scaleMetric_iff (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (K : Set M) :
    IntegrableOn (metricEulerDensity4 (scaleMetric c hc g)) K
      (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) (scaleMetric c hc g)) ↔
      IntegrableOn (metricEulerDensity4 g) K
        (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) := by
  rw [show metricEulerDensity4 (scaleMetric c hc g) =
    (fun x => c⁻¹ ^ 2 * metricEulerDensity4 g x) from
      funext (metricEulerDensity4_scaleMetric c hc g), integrableOn_scaleMetric_iff]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero (ne_of_gt hc)))) _

/-- In dimension four, scaling the metric by `c` scales an arbitrary scalar
integral by `c²`. This also respects Lean's totalized Bochner integral. -/
theorem integral_scaleMetric_four (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (f : M → ℝ) (K : Set M) :
    (∫ x in K, f x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) (scaleMetric c hc g)) =
      c ^ 2 * ∫ x in K, f x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g := by
  rw [volume_scaleMetric, Measure.restrict_smul, integral_smul_measure]
  have hd : Module.finrank ℝ Euclidean4 = 4 := by simp [Euclidean4]
  simp only [hd, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg c), smul_eq_mul]
  rw [show Real.sqrt c ^ 4 = c ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hc.le]]

/-- The full-tensor Riemann curvature energy is unchanged by constant positive
metric scaling in dimension four. -/
theorem integral_riemannNormSq_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (K : Set M) :
    (∫ x in K, riemannNormSq (scaleMetric c hc g) x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) (scaleMetric c hc g)) =
      ∫ x in K, riemannNormSq g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g := by
  simp_rw [riemannNormSq_scaleMetric]
  rw [integral_scaleMetric_four, integral_const_mul]
  field_simp [ne_of_gt hc]

/-- The canonical Ricci squared energy has the same invariance. -/
theorem integral_ricciNormSq_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (K : Set M) :
    (∫ x in K, ricciNormSq (scaleMetric c hc g) x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) (scaleMetric c hc g)) =
      ∫ x in K, ricciNormSq g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g := by
  simp_rw [ricciNormSq_scaleMetric]
  rw [integral_scaleMetric_four, integral_const_mul]
  field_simp [ne_of_gt hc]

/-- The squared scalar curvature energy has the same invariance. -/
theorem integral_scalarSq_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (K : Set M) :
    (∫ x in K, metricScalarAt (scaleMetric c hc g) x ^ 2
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) (scaleMetric c hc g)) =
      ∫ x in K, metricScalarAt g x ^ 2 ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g := by
  simp_rw [metricScalarAt_scaleMetric, mul_pow]
  rw [integral_scaleMetric_four, integral_const_mul]
  field_simp [ne_of_gt hc]

end IndexTheory
