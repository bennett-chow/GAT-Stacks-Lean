/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.TestPointVariation
import RicciFlow.Geometry.Metric.PositiveRescaling

/-! Changing the length unit in the mean squared-distance estimate. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace DifferentialGeometry

/-- The factor of the squared length scale disappears exactly when distances are rescaled. -/
theorem lintegral_quadraticContractionError_inv_scale {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (d : X → X → ℝ) (o : X) (P : X → X)
    {a t ε : ℝ} (ht : 0 < t)
    (h : (∫⁻ p in S ×ˢ S, ‖quadraticContractionError d o a P p.1 p.2‖ₑ ∂μ.prod μ) ≤
      ENNReal.ofReal (ε * t ^ 2) * (μ S) ^ 2) :
    (∫⁻ p in S ×ˢ S, ‖quadraticContractionError (fun x y => t⁻¹ * d x y) o a P p.1 p.2‖ₑ
      ∂μ.prod μ) ≤ ENNReal.ofReal ε * (μ S) ^ 2 := by
  simp only [quadraticContractionError_scale, enorm_mul]
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul' le_rfl h).trans_eq
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 2
  field_simp [ht.ne']

end DifferentialGeometry
