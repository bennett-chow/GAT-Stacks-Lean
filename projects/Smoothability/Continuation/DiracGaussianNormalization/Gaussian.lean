import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Exact normalization of the Euclidean heat Gaussian in every finite dimension. -/

noncomputable section
open MeasureTheory

namespace GaussianFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The heat Gaussian has total mass one for every positive time, including dimension zero. -/
theorem integral_heat_gaussian {t : ℝ} (ht : 0 < t) :
    ∫ v : E, (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖v‖ ^ 2 / (4 * t)) = 1 := by
  have hscale : 0 < 4 * Real.pi * t := by positivity
  have heq (v : E) : -‖v‖ ^ 2 / (4 * t) = -(1 / (4 * t)) * ‖v‖ ^ 2 := by ring
  simp_rw [heq]
  rw [integral_const_mul, integral_rexp_neg_mul_sq_norm (by positivity : 0 < 1 / (4 * t))]
  have hbase : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by
    rw [one_div, div_inv_eq_mul]
    ring
  rw [hbase, neg_div, Real.rpow_neg hscale.le,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hscale _).ne']

/-- Integrability follows from the actual nonzero Gaussian integral. -/
theorem integrable_heat_gaussian {t : ℝ} (ht : 0 < t) :
    Integrable (fun v : E => (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖v‖ ^ 2 / (4 * t))) :=
  Integrable.of_integral_ne_zero (by rw [integral_heat_gaussian ht]; exact one_ne_zero)

end GaussianFourier
