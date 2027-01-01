/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The truncated inverse radius in four-dimensional polar coordinates -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal

namespace BryantBlueprint
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable [mV : MeasurableSpace V] [BorelSpace V]

/-- Four-dimensional polar integration gives the exact mass of a truncated
inverse-radius density. The bound includes the origin, a null point. -/
theorem lintegral_inverse_radius (μ : Measure V) [μ.IsAddHaarMeasure] {t K : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K) :
    ∫⁻ x : V, ENNReal.ofReal ((Ioc 0 t).indicator (fun r : ℝ => K / r) ‖x‖) ∂μ =
      ENNReal.ofReal (4 * μ.real (ball 0 1) * K / 3 * t ^ 3) := by
  let F := (Ioc 0 t).indicator (fun r : ℝ => K / r)
  let P := (Ioc 0 t).indicator (fun r : ℝ => K * r ^ 2)
  have hpol (r : ℝ) : r ^ (Module.finrank ℝ V - 1) • F r = P r := by
    by_cases hr : r ∈ Ioc 0 t
    · simp only [F, P, indicator_of_mem hr, finrank_euclideanSpace_fin, Nat.reduceSub,
        smul_eq_mul]
      field_simp [hr.1.ne']
    · simp [F, P, hr]
  have hnn (x : V) : 0 ≤ F ‖x‖ := by
    by_cases hx : ‖x‖ ∈ Ioc 0 t
    · simpa only [F, indicator_of_mem hx] using div_nonneg hK (norm_nonneg x)
    · simp [F, hx]
  have hPint : IntegrableOn P (Ioi 0) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact ((continuous_const.mul (continuous_id.pow 2)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hFint : Integrable (fun x : V => F ‖x‖) μ := by
    rw [integrable_fun_norm_addHaar μ]
    simpa only [hpol] using hPint
  rw [← ofReal_integral_eq_lintegral_ofReal hFint (.of_forall hnn)]
  congr 1
  rw [integral_fun_norm_addHaar μ F]
  have hfun : (fun y : ℝ => y ^ (Module.finrank ℝ V - 1) • F y) = P := funext hpol
  rw [hfun]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  have hI : ∫ y in Ioi 0, P y = ∫ y in Ioc 0 t, K * y ^ 2 := by
    rw [show P = (Ioc 0 t).indicator (fun y : ℝ => K * y ^ 2) from rfl,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr]
    exact fun y hy => hy.1
  rw [hI, integral_const_mul, ← intervalIntegral.integral_of_le ht, integral_pow]
  norm_num
  ring

end BryantBlueprint
