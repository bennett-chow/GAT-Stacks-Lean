/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.ProductVolume
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # The two-dimensional integrable Schwarzschild radial weight -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Schwarzschild

def radialKernel (x : E2) : ℝ := 1 / (1 + ‖x‖^2)^2

theorem radialKernel_nonneg (x : E2) : 0 ≤ radialKernel x := by unfold radialKernel; positivity

theorem measurable_radialKernel : Measurable radialKernel := by unfold radialKernel; fun_prop

def radialKernelIntegral := ∫⁻ x : E2, ENNReal.ofReal (radialKernel x)

theorem radialKernelIntegral_ne_top : radialKernelIntegral ≠ ⊤ := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure E2)) (r := 4)
    (by norm_num [finrank_euclideanSpace_fin])
  have hI : Integrable radialKernel := h.congr (Filter.Eventually.of_forall (fun x => by
    norm_num [radialKernel,Real.rpow_neg,Real.rpow_two,one_div]))
  exact hI.lintegral_lt_top.ne

theorem scaled_radial_kernel {m : ℝ} (hm : 0 < m) (x : E2) :
    m^2 / (productRadius m x)^2 = radialKernel ((2*m)⁻¹ • x) := by
  unfold productRadius radialKernel
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp
  ring

theorem lintegral_radial_weight {m : ℝ} (hm : 0 < m) :
    (∫⁻ x : E2, ENNReal.ofReal (m^2 / (productRadius m x)^2)) =
      ENNReal.ofReal ((2*m)^2) * radialKernelIntegral := by
  have hL (x : E2) := scaled_radial_kernel hm x
  simp_rw [hL]
  rw [← lintegral_map (measurable_radialKernel.ennreal_ofReal)
    (show Measurable (fun x : E2 => (2*m)⁻¹ • x) by fun_prop),
    Measure.map_addHaar_smul volume (by positivity),lintegral_smul_measure,smul_eq_mul]
  rw [finrank_euclideanSpace_fin,inv_pow,inv_inv,abs_of_nonneg (sq_nonneg _)]
  rfl

end DifferentialGeometry.Schwarzschild
