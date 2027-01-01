/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.GaussianBound

/-!
# Exponential Gaussian bounds from actual annular support

Split the Gaussian into two equal factors. Actual vanishing on the inner ball
makes one factor exponentially small; the other retains its exact integrable
Gaussian mass. The input bound is not a bound on the output integral.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace GaussianFourier
variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine inner zero region gives exponential decay of the actual Gaussian
set integral, together with integrability of its vector-valued input. -/
theorem integrableOn_rexp_smul_and_annular_bound
    {h ρ B : ℝ} (hh : 0 < h) (hρ : 0 ≤ ρ) (hBn : 0 ≤ B) {L : Set V}
    {f : V → F} (hf : AEStronglyMeasurable f (volume.restrict L))
    (hB : ∀ᵐ v ∂volume.restrict L, ‖f v‖ ≤ B)
    (hzero : ∀ᵐ v ∂volume.restrict L, ‖v‖ < ρ → f v = 0) :
    IntegrableOn (fun v : V => Real.exp (-‖v‖ ^ 2 / (4 * h)) • f v) L ∧
      ‖∫ v : V in L, Real.exp (-‖v‖ ^ 2 / (4 * h)) • f v‖ ≤
        (8 * Real.pi * h) ^ ((Module.finrank ℝ V : ℝ) / 2) *
          (Real.exp (-ρ ^ 2 / (8 * h)) * B) := by
  let w (v : V) : ℝ := Real.exp (-‖v‖ ^ 2 / (8 * h))
  have hw : Continuous w := by fun_prop
  have hbound : ∀ᵐ v ∂volume.restrict L,
      ‖w v • f v‖ ≤ Real.exp (-ρ ^ 2 / (8 * h)) * B := by
    filter_upwards [hB, hzero] with v hv hz
    by_cases hin : ‖v‖ < ρ
    · rw [hz hin, smul_zero, norm_zero]
      positivity
    · have hr : ρ ≤ ‖v‖ := le_of_not_gt hin
      have hs : ρ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hρ hr 2
      have he : w v ≤ Real.exp (-ρ ^ 2 / (8 * h)) := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (neg_le_neg hs) (by positivity)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul he hv (norm_nonneg _) (Real.exp_pos _).le
  have hg := integrableOn_rexp_smul_and_norm_setIntegral_le
    (b := (8 * h)⁻¹) (by positivity) (mul_nonneg (Real.exp_pos _).le hBn)
    (f := fun v => w v • f v) (hw.aestronglyMeasurable.restrict.smul hf) hbound
  have heq (v : V) : Real.exp (-(8 * h)⁻¹ * ‖v‖ ^ 2) • (w v • f v) =
      Real.exp (-‖v‖ ^ 2 / (4 * h)) • f v := by
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hm : Real.pi / (8 * h)⁻¹ = 8 * Real.pi * h := by rw [div_inv_eq_mul]; ring
  simpa only [Pi.smul_apply, heq, hm] using hg

/-- The normalized annular Gaussian integral is bounded by the input bound
times its explicit exponentially small factor; all positive gaps are allowed. -/
theorem norm_normalized_gaussian_setIntegral_le_of_annular_support
    {h ρ B : ℝ} (hh : 0 < h) (hρ : 0 ≤ ρ) (hBn : 0 ≤ B) {L : Set V}
    {f : V → F} (hf : AEStronglyMeasurable f (volume.restrict L))
    (hB : ∀ᵐ v ∂volume.restrict L, ‖f v‖ ≤ B)
    (hzero : ∀ᵐ v ∂volume.restrict L, ‖v‖ < ρ → f v = 0) :
    ‖(4 * Real.pi * h) ^ (-(Module.finrank ℝ V : ℝ) / 2) •
      ∫ v : V in L, Real.exp (-‖v‖ ^ 2 / (4 * h)) • f v‖ ≤
        (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2) *
          Real.exp (-ρ ^ 2 / (8 * h)) * B := by
  have hb := (integrableOn_rexp_smul_and_annular_bound hh hρ hBn hf hB hzero).2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  calc
    _ ≤ (4 * Real.pi * h) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        ((8 * Real.pi * h) ^ ((Module.finrank ℝ V : ℝ) / 2) *
          (Real.exp (-ρ ^ 2 / (8 * h)) * B)) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos (by positivity) _).le
    _ = _ := by
      have heq : 8 * Real.pi * h = (4 * Real.pi * h) * 2 := by ring
      rw [heq, Real.mul_rpow (x := 4 * Real.pi * h) (y := 2)
        (z := (Module.finrank ℝ V : ℝ) / 2) (by positivity) (by positivity)]
      have hc : (4 * Real.pi * h) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
          (4 * Real.pi * h) ^ ((Module.finrank ℝ V : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity)]
        simp only [neg_div, neg_add_cancel, Real.rpow_zero]
      calc
        _ = ((4 * Real.pi * h) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
          (4 * Real.pi * h) ^ ((Module.finrank ℝ V : ℝ) / 2)) *
          ((2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2) *
            Real.exp (-ρ ^ 2 / (8 * h)) * B) := by ring
        _ = _ := by rw [hc, one_mul]

end GaussianFourier
