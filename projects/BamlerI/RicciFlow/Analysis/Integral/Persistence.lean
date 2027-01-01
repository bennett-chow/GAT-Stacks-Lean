/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Energy lower bounds from a persistent nonnegative integral

Measurability and boundedness produce integrability; the zero case is explicit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology
namespace DifferentialGeometry.Analysis
open MeasureTheory Set Filter
open scoped Topology
lemma sq_le_energy_of_persistent_integral {q : ℝ → ℝ} {A a m N E : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hm : 0 < m) (hN : 0 ≤ N)
    (hT : a * A ≤ 1 / 4) (hE : 0 ≤ E)
    (hq : ∀ u ∈ Ioc 0 (a * A), q u ∈ Icc 0 N)
    (hlow : ∀ u ∈ Ioc 0 (a * A), m * A / 4 ≤ q u)
    (hmeas : AEStronglyMeasurable (fun u => 1 / (1 - u) * q u)
      (volume.restrict (Ioc 0 (a * A))))
    (henergy : 1 / 2 * (∫ u in (0 : ℝ)..a * A, 1 / (1 - u) * q u) ≤ E) :
    A ^ 2 ≤ 8 * E / (a * m) := by
  by_cases hz : A = 0
  · subst A
    simpa using (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hE) (mul_pos ha hm).le)
  have hT0 : 0 ≤ a * A := mul_nonneg ha.le hA
  have hi : IntervalIntegrable (fun u => 1 / (1 - u) * q u) volume 0 (a * A) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0]
    apply (integrable_const (2 * N)).mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hq0 := (hq u hu).1
    have hqN := (hq u hu).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hu1]
    have := mul_le_mul_of_nonneg_left hu.2 hN
    nlinarith [mul_nonneg hN (show 0 ≤ 1 / 4 - a * A by linarith)]
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo hT0
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => m * A / 4) volume 0 (a * A)) hi (by
      intro u hu
      have hu1 : 0 < 1 - u := by linarith [hu.2]
      have hq0 := (hq u ⟨hu.1, hu.2.le⟩).1
      apply (hlow u ⟨hu.1, hu.2.le⟩).trans
      rw [one_div, mul_comm, ← div_eq_mul_inv]
      apply (le_div_iff₀ hu1).mpr
      nlinarith [mul_nonneg hq0 hu.1.le])
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
  apply (le_div_iff₀ (mul_pos ha hm)).mpr
  nlinarith
end DifferentialGeometry.Analysis
