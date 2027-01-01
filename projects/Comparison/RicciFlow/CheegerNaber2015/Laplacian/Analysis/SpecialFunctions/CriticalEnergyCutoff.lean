/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientKato
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile

/-! Quantitative smooth critical-set tests for square-root energies. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle Analysis
private theorem scaled_profile_deriv {R : ℝ} (t : ℝ) :
    deriv (fun s => CutoffProfile.value (s / R)) t = deriv CutoffProfile.value (t / R) / R := by
  have hh := ((CutoffProfile.contDiff.differentiable (by simp) (t / R)).hasDerivAt.comp t
    ((hasDerivAt_id t).div_const R)).deriv
  simpa only [Function.comp_def, id_eq, one_div, one_mul, div_eq_mul_inv] using hh

private theorem scaled_profile_deriv2 {R : ℝ} (t : ℝ) :
    deriv (deriv (fun s => CutoffProfile.value (s / R))) t =
      deriv (deriv CutoffProfile.value) (t / R) / R ^ 2 := by
  have hderiv : Differentiable ℝ (deriv CutoffProfile.value) :=
    ((CutoffProfile.contDiff.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).deriv' (n := 1)).differentiable
      (by simp)
  have heq : deriv (fun s => CutoffProfile.value (s / R)) =
      fun s => deriv CutoffProfile.value (s / R) / R := funext scaled_profile_deriv
  rw [heq]
  have hh := (((hderiv (t / R)).hasDerivAt.comp t
    ((hasDerivAt_id t).div_const R)).div_const R).deriv
  simp only [Function.comp_def, id_eq, one_div] at hh
  convert hh using 1
  ring

/-- The energy cutoffs have scale-independent weighted first and second
derivative bounds, with zero extension at zero energy. -/
theorem sqrt_mul_abs_scaled_cutoff_derivatives_le
    {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    Real.sqrt s * |deriv (fun t => CutoffProfile.value (t / ε)) s| ≤
        2 * CutoffProfile.derivBound / Real.sqrt s ∧
      Real.sqrt s * |deriv (deriv (fun t => CutoffProfile.value (t / ε))) s| ≤
        4 * CutoffProfile.derivBound / Real.sqrt s ^ 3 := by
  let q := Real.sqrt s
  let D := CutoffProfile.derivBound
  have hD : 0 ≤ D := CutoffProfile.derivBound_nonneg
  have hq : 0 ≤ q := Real.sqrt_nonneg s
  have hq2 : q ^ 2 = s := Real.sq_sqrt hs
  rw [scaled_profile_deriv, scaled_profile_deriv2, abs_div, abs_div,
    abs_of_pos hε, abs_of_nonneg (sq_nonneg ε)]
  change q * (|deriv CutoffProfile.value (s / ε)| / ε) ≤ 2 * D / q ∧
    q * (|deriv (deriv CutoffProfile.value) (s / ε)| / ε ^ 2) ≤ 4 * D / q ^ 3
  by_cases hz : q = 0
  · simp only [hz, zero_mul, div_zero, zero_pow (by decide : 3 ≠ 0), le_refl, and_self]
  have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
  by_cases hlarge : 2 ≤ s / ε
  · rw [CutoffProfile.deriv_zero_of_ge hlarge, CutoffProfile.deriv2_zero_of_ge hlarge,
      abs_zero, zero_div, zero_div, mul_zero]
    constructor <;> positivity
  have hsmall : q ^ 2 ≤ 2 * ε := by
    have h := (div_lt_iff₀ hε).mp (not_le.mp hlarge)
    nlinarith only [h, hq2]
  have hsmall2 : (q ^ 2) ^ 2 ≤ (2 * ε) ^ 2 :=
    (sq_le_sq₀ (sq_nonneg q) (by positivity)).mpr hsmall
  constructor
  · apply (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (CutoffProfile.abs_deriv_le_derivBound _) hε.le) hq).trans
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hε hqpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsmall hD]
  · apply (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (CutoffProfile.abs_deriv2_le_derivBound _)
        (sq_nonneg ε)) hq).trans
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos hε) (pow_pos hqpos 3)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsmall2 hD]

end DifferentialGeometry
