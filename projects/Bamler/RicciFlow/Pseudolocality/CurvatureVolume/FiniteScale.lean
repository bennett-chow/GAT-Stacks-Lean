/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.BoundedTime

/-!
# A finite universal cutoff scale for the point-selection contradiction

Once the time-curvature product is at most one, a single sufficiently large
cutoff radius replaces the sequence argument. The scale depends only on the
dimension, the fixed cutoff profile, and a prescribed positive upper bound.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Topology
namespace RicciFlow.Pseudolocality

/-- Spatial scale retaining a fixed exponential buffer for rescaled cap four. -/
def finiteSelectionScale (n : ℕ) (w : ℝ) : ℝ :=
  1 / (32 * Real.exp (4 * (n : ℝ) ^ 2) * w)

theorem finiteSelectionScale_pos (n : ℕ) {w : ℝ} (hw : 0 < w) :
    0 < finiteSelectionScale n w := by
  unfold finiteSelectionScale
  positivity

theorem finiteSelectionScale_tendsto (n : ℕ) :
    Tendsto (finiteSelectionScale n) atTop (𝓝 0) := by
  have hi : Tendsto (fun w : ℝ => w⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  convert hi.const_mul (1 / (32 * Real.exp (4 * (n : ℝ) ^ 2))) using 1 <;>
    simp [funext_iff, finiteSelectionScale, div_eq_mul_inv, mul_comm]

/-- The point-selection radius contains the cutoff after the worst allowed distortion. -/
theorem finiteSelectionScale_buffer (n : ℕ) {w : ℝ} (hw : 0 < w) :
    2 * w = Real.exp (-(4 * (n : ℝ) ^ 2)) *
      (1 / (16 * finiteSelectionScale n w)) := by
  rw [Real.exp_neg]
  unfold finiteSelectionScale
  field_simp
  ring

/-- One universal finite choice makes the curvature-square majorant strictly
less than one, while meeting any prescribed positive upper scale bound. -/
theorem exists_finite_selection_scale (n : ℕ) (Csq : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ w : ℝ, 1 ≤ w ∧ 0 < finiteSelectionScale n w ∧ finiteSelectionScale n w ≤ b ∧
      Real.exp (rmTowerCost n 0 * 4) *
        (finiteSelectionScale n w ^ 4 + 288 * curvatureCutoffError n 4 Csq w) < 1 := by
  have he := finiteSelectionScale_tendsto n
  have hc := curvatureCutoffError_tendsto n 4 Csq
  have hl : Tendsto (fun w => Real.exp (rmTowerCost n 0 * 4) *
      (finiteSelectionScale n w ^ 4 + 288 * curvatureCutoffError n 4 Csq w))
      atTop (𝓝 0) := by
    simpa using ((he.pow 4).add (hc.const_mul 288)).const_mul (Real.exp (rmTowerCost n 0 * 4))
  obtain ⟨w, hw, heps, hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((he.eventually_lt_const hb).and
      (hl.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)))).exists
  exact ⟨w, hw, finiteSelectionScale_pos n (by linarith), heps.le, hsmall⟩

/-- Curvature above the reciprocal square gives the required spatial budget. -/
theorem div_sqrt_le_scale_of_inverse_square_le {ε Q A : ℝ}
    (hε : 0 < ε) (hQ : 1 / ε ^ 2 ≤ Q) (hA : 0 ≤ A) :
    A / Real.sqrt Q ≤ A * ε := by
  have hs : ε⁻¹ ≤ Real.sqrt Q := Real.le_sqrt_of_sq_le (by
    simpa only [one_div, inv_pow] using hQ)
  have hh := one_div_le_one_div_of_le (inv_pos.mpr hε) hs
  have hi : (Real.sqrt Q)⁻¹ ≤ ε := by simpa only [one_div, inv_inv] using hh
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hi hA

end RicciFlow.Pseudolocality
