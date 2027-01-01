/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAverages

/-! # The real gradient of the averaged distance -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- For every strict upper bound require only a local increment
estimate from the origin. The radius may depend on the bound. -/
def nativeDiscGradientContract : Prop :=
  ∀ (U : ℂ → ℝ) (m : ℝ), DifferentiableAt ℝ U 0 →
    (∀ M : ℝ, m < M → ∀ᶠ b in 𝓝 (0 : ℂ), (U b - U 0) ^ 2 ≤ ‖b‖ ^ 2 * M) →
    let A := fderiv ℝ U 0
    (∀ e : ℂ, (A e) ^ 2 ≤ ‖e‖ ^ 2 * m) ∧
    (A 1) ^ 2 + (A Complex.I) ^ 2 ≤ m

open Complex

private theorem increment_limit (U : ℂ → ℝ) (e : ℂ) (M : ℝ) (hU : DifferentiableAt ℝ U 0)
    (hM : ∀ᶠ b in 𝓝 (0 : ℂ), (U b - U 0) ^ 2 ≤ ‖b‖ ^ 2 * M) :
    (fderiv ℝ U 0 e) ^ 2 ≤ ‖e‖ ^ 2 * M := by
  have hd : HasDerivAt (fun t : ℝ => U (t • e)) (fderiv ℝ U 0 e) 0 := by
    simpa only [one_smul, Function.comp_def] using
      hU.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).smul_const e) (by simp)
  have ht : Tendsto (fun t : ℝ => t • e) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ContinuousWithinAt, zero_smul] using
      (show Continuous (fun t : ℝ => t • e) by fun_prop).continuousWithinAt (x := 0) (s := Ioi 0)
  apply le_of_tendsto (hd.tendsto_slope_zero_right.pow 2)
  filter_upwards [ht.eventually hM, self_mem_nhdsWithin] with t h ht'
  have hpos : 0 < t := ht'
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_pow] at h
  rw [zero_add, zero_smul, smul_eq_mul, mul_pow, inv_pow]
  exact (inv_mul_le_iff₀ (by positivity : 0 < t ^ 2)).mpr (by rwa [← mul_assoc])

/-- Test the real differential in the direction of both
components together, with a separate zero case. -/
theorem native_disc_gradient : nativeDiscGradientContract := by
  intro U m hU hb A
  have h (e : ℂ) : (A e) ^ 2 ≤ ‖e‖ ^ 2 * m := by
    have ht : Tendsto id (𝓝[>] m) (𝓝 m) := tendsto_id.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (ht.const_mul (‖e‖ ^ 2))
    filter_upwards [self_mem_nhdsWithin] with M hM
    exact increment_limit U e M hU (hb M hM)
  refine ⟨h, ?_⟩
  let z : ℂ := (A 1) • (1 : ℂ) + (A I) • I
  let q := (A 1) ^ 2 + (A I) ^ 2
  have hz : A z = q := by simp only [z, q, map_add, map_smul, smul_eq_mul, sq]
  have hn : ‖z‖ ^ 2 = q := by
    have hh := sq_norm_sub_sq_re z
    have hr : z.re = A 1 := by simp [z]
    have hi : z.im = A I := by simp [z]
    rw [hr, hi] at hh
    unfold q
    linarith
  have hm : 0 ≤ m := (sq_nonneg _).trans (show (A 1) ^ 2 ≤ m by simpa using h 1)
  rcases (show 0 ≤ q by unfold q; positivity).eq_or_lt with hq | hq
  · exact hq.ge.trans hm
  have hl := h z
  rw [hz, hn, sq] at hl
  exact le_of_mul_le_mul_left hl hq

end DifferentialGeometry.PDE.RicciFlow
end
