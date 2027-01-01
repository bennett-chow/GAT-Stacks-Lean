/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth approximation of real normal contractions

Normalized compact convolution preserves the sharp Lipschitz constant.
Subtracting its value at zero produces genuine smooth normal contractions.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology Convolution

namespace Real

private lemma bump_convolution_lipschitz (φ : ContDiffBump (0 : ℝ))
    (F : ℝ → ℝ) (hF : LipschitzWith 1 F) :
    LipschitzWith 1 (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) := by
  have hi (x : ℝ) : Integrable (fun t => φ.normed volume t * F (x - t)) volume := by
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        φ.continuous_normed hF.continuous.locallyIntegrable x
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, convolution_def,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub (hi x) (hi y)]
  calc
    |∫ t, φ.normed volume t * F (x - t) - φ.normed volume t * F (y - t)| ≤
        ∫ t, φ.normed volume t * |x - y| := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le ((φ.integrable_normed (μ := volume)).mul_const _)
      filter_upwards with t
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed _)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
      have h := hF.dist_le_mul (x - t) (y - t)
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right,
        Real.norm_eq_abs] using h
    _ = |x - y| := by rw [integral_mul_const, φ.integral_normed, one_mul]

private lemma smooth_normal_at_scale (F : ℝ → ℝ) (hF : LipschitzWith 1 F)
    (h0 : F 0 = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ LipschitzWith 1 f ∧
      (∀ t, |f t - F t| ≤ 2 * ε) ∧ (∀ t, |f t| ≤ |t|) ∧
      ∀ t, |deriv f t| ≤ 1 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let q : ℝ → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  have hq : ContDiff ℝ ∞ q :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hF.continuous.locallyIntegrable
  have hlq : LipschitzWith 1 q := bump_convolution_lipschitz φ F hF
  have herr (t : ℝ) : |q t - F t| ≤ ε := by
    apply φ.dist_normed_convolution_le hF.continuous.aestronglyMeasurable
    intro x hx
    have h := hF.dist_le_mul x t
    have hx' : dist x t < ε := hx
    have h' : dist (F x) (F t) ≤ dist x t := by
      simpa only [NNReal.coe_one, one_mul] using h
    exact h'.trans hx'.le
  let f : ℝ → ℝ := fun t => q t - q 0
  have hf : ContDiff ℝ ∞ f := hq.sub contDiff_const
  have hf0 : f 0 = 0 := sub_self _
  have hlf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [f, dist_sub_right] using hlq.dist_le_mul x y
  refine ⟨f, hf, hf0, hlf, ?_, ?_, ?_⟩
  · intro t
    have hz : |q 0| ≤ ε := by simpa only [h0, sub_zero] using herr 0
    calc
      |f t - F t| = |(q t - F t) - q 0| := by congr 1; dsimp only [f]; ring
      _ ≤ |q t - F t| + |q 0| := abs_sub _ _
      _ ≤ 2 * ε := by linarith [herr t]
  · intro t
    simpa only [hf0, NNReal.coe_one, one_mul, dist_zero_right, Real.norm_eq_abs] using
      hlf.dist_le_mul t 0
  · intro t
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using
      (norm_deriv_le_of_lipschitz (x₀ := t) hlf)

/-- Every real normal contraction admits smooth zero-preserving normal contractions
with a uniform quantitative error and the same sharp derivative bound. -/
theorem exists_smooth_normal_approximation (F : ℝ → ℝ) (hF : LipschitzWith 1 F)
    (h0 : F 0 = 0) :
    ∃ f : ℕ → ℝ → ℝ, ∀ n,
      ContDiff ℝ ∞ (f n) ∧ f n 0 = 0 ∧ LipschitzWith 1 (f n) ∧
      (∀ t, |f n t - F t| ≤ 2 / ((n : ℝ) + 1)) ∧
      (∀ t, |f n t| ≤ |t|) ∧ ∀ t, |deriv (f n) t| ≤ 1 := by
  have h (n : ℕ) := smooth_normal_at_scale F hF h0 (1 / ((n : ℝ) + 1))
    (by positivity)
  choose f hf using h
  refine ⟨f, fun n => ⟨(hf n).1, (hf n).2.1, (hf n).2.2.1, ?_,
    (hf n).2.2.2.2.1, (hf n).2.2.2.2.2⟩⟩
  intro t
  simpa only [mul_one_div] using (hf n).2.2.2.1 t

end Real
