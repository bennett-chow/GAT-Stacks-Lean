/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.LogSobolevPositive
import RicciFlow.Analysis.Gaussian.EntropyContinuity
import RicciFlow.Analysis.Gaussian.MehlerGradient

/-! # Sharp Gaussian log-Sobolev for compactly supported tests -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The positive-density regularization has the sharp bound uniformly in epsilon. -/
theorem gaussianEntropy_sq_add_le {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) {ε : ℝ} (hε : 0 < ε) :
    gaussianEntropy (fun x => w x ^ 2 + ε) ≤
      2 * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂stdGaussian E := by
  let f (x : E) := w x ^ 2
  have hf : ContDiff ℝ 2 f := hw.pow 2
  have hfc : HasCompactSupport f := hc.comp_left (g := fun v : ℝ => v ^ 2) (by simp)
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨D, hD⟩ := (hf.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hfc.fderiv ℝ)
  have hF2 := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by simp)
  obtain ⟨H, hH⟩ := hF2.bounded_above_of_compact_support ((hfc.fderiv ℝ).fderiv ℝ)
  have hdf : fderiv ℝ (fun x => f x + ε) = fderiv ℝ f :=
    funext fun x => fderiv_add_const ε
  have hreg : ContDiff ℝ 2 (fun x => f x + ε) := hf.add contDiff_const
  have hp (x : E) : ε ≤ f x + ε := by dsimp [f]; nlinarith [sq_nonneg (w x)]
  have hregB (x : E) : ‖f x + ε‖ ≤ B + ε := by
    apply (norm_add_le _ _).trans
    simpa only [Real.norm_eq_abs ε, abs_of_pos hε] using add_le_add (hB x) le_rfl
  have hregD (x : E) : ‖fderiv ℝ (fun x => f x + ε) x‖ ≤ D := by
    rw [hdf]
    exact hD x
  have hregH (x : E) : ‖fderiv ℝ (fderiv ℝ (fun x => f x + ε)) x‖ ≤ H := by
    rw [hdf]
    exact hH x
  have he := gaussianEntropy_le_half_fisher hreg hε hp hregB hregD hregH
  have hfi := integrable_fisherDensity (hreg.of_le (by norm_num)) hε hp hregD
  have henergy : Integrable (fun x => ‖fderiv ℝ w x‖ ^ 2) (stdGaussian E) := by
    obtain ⟨C, hC⟩ := (hw.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
      (hc.fderiv ℝ)
    have hC0 := (norm_nonneg (fderiv ℝ w 0)).trans (hC 0)
    apply (integrable_const (C ^ 2)).mono'
      ((hw.continuous_fderiv (by norm_num)).norm.pow 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) hC0).mpr (hC x)
  have hpoint (x : E) : fisherDensity (fun y => f y + ε) x ≤ 4 * ‖fderiv ℝ w x‖ ^ 2 := by
    rw [fisherDensity, fderiv_add_const]
    dsimp only [f]
    rw [fderiv_fun_pow 2 (hw.differentiable (by norm_num) x)]
    norm_num only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    apply (div_le_iff₀ (by nlinarith [sq_nonneg (w x)] : 0 < w x ^ 2 + ε)).mpr
    nlinarith [mul_nonneg hε.le (sq_nonneg ‖fderiv ℝ w x‖)]
  have hi := integral_mono hfi (henergy.const_mul 4) hpoint
  rw [integral_const_mul] at hi
  linarith


/-- The sharp variance-one Gaussian logarithmic Sobolev inequality for real C2
compactly supported tests, of either sign and including the identically zero test. -/
theorem gaussianEntropy_sq_le {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) :
    gaussianEntropy (fun x => w x ^ 2) ≤
      2 * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂stdGaussian E := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n) : ε n ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hfc : HasCompactSupport (fun x => w x ^ 2) :=
    hc.comp_left (g := fun v : ℝ => v ^ 2) (by simp)
  obtain ⟨B, hB⟩ := (hw.continuous.pow 2).bounded_above_of_compact_support hfc
  have hm (n) : AEStronglyMeasurable (fun x => w x ^ 2 + ε n) (stdGaussian E) :=
    ((hw.continuous.pow 2).add continuous_const).aestronglyMeasurable
  have hb (n) (x : E) : ‖w x ^ 2 + ε n‖ ≤ B + 1 := by
    apply (norm_add_le _ _).trans
    exact add_le_add (hB x) (by simpa only [Real.norm_eq_abs, abs_of_pos (hε n)] using hε1 n)
  have hl (x : E) : Tendsto (fun n => w x ^ 2 + ε n) atTop (𝓝 (w x ^ 2)) := by
    simpa only [add_zero] using hε0.const_add (w x ^ 2)
  have he := tendsto_gaussianEntropy_of_uniform_bound hm hb hl
  exact le_of_tendsto he (Eventually.of_forall fun n => gaussianEntropy_sq_add_le hw hc (hε n))

/-- Canonical gradient form of the sharp compact-test Gaussian inequality. -/
theorem gaussianEntropy_sq_le_gradient {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) :
    gaussianEntropy (fun x => w x ^ 2) ≤
      2 * ∫ x, ‖gradient w x‖ ^ 2 ∂stdGaussian E := by
  simpa only [gradient, LinearIsometryEquiv.norm_map] using gaussianEntropy_sq_le hw hc

end RicciFlow.Analysis.Gaussian

