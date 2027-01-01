/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ExpandingCutoffs
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Extending compact-test Poincare inequalities to smooth finite-energy tests -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
open MeasureTheory ProbabilityTheory
namespace RicciFlow.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A compact C2 test Poincare inequality extends to all C2 functions whose
value and derivative are square integrable for the actual probability measure.
The cutoffs and dominated-convergence bounds are constructed in the proof. -/
theorem variance_le_integral_fderiv_sq_of_compact_test
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ}
    (hP : ∀ w : E → ℝ, ContDiff ℝ 2 w → HasCompactSupport w →
      variance w μ ≤ K * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hL : MemLp f 2 μ)
    (hE : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ) :
    variance f μ ≤ K * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  obtain ⟨C, hC, χ, hχ, hb, hd, hloc⟩ := Calculus.exists_expanding_smooth_cutoffs (E := E)
  let F (n : ℕ) (x : E) := χ n x * f x
  have hF (n : ℕ) : ContDiff ℝ 2 (F n) := ((hχ n).1.of_le (by simp)).mul hf
  have hFc (n : ℕ) : HasCompactSupport (F n) := (hχ n).2.mul_right
  have hχb (n : ℕ) (x : E) : ‖χ n x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb n x).1]
    exact (hb n x).2
  have hFb (n : ℕ) (x : E) : ‖F n x‖ ≤ ‖f x‖ := by
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχb n x)
  have hFL (n : ℕ) : MemLp (F n) 2 μ :=
    hL.mono (hF n).continuous.aestronglyMeasurable (Eventually.of_forall (hFb n))
  have hgerm (x : E) : ∀ᶠ n in atTop, F n =ᶠ[𝓝 x] f := by
    filter_upwards [hloc {x} (isCompact_singleton)] with n hn
    filter_upwards [hn x (mem_singleton x)] with y hy
    simp only [F, hy, one_mul]
  have hlim (x : E) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    tendsto_const_nhds.congr' ((hgerm x).mono fun n hn => hn.eq_of_nhds.symm)
  have hdlim (x : E) : Tendsto (fun n => ‖fderiv ℝ (F n) x‖ ^ 2)
      atTop (𝓝 (‖fderiv ℝ f x‖ ^ 2)) :=
    tendsto_const_nhds.congr' ((hgerm x).mono fun n hn => by
      change ‖fderiv ℝ f x‖ ^ 2 = ‖fderiv ℝ (F n) x‖ ^ 2
      rw [hn.fderiv_eq])
  have hdb (n : ℕ) (x : E) : ‖fderiv ℝ (F n) x‖ ≤ ‖fderiv ℝ f x‖ + C * ‖f x‖ := by
    have hdC : ‖fderiv ℝ (χ n) x‖ ≤ C := (hd n x).trans
      (div_le_self hC (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
    dsimp only [F]
    rw [fderiv_fun_mul ((hχ n).1.differentiable (by simp) x) (hf.differentiable (by norm_num) x)]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hχb n x))
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hdC (norm_nonneg (f x)))
  let B (x : E) := 2 * ‖fderiv ℝ f x‖ ^ 2 + (2 * C ^ 2) * f x ^ 2
  have hBi : Integrable B μ := (hE.const_mul 2).add (hL.integrable_sq.const_mul (2 * C ^ 2))
  have hB (n : ℕ) (x : E) : ‖‖fderiv ℝ (F n) x‖ ^ 2‖ ≤ B x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hh := (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))).mpr (hdb n x)
    have hs := sq_nonneg (‖fderiv ℝ f x‖ - C * ‖f x‖)
    calc
      _ ≤ 2 * ‖fderiv ℝ f x‖ ^ 2 + 2 * (C * ‖f x‖) ^ 2 := by
        nlinarith only [hh, hs]
      _ = B x := by
        simp only [B, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
  have hm := tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (hF n).continuous.aestronglyMeasurable) (hL.integrable (by norm_num)).norm
    (fun n => Eventually.of_forall (hFb n)) (Eventually.of_forall hlim)
  have hsq := tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
    (fun n => ((hF n).continuous.pow 2).aestronglyMeasurable) hL.integrable_sq
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hFb n x)
      simpa only [Real.norm_eq_abs, sq_abs, Pi.pow_apply] using hh)
    (Eventually.of_forall fun x => (hlim x).pow 2)
  have hgrad := tendsto_integral_of_dominated_convergence B
    (fun n => (((hF n).continuous_fderiv (by norm_num)).norm.pow 2).aestronglyMeasurable)
    hBi (fun n => Eventually.of_forall (hB n)) (Eventually.of_forall hdlim)
  have hv : Tendsto (fun n => variance (F n) μ) atTop (𝓝 (variance f μ)) := by
    simp_rw [variance_eq_sub (hFL _), variance_eq_sub hL]
    exact hsq.sub (hm.pow 2)
  exact le_of_tendsto_of_tendsto hv (hgrad.const_mul K)
    (Eventually.of_forall fun n => hP (F n) (hF n) (hFc n))

end RicciFlow.Analysis
