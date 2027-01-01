/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.Bump
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sharp Gaussian second-moment threshold (ER-MODEL-gaussian-moment-threshold)

Actual nonnegative smooth bounded tests under N(0,1) and N(sqrt(2A),1).
The first mean vanishes, the transported mean tends to exp(-A), and the
logarithmic second-moment ratio tends to 1/(4A). No uniform bound in L is
assumed or supplied. These are freely constructed tests, not entropy defects.

An explicit Gaussian bump replaces the blueprint proof's smooth tail step;
see evidence/GaussianMomentThreshold/ALTERNATIVE-PROOF.txt. The existential
statement and all constants are unchanged. Original paper and blueprint
sources are preserved.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal ContDiff

namespace ProbabilityTheory

/-- Smooth bounded test, normalized by its actual standard Gaussian mean. -/
def gaussianMomentThresholdTest (a L z : ℝ) : ℝ :=
  (Real.exp (-a*L) / (∫ x, Real.exp (-L^2*(x-L)^2) ∂gaussianReal 0 1)) *
    Real.exp (-L^2*(z-L)^2)

theorem gaussianMomentThreshold_mean_pos (L : ℝ) :
    0 < ∫ x, Real.exp (-L^2*(x-L)^2) ∂gaussianReal 0 1 := by
  rw [integral_gaussianBump _ _ (sq_nonneg L)]
  positivity

theorem gaussianMomentThresholdTest_pos (a L z : ℝ) :
    0 < gaussianMomentThresholdTest a L z :=
  mul_pos (div_pos (Real.exp_pos _) (gaussianMomentThreshold_mean_pos L)) (Real.exp_pos _)

theorem contDiff_gaussianMomentThresholdTest (a L : ℝ) :
    ContDiff ℝ ∞ (gaussianMomentThresholdTest a L) := by
  unfold gaussianMomentThresholdTest
  fun_prop

theorem gaussianMomentThresholdTest_bounded (a L : ℝ) :
    ∃ C : ℝ, ∀ z, |gaussianMomentThresholdTest a L z| ≤ C := by
  refine ⟨Real.exp (-a*L) / (∫ x, Real.exp (-L^2*(x-L)^2) ∂gaussianReal 0 1), ?_⟩
  intro z
  rw [abs_of_pos (gaussianMomentThresholdTest_pos a L z)]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg L, sq_nonneg (z-L)])

theorem integrable_gaussianMomentThresholdTest (a L m : ℝ) :
    Integrable (gaussianMomentThresholdTest a L) (gaussianReal m 1) :=
  (integrable_gaussianBump m L (sq_nonneg L)).const_mul _

theorem integral_gaussianMomentThresholdTest (a L : ℝ) :
    (∫ z, gaussianMomentThresholdTest a L z ∂gaussianReal 0 1) = Real.exp (-a*L) := by
  unfold gaussianMomentThresholdTest
  rw [integral_const_mul, div_mul_cancel₀ _ (ne_of_gt (gaussianMomentThreshold_mean_pos L))]

/-- Exact expectation under every shifted Gaussian. -/
theorem integral_gaussianMomentThresholdTest_shift (a L m : ℝ) :
    (∫ z, gaussianMomentThresholdTest a L z ∂gaussianReal m 1) =
      Real.exp (-a*L + (2*m*L^3-m^2*L^2)/(1+2*L^2)) := by
  unfold gaussianMomentThresholdTest
  rw [integral_const_mul, integral_gaussianBump _ _ (sq_nonneg L),
    integral_gaussianBump _ _ (sq_nonneg L)]
  simp only [sub_zero]
  have hd : 1+2*L^2 ≠ 0 := by positivity
  have hr : Real.sqrt (1+2*L^2) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, mul_comm (Real.exp _) ((Real.sqrt _)⁻¹ * _),
    mul_assoc, mul_div_mul_left _ _ (inv_ne_zero hr), ← Real.exp_add, ← Real.exp_sub]
  congr 1
  field_simp
  ring

/-- The square of the constructed test is genuinely integrable. -/
theorem integrable_sq_gaussianMomentThresholdTest (a L m : ℝ) :
    Integrable (fun z => gaussianMomentThresholdTest a L z ^ 2) (gaussianReal m 1) := by
  have he : (fun z => gaussianMomentThresholdTest a L z ^ 2) =
      (fun z => (Real.exp (-a*L) /
        (∫ x, Real.exp (-L^2*(x-L)^2) ∂gaussianReal 0 1))^2 *
          Real.exp (-(2*L^2)*(z-L)^2)) := by
    funext z
    rw [gaussianMomentThresholdTest, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [he]
  exact (integrable_gaussianBump m L (by positivity : 0 ≤ 2*L^2)).const_mul _

theorem integral_sq_gaussianMomentThresholdTest (a L : ℝ) :
    (∫ z, gaussianMomentThresholdTest a L z ^ 2 ∂gaussianReal 0 1) =
      (Real.exp (-a*L) /
        (∫ x, Real.exp (-L^2*(x-L)^2) ∂gaussianReal 0 1))^2 *
      (∫ x, Real.exp (-(2*L^2)*(x-L)^2) ∂gaussianReal 0 1) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [gaussianMomentThresholdTest, mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

theorem integral_sq_gaussianMomentThresholdTest_pos (a L : ℝ) :
    0 < ∫ z, gaussianMomentThresholdTest a L z ^ 2 ∂gaussianReal 0 1 := by
  rw [integral_sq_gaussianMomentThresholdTest,
    integral_gaussianBump _ _ (by positivity : 0 ≤ 2*L^2)]
  exact mul_pos (sq_pos_of_pos (div_pos (Real.exp_pos _)
    (gaussianMomentThreshold_mean_pos L))) (by positivity)

/-- Exact logarithmic second moment, before taking a maximum with one. -/
theorem log_integral_sq_gaussianMomentThresholdTest (a L : ℝ) :
    Real.log (∫ z, gaussianMomentThresholdTest a L z ^ 2 ∂gaussianReal 0 1) =
      -2*a*L + Real.log (1+2*L^2) - Real.log (1+4*L^2)/2 +
        2*L^4/(1+2*L^2) - 2*L^4/(1+4*L^2) := by
  have hm := gaussianMomentThreshold_mean_pos L
  have hm2 : 0 < ∫ x, Real.exp (-(2*L^2)*(x-L)^2) ∂gaussianReal 0 1 := by
    rw [integral_gaussianBump _ _ (by positivity : 0 ≤ 2*L^2)]
    positivity
  rw [integral_sq_gaussianMomentThresholdTest, Real.log_mul (by positivity) hm2.ne',
    Real.log_pow, Real.log_div (Real.exp_ne_zero _) hm.ne', Real.log_exp,
    log_integral_gaussianBump _ _ (sq_nonneg L),
    log_integral_gaussianBump _ _ (by positivity : 0 ≤ 2*L^2)]
  simp only [sub_zero]
  have he : 1+2*(2*L^2)=1+4*L^2 := by ring
  rw [he]
  ring


private theorem tendsto_sq_div_one_add_mul_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => L^2/(1+c*L^2)) atTop (𝓝 (1/c)) := by
  have hi := (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0))
  have hi2 : Tendsto (fun L : ℝ => L⁻¹^2+c) atTop (𝓝 c) := by
    simpa using (hi.pow 2).add_const c
  have h : Tendsto (fun L : ℝ => 1/(L⁻¹^2+c)) atTop (𝓝 (1/c)) :=
    tendsto_const_nhds.div hi2 hc.ne'
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  field_simp

private theorem tendsto_id_div_one_add_mul_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => L/(1+c*L^2)) atTop (𝓝 0) := by
  have h := (tendsto_sq_div_one_add_mul_sq hc).mul
    (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0))
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  field_simp

private theorem tendsto_log_one_add_mul_sq_div_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => Real.log (1+c*L^2)/L^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℝ => 1+c*L^2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc)
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hi := (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0))
  have h := hlog.mul ((hi.pow 2).add_const c)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have hd : 1+c*L^2 ≠ 0 := by positivity
  dsimp
  field_simp

/-- The actual standard-Gaussian mean vanishes for a positive displacement. -/
theorem tendsto_integral_gaussianMomentThresholdTest {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => ∫ z, gaussianMomentThresholdTest a L z ∂gaussianReal 0 1)
      atTop (𝓝 0) := by
  simp_rw [integral_gaussianMomentThresholdTest]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))

/-- The actual shifted-Gaussian mean has a strictly positive limit. -/
theorem tendsto_integral_gaussianMomentThresholdTest_shift (a : ℝ) :
    Tendsto (fun L : ℝ => ∫ z, gaussianMomentThresholdTest a L z ∂gaussianReal a 1)
      atTop (𝓝 (Real.exp (-a^2/2))) := by
  have h := ((tendsto_id_div_one_add_mul_sq (by norm_num : (0:ℝ)<2)).const_mul (-a)).sub
    ((tendsto_sq_div_one_add_mul_sq (by norm_num : (0:ℝ)<2)).const_mul (a^2))
  have he : Tendsto (fun L : ℝ => -a*(L/(1+2*L^2))-a^2*(L^2/(1+2*L^2)))
      atTop (𝓝 (-a^2/2)) := by convert h using 1; simp; ring
  apply he.rexp.congr'
  filter_upwards with L
  rw [integral_gaussianMomentThresholdTest_shift]
  congr 1
  have hd : 1+2*L^2 ≠ 0 := by positivity
  field_simp
  ring

/-- Leading growth of the actual logarithmic second moment. -/
theorem tendsto_log_secondMoment_gaussianMomentThresholdTest (a : ℝ) :
    Tendsto (fun L : ℝ =>
      Real.log (∫ z, gaussianMomentThresholdTest a L z ^ 2 ∂gaussianReal 0 1) / L^2)
      atTop (𝓝 (1/2)) := by
  have hi := (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0))
  have h := ((((hi.const_mul (-2*a)).add
    (tendsto_log_one_add_mul_sq_div_sq (by norm_num : (0:ℝ)<2))).sub
    ((tendsto_log_one_add_mul_sq_div_sq (by norm_num : (0:ℝ)<4)).div_const 2)).add
    ((tendsto_sq_div_one_add_mul_sq (by norm_num : (0:ℝ)<2)).const_mul 2)).sub
    ((tendsto_sq_div_one_add_mul_sq (by norm_num : (0:ℝ)<4)).const_mul 2)
  have hh : Tendsto (fun L : ℝ => -2*a*L⁻¹ + Real.log (1+2*L^2)/L^2 -
      (Real.log (1+4*L^2)/L^2)/2 + 2*(L^2/(1+2*L^2)) - 2*(L^2/(1+4*L^2)))
      atTop (𝓝 (1/2)) := by convert h using 1; norm_num
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [log_integral_sq_gaussianMomentThresholdTest]
  field_simp

private theorem log_max_one {x : ℝ} (hx : 0 < x) :
    Real.log (max 1 x) = max 0 (Real.log x) := by
  by_cases h : 1 ≤ x
  · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
  · rw [max_eq_left (le_of_not_ge h), Real.log_one,
      max_eq_left (Real.log_nonpos hx.le (le_of_not_ge h))]

/-- Critical second-moment growth in terms of the actual first and second moments. -/
theorem tendsto_gaussianMomentThreshold_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ =>
      Real.log (max 1 (∫ z, gaussianMomentThresholdTest a L z ^ 2 ∂gaussianReal 0 1)) /
      (Real.log (1/(∫ z, gaussianMomentThresholdTest a L z ∂gaussianReal 0 1)))^2)
      atTop (𝓝 (1/(2*a^2))) := by
  have h := (tendsto_log_secondMoment_gaussianMomentThresholdTest a).div_const (a^2)
  have hh := (show Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds).max h
  have hgoal : Tendsto (fun L : ℝ => max 0
      ((Real.log (∫ z, gaussianMomentThresholdTest a L z ^ 2 ∂gaussianReal 0 1)/L^2)/a^2))
      atTop (𝓝 (1/(2*a^2))) := by
    rw [max_eq_right (by positivity : (0:ℝ) ≤ (1/2)/a^2)] at hh
    simpa only [div_div] using hh
  apply hgoal.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [log_max_one (integral_sq_gaussianMomentThresholdTest_pos a L),
    integral_gaussianMomentThresholdTest, one_div, Real.log_inv, Real.log_exp]
  have he : -(-a*L)=a*L := by ring
  rw [he, ← max_div_div_right (sq_nonneg (a*L)), zero_div]
  congr 1
  field_simp

/-- Exact existence statement at the critical growth threshold. The tests are freely constructed,
not asserted to be entropy defects. Every expectation below uses the displayed actual Gaussian. -/
theorem exists_gaussian_moment_threshold {A : ℝ} (hA : 0 < A) :
    let a := Real.sqrt (2*A)
    ∃ V : ℝ → ℝ → ℝ,
      (∀ L, ContDiff ℝ ∞ (V L) ∧ (∀ z, 0 ≤ V L z) ∧
        (∃ C : ℝ, ∀ z, |V L z| ≤ C)) ∧
      (∀ L, Integrable (V L) (gaussianReal 0 1) ∧
        Integrable (V L) (gaussianReal a 1) ∧
        Integrable (fun z => V L z ^ 2) (gaussianReal 0 1)) ∧
      (∀ L, 0 < ∫ z, V L z ∂gaussianReal 0 1) ∧
      Tendsto (fun L => ∫ z, V L z ∂gaussianReal 0 1) atTop (𝓝 0) ∧
      Tendsto (fun L => Real.log (max 1 (∫ z, V L z ^ 2 ∂gaussianReal 0 1)) /
        (Real.log (1/(∫ z, V L z ∂gaussianReal 0 1)))^2) atTop (𝓝 (1/(4*A))) ∧
      Tendsto (fun L => ∫ z, V L z ∂gaussianReal a 1) atTop (𝓝 (Real.exp (-A))) := by
  dsimp only
  let a := Real.sqrt (2*A)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a^2=2*A := Real.sq_sqrt (by positivity)
  refine ⟨gaussianMomentThresholdTest a, ?_, ?_, ?_,
    tendsto_integral_gaussianMomentThresholdTest ha, ?_, ?_⟩
  · intro L
    exact ⟨contDiff_gaussianMomentThresholdTest a L,
      fun z => (gaussianMomentThresholdTest_pos a L z).le,
      gaussianMomentThresholdTest_bounded a L⟩
  · intro L
    exact ⟨integrable_gaussianMomentThresholdTest a L 0,
      integrable_gaussianMomentThresholdTest a L a,
      integrable_sq_gaussianMomentThresholdTest a L 0⟩
  · intro L
    rw [integral_gaussianMomentThresholdTest]
    exact Real.exp_pos _
  · convert tendsto_gaussianMomentThreshold_ratio ha using 1
    rw [ha2]
    congr 2
    ring
  · convert tendsto_integral_gaussianMomentThresholdTest_shift a using 1
    rw [ha2]
    congr 2
    ring

end ProbabilityTheory
