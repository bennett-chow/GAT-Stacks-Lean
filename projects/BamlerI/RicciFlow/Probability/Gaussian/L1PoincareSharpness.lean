/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.IntervalMass
import RicciFlow.Probability.CenteredFirstMoment
import RicciFlow.Analysis.Calculus.SmoothTransitionIntegral

/-! # Optimal Gaussian first-moment Poincare coefficient

Smooth approximations of a half-line indicator have centered first moment
approaching one half and gradient integral at most the Gaussian density at zero.
Quantitative bounds prove optimality without a limiting-integral assumption.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace ProbabilityTheory

private theorem transition_deriv_zero {ε : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx : x ∉ Icc (0 : ℝ) ε) :
    deriv (fun y : ℝ => Real.smoothTransition (y/ε)) x = 0 := by
  have hx' : x < 0 ∨ ε < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
  rcases hx' with hx | hx
  · have he : (fun y : ℝ => Real.smoothTransition (y/ε)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy.le hε.le)
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he).deriv
  · have he : (fun y : ℝ => Real.smoothTransition (y/ε)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr hy.le)
    exact ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq he).deriv

private theorem transition_deriv_eq {ε : ℝ} (x : ℝ) :
    deriv (fun y : ℝ => Real.smoothTransition (y/ε)) x = deriv Real.smoothTransition (x/ε)/ε := by
  have hθ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  have hd := (hθ.differentiable (by simp) (x/ε)).hasDerivAt.comp x
    ((hasDerivAt_id x).div_const ε)
  simpa only [Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using hd.deriv

private theorem gaussian_transition_error_le {v : ℝ≥0} (hv : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, |(Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x - Real.smoothTransition (x/ε)|
      ∂gaussianReal 0 v) ≤ ε*gaussianPDFReal 0 v 0 := by
  let F := fun x : ℝ => |(Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x - Real.smoothTransition (x/ε)|
  have hF : Measurable F := by
    have hm : Measurable (fun x : ℝ =>
        (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x-Real.smoothTransition (x/ε)) :=
      (measurable_const.indicator measurableSet_Ioi).sub
        (Real.smoothTransition.continuous.comp (continuous_id.div_const ε)).measurable
    exact continuous_abs.measurable.comp hm
  have hsup (x : ℝ) (hx : x ∉ Icc (0 : ℝ) ε) : F x = 0 := by
    have hx' : x < 0 ∨ ε < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
    rcases hx' with hx | hx
    · simp only [F, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) by simpa using hx.le),
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx.le hε.le),
        sub_self, abs_zero]
    · simp only [F, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hε.trans hx),
        Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr hx.le), sub_self, abs_zero]
  have hFB (x : ℝ) : F x ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg (x/ε)
    have h1 := Real.smoothTransition.le_one (x/ε)
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [F, indicator_of_mem hx]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp only [F, indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg h0]
      exact h1
  have hpdf (x : ℝ) : gaussianPDFReal 0 v x ≤ gaussianPDFReal 0 v 0 :=
    gaussianPDFReal_zero_le_of_sq_le v (by nlinarith [sq_nonneg x])
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  change (∫ x, gaussianPDFReal 0 v x*F x) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc (0 : ℝ) ε) (fun x hx => by rw [hsup x hx, mul_zero])]
  have hiF : IntegrableOn (fun x => gaussianPDFReal 0 v x*F x) (Icc (0 : ℝ) ε) := by
    apply Integrable.of_bound
      (((continuous_gaussianPDFReal 0 v).measurable.mul hF).aestronglyMeasurable)
      (gaussianPDFReal 0 v 0)
    filter_upwards with x
    change |gaussianPDFReal 0 v x*F x| ≤ _
    have hn : 0 ≤ gaussianPDFReal 0 v x*F x :=
      mul_nonneg (gaussianPDFReal_nonneg 0 v x) (abs_nonneg _)
    rw [abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (hFB x) (gaussianPDFReal_nonneg 0 v x)).trans
      (by simpa using hpdf x)
  have hm := integral_mono hiF (integrable_const (gaussianPDFReal 0 v 0)) (fun x => by
    exact (mul_le_mul_of_nonneg_left (hFB x) (gaussianPDFReal_nonneg 0 v x)).trans
      (by simpa using hpdf x))
  simpa only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc,
    sub_zero, max_eq_left hε.le, smul_eq_mul] using hm

end ProbabilityTheory
namespace ProbabilityTheory

private theorem transition_deriv_integral_le {v : ℝ≥0} (hv : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, |deriv (fun y : ℝ => Real.smoothTransition (y/ε)) x| ∂gaussianReal 0 v) ≤
      gaussianPDFReal 0 v 0 := by
  let f := fun y : ℝ => Real.smoothTransition (y/ε)
  have hf : ContDiff ℝ ∞ f :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.div_const ε)
  have hD : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hDc : HasCompactSupport (deriv f) :=
    HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (0 : ℝ) ε))
      (fun _ hx => transition_deriv_zero hε hx)
  have hDi : Integrable (deriv f) := hD.integrable_of_hasCompactSupport hDc
  have hDn (x : ℝ) : 0 ≤ deriv f x := by
    rw [transition_deriv_eq]
    exact div_nonneg Real.smoothTransition.monotone.deriv_nonneg hε.le
  have hsup (x : ℝ) (hx : x ∉ Icc (0 : ℝ) ε) : deriv f x = 0 :=
    transition_deriv_zero hε hx
  have hmass : (∫ x, deriv f x) = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsup,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε.le,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable (by simp) x)
        (hD.intervalIntegrable _ _)]
    simp [f,hε.ne']
  have hpdf (x : ℝ) : gaussianPDFReal 0 v x ≤ gaussianPDFReal 0 v 0 :=
    gaussianPDFReal_zero_le_of_sq_le v (by nlinarith [sq_nonneg x])
  have hprod : Integrable (fun x => gaussianPDFReal 0 v x*deriv f x) :=
    ((continuous_gaussianPDFReal 0 v).mul hD).integrable_of_hasCompactSupport
      hDc.mul_left
  rw [integral_gaussianReal_eq_integral_smul hv]
  change (∫ x, gaussianPDFReal 0 v x*|deriv f x|) ≤ _
  simp_rw [abs_of_nonneg (hDn _)]
  have hm := integral_mono hprod (hDi.const_mul (gaussianPDFReal 0 v 0))
    (fun x => mul_le_mul_of_nonneg_right (hpdf x) (hDn x))
  rw [integral_const_mul, hmass, mul_one] at hm
  exact hm

private theorem gaussian_centered_halfline_indicator {v : ℝ≥0} (hv : v ≠ 0) :
    let J := (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ))
    (∫ x, |J x-∫ y, J y ∂gaussianReal 0 v| ∂gaussianReal 0 v) = 1/2 := by
  dsimp only
  have hm : (gaussianReal 0 v).real (Ioi 0) = 1/2 := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      cdf_gaussianReal_zero_zero hv]
    norm_num
  rw [integral_indicator measurableSet_Ioi]
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one, hm]
  have he (x : ℝ) : |(Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x-1/2| = 1/2 := by
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> norm_num [hx]
  simp_rw [he]
  simp

/-- Any Gaussian C1 Poincare coefficient must have the sharp size, even when
only smooth functions in [0,1] with integrable derivatives are used as tests. -/
theorem gaussian_l1_poincare_constant_lower_bound {v : ℝ≥0} (hv : v ≠ 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      Integrable (deriv f) (gaussianReal 0 v) →
      (∫ x, |f x-∫ y, f y ∂gaussianReal 0 v| ∂gaussianReal 0 v) ≤
        C*(∫ x, |deriv f x| ∂gaussianReal 0 v)) :
    Real.sqrt (2*Real.pi*(v : ℝ))/2 ≤ C := by
  let D := gaussianPDFReal 0 v 0
  have hD : 0 < D := gaussianPDFReal_pos 0 v 0 hv
  have hhalf : (1 : ℝ)/2 ≤ C*D := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let ε := δ/(2*D)
    have hε : 0 < ε := div_pos hδ (by positivity)
    let f := fun x : ℝ => Real.smoothTransition (x/ε)
    let J := (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ))
    have hf : ContDiff ℝ ∞ f :=
      (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.div_const ε)
    have hfb (x : ℝ) : f x ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hfi : Integrable f (gaussianReal 0 v) :=
      Integrable.of_bound hf.continuous.aestronglyMeasurable 1
        (Eventually.of_forall (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hfb x).1]
          exact (hfb x).2))
    have hji : Integrable J (gaussianReal 0 v) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    have hs := integral_abs_sub_integral_le_add_two_mul_integral_abs_sub hji hfi
    have hm := gaussian_centered_halfline_indicator hv
    change (∫ x, |J x-∫ y, J y ∂gaussianReal 0 v| ∂gaussianReal 0 v) = 1/2 at hm
    rw [hm] at hs
    have he := gaussian_transition_error_le hv hε
    have hg := transition_deriv_integral_le hv hε
    have hdi : Integrable (deriv f) (gaussianReal 0 v) :=
      (hf.continuous_deriv (by simp)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (0 : ℝ) ε))
          (fun _ hx => transition_deriv_zero hε hx))
    have hb := hbound f hf hfb hdi
    change (∫ x, |J x-f x| ∂gaussianReal 0 v) ≤ ε*D at he
    change (∫ x, |deriv f x| ∂gaussianReal 0 v) ≤ D at hg
    have herr : 2*ε*D = δ := by dsimp [ε]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hg hC]
  have hden : 0 < Real.sqrt (2*Real.pi*(v : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)))
  have hform : D = (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹ := by
    simp [D, gaussianPDFReal]
  rw [hform] at hhalf
  have hm := mul_le_mul_of_nonneg_right hhalf hden.le
  field_simp at hm
  nlinarith

end ProbabilityTheory
