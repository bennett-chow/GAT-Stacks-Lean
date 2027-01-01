/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.Poincare
import RicciFlow.Probability.Gaussian.ProfileComparison
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # A centered primitive for the actual variance-two Gaussian

The common complex-linear test operator is defined on arbitrary continuous,
compactly supported data. Its L1 and L2 endpoint estimates retain an independently
specified complex mean. These test-space endpoints do not assert an interpolation
extension or a rearrangement theorem for a manifold measure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ContDiff

namespace RicciFlow.Analysis.Gaussian

/-- The Lebesgue primitive, centered by its actual variance-two Gaussian mean. -/
def gaussianCenteredPrimitive (v : ℝ → ℂ) (x : ℝ) : ℂ :=
  (∫ y in 0..x, v y) - ∫ z, (∫ y in 0..z, v y) ∂gaussianReal 0 2

private theorem primitive_hasDerivAt {v : ℝ → ℂ} (hv : Continuous v) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in 0..z, v y) (v x) x :=
  intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
    hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt

/-- The operator has exactly the prescribed derivative. Compact support is not
needed for this local fundamental theorem of calculus statement. -/
theorem hasDerivAt_gaussianCenteredPrimitive {v : ℝ → ℂ} (hv : Continuous v) (x : ℝ) :
    HasDerivAt (gaussianCenteredPrimitive v) (v x) x :=
  (primitive_hasDerivAt hv x).sub_const _

private theorem primitive_norm_bound {v : ℝ → ℂ} (hv : Continuous v)
    (hs : HasCompactSupport v) (x : ℝ) :
    ‖∫ y in 0..x, v y‖ ≤ ∫ y, ‖v y‖ := by
  have hi : Integrable v := hv.integrable_of_hasCompactSupport hs
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_le_integral hi.norm (Eventually.of_forall fun y => norm_nonneg (v y)))

private theorem integrable_primitive {v : ℝ → ℂ} (hv : Continuous v)
    (hs : HasCompactSupport v) :
    Integrable (fun x => ∫ y in 0..x, v y) (gaussianReal 0 2) := by
  have hc : Continuous (fun x => ∫ y in 0..x, v y) :=
    continuous_iff_continuousAt.mpr fun x => (primitive_hasDerivAt hv x).continuousAt
  exact (integrable_const (∫ y, ‖v y‖)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (primitive_norm_bound hv hs))

private theorem centered_data {v : ℝ → ℂ} (hv : Continuous v)
    (hs : HasCompactSupport v) :
    Continuous (gaussianCenteredPrimitive v) ∧
      Integrable (gaussianCenteredPrimitive v) (gaussianReal 0 2) ∧
      ∃ B : ℝ, ∀ x, ‖gaussianCenteredPrimitive v x‖ ≤ B := by
  refine ⟨continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_gaussianCenteredPrimitive hv x).continuousAt,
    (integrable_primitive hv hs).sub (integrable_const _), ?_⟩
  refine ⟨(∫ y, ‖v y‖) + ‖∫ z, (∫ y in 0..z, v y) ∂gaussianReal 0 2‖, ?_⟩
  intro x
  exact (norm_sub_le _ _).trans (add_le_add (primitive_norm_bound hv hs x) le_rfl)

/-- The centered primitive has actual Gaussian mean zero, with its integrability
and global boundedness supplied by compact support of the input. -/
theorem gaussianCenteredPrimitive_integrable_mean_zero {v : ℝ → ℂ}
    (hv : Continuous v) (hs : HasCompactSupport v) :
    Integrable (gaussianCenteredPrimitive v) (gaussianReal 0 2) ∧
      (∫ x, gaussianCenteredPrimitive v x ∂gaussianReal 0 2) = 0 ∧
      ∃ B : ℝ, ∀ x, ‖gaussianCenteredPrimitive v x‖ ≤ B := by
  refine ⟨(centered_data hv hs).2.1, ?_, (centered_data hv hs).2.2⟩
  simp only [gaussianCenteredPrimitive]
  rw [integral_sub (integrable_primitive hv hs) (integrable_const _)]
  simp

/-- Additivity holds on the common test space, without a gradient-subspace
restriction. -/
theorem gaussianCenteredPrimitive_add {v w : ℝ → ℂ}
    (hv : Continuous v) (hs : HasCompactSupport v)
    (hw : Continuous w) (ht : HasCompactSupport w) (x : ℝ) :
    gaussianCenteredPrimitive (v + w) x =
      gaussianCenteredPrimitive v x + gaussianCenteredPrimitive w x := by
  have he (z : ℝ) : (∫ y in 0..z, (v + w) y) =
      (∫ y in 0..z, v y) + ∫ y in 0..z, w y :=
    intervalIntegral.integral_add (hv.intervalIntegrable _ _) (hw.intervalIntegrable _ _)
  simp only [gaussianCenteredPrimitive, he,
    integral_add (integrable_primitive hv hs) (integrable_primitive hw ht)]
  abel

/-- Scalar multiplication is genuinely complex-linear. -/
theorem gaussianCenteredPrimitive_smul (c : ℂ) (v : ℝ → ℂ) (x : ℝ) :
    gaussianCenteredPrimitive (c • v) x = c • gaussianCenteredPrimitive v x := by
  simp only [gaussianCenteredPrimitive, Pi.smul_apply, intervalIntegral.integral_smul,
    integral_smul, smul_sub]

private def primitiveKernel (x y : ℝ) : ℝ :=
  (if y < x then 1 else 0) - (1 - cdf (gaussianReal 0 2) y)

private theorem primitiveKernel_measurable :
    Measurable (fun p : ℝ × ℝ => primitiveKernel p.1 p.2) := by
  exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    measurable_const measurable_const).sub
      (measurable_const.sub ((continuous_cdf_gaussianReal 0 (by norm_num)).measurable.comp
        measurable_snd))

private theorem primitiveKernel_abs_le_one (x y : ℝ) : |primitiveKernel x y| ≤ 1 := by
  have h0 := cdf_nonneg (gaussianReal 0 2) y
  have h1 := cdf_le_one (gaussianReal 0 2) y
  dsimp only [primitiveKernel]
  split_ifs <;> exact abs_le.mpr (by constructor <;> linarith)

private theorem integral_step (y : ℝ) :
    (∫ x, (if y < x then (1 : ℝ) else 0) ∂gaussianReal 0 2) =
      1 - cdf (gaussianReal 0 2) y := by
  have he : (fun x => if y < x then (1 : ℝ) else 0) =
      (Ioi y).indicator (fun _ => (1 : ℝ)) := by
    funext x
    simp only [indicator, mem_Ioi]
  rw [he, integral_indicator_const _ measurableSet_Ioi]
  simp only [smul_eq_mul, mul_one]
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]

private theorem integrable_kernel {v : ℝ → ℂ} (hv : Continuous v)
    (hs : HasCompactSupport v) :
    Integrable (fun p : ℝ × ℝ => primitiveKernel p.1 p.2 • v p.2)
      ((gaussianReal 0 2).prod volume) := by
  have hi : Integrable v := hv.integrable_of_hasCompactSupport hs
  apply (hi.norm.comp_snd (gaussianReal 0 2)).mono'
    (primitiveKernel_measurable.smul (hv.measurable.comp measurable_snd)).aestronglyMeasurable
  exact Eventually.of_forall fun p => by
    change ‖primitiveKernel p.1 p.2 • v p.2‖ ≤ ‖v p.2‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (primitiveKernel_abs_le_one _ _)

private theorem integral_prefix (v : ℝ → ℂ) (x : ℝ) :
    (∫ y, (if y < x then (1 : ℝ) else 0) • v y) = ∫ y in Iio x, v y := by
  have he : (fun y => (if y < x then (1 : ℝ) else 0) • v y) =
      (Iio x).indicator v := by
    funext y
    by_cases h : y < x <;> simp [h, indicator]
  rw [he, integral_indicator measurableSet_Iio]

/-- An actual Lebesgue integral kernel formula. The strict indicator differs
from the closed indicator only at one Lebesgue-null point. -/
theorem gaussianCenteredPrimitive_eq_integral_kernel {v : ℝ → ℂ}
    (hv : Continuous v) (hs : HasCompactSupport v) (x : ℝ) :
    gaussianCenteredPrimitive v x =
      ∫ y, ((if y < x then (1 : ℝ) else 0) -
        (1 - cdf (gaussianReal 0 2) y)) • v y := by
  let Q (z : ℝ) := ∫ y in Iio z, v y
  let P (z : ℝ) := ∫ y in 0..z, v y
  have hi : Integrable v := hv.integrable_of_hasCompactSupport hs
  have hp (z : ℝ) : P z = Q z - Q 0 := by
    simpa only [P, Q, integral_Iic_eq_integral_Iio] using
      (intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := z)
        hi.integrableOn hi.integrableOn).symm
  have hq : Integrable Q (gaussianReal 0 2) := by
    have he : Q = fun z => P z + Q 0 := funext fun z => (eq_sub_iff_add_eq.mp (hp z)).symm
    rw [he]
    exact (integrable_primitive hv hs).add (integrable_const _)
  have hstep : Integrable (fun p : ℝ × ℝ =>
      (if p.2 < p.1 then (1 : ℝ) else 0) • v p.2)
        ((gaussianReal 0 2).prod volume) := by
    have hm : Measurable (fun p : ℝ × ℝ =>
        (if p.2 < p.1 then (1 : ℝ) else 0) • v p.2) :=
      have hite : Measurable (fun p : ℝ × ℝ =>
          if p.2 < p.1 then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
          measurable_const measurable_const
      hite.smul (hv.measurable.comp measurable_snd)
    apply (hi.norm.comp_snd (gaussianReal 0 2)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      change ‖(if p.2 < p.1 then (1 : ℝ) else 0) • v p.2‖ ≤ ‖v p.2‖
      split_ifs <;> simp
  have hmean : (∫ z, Q z ∂gaussianReal 0 2) =
      ∫ y, (1 - cdf (gaussianReal 0 2) y) • v y := by
    simp only [Q, ← integral_prefix v]
    rw [integral_integral_swap hstep]
    congr 1
    funext y
    rw [integral_smul_const, integral_step]
  have htail : Integrable (fun y => (1 - cdf (gaussianReal 0 2) y) • v y) := by
    change Integrable ((fun y : ℝ => 1 - cdf (gaussianReal 0 2) y) • v)
    apply hi.bdd_smul 1
      (continuous_const.sub (continuous_cdf_gaussianReal 0 (by norm_num))).aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      change ‖(1 - cdf (gaussianReal 0 2) y : ℝ)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _))]
      linarith [cdf_nonneg (gaussianReal 0 2) y]
  have hfirst : Integrable (fun y => (if y < x then (1 : ℝ) else 0) • v y) := by
    change Integrable ((fun y : ℝ => if y < x then (1 : ℝ) else 0) • v)
    apply hi.bdd_smul 1
      ((Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const).aestronglyMeasurable)
    exact Eventually.of_forall fun y => by split_ifs <;> simp
  calc
    gaussianCenteredPrimitive v x = Q x - ∫ z, Q z ∂gaussianReal 0 2 := by
      change P x - ∫ z, P z ∂gaussianReal 0 2 = _
      simp_rw [hp]
      rw [integral_sub hq (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      abel
    _ = (∫ y, (if y < x then (1 : ℝ) else 0) • v y) -
        ∫ y, (1 - cdf (gaussianReal 0 2) y) • v y := by rw [integral_prefix, hmean]
    _ = _ := by rw [← integral_sub hfirst htail]; simp only [sub_smul]

private theorem integral_abs_primitiveKernel (y : ℝ) :
    (∫ x, |primitiveKernel x y| ∂gaussianReal 0 2) =
      2 * cdf (gaussianReal 0 2) y * (1 - cdf (gaussianReal 0 2) y) := by
  let F := cdf (gaussianReal 0 2) y
  let e (x : ℝ) := if y < x then (1 : ℝ) else 0
  have he : Integrable e (gaussianReal 0 2) :=
    (integrable_const (1 : ℝ)).mono'
      ((Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun x => by dsimp [e]; split_ifs <;> simp)
  have hp (x : ℝ) : |primitiveKernel x y| = F * e x + (1 - F) * (1 - e x) := by
    have h0 := cdf_nonneg (gaussianReal 0 2) y
    have h1 := cdf_le_one (gaussianReal 0 2) y
    dsimp only [primitiveKernel, e, F]
    split_ifs <;> simp only [mul_one, mul_zero, sub_zero, sub_self, add_zero, zero_add]
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith)]
      ring
  have hsub : Integrable (fun x => 1 - e x) (gaussianReal 0 2) :=
    (integrable_const (1 : ℝ)).sub he
  simp_rw [hp]
  rw [integral_add (he.const_mul F) (hsub.const_mul (1 - F)),
    integral_const_mul, integral_const_mul]
  change F * (∫ x, e x ∂gaussianReal 0 2) + (1 - F) *
    (∫ x, ((fun _ : ℝ => (1 : ℝ)) - e) x ∂gaussianReal 0 2) = _
  rw [integral_sub' (integrable_const 1) he]
  simp only [e, integral_step, integral_const, probReal_univ, smul_eq_mul, one_mul, F]
  ring

private theorem kernel_column_le_density (y : ℝ) :
    2 * cdf (gaussianReal 0 2) y * (1 - cdf (gaussianReal 0 2) y) ≤
      Real.sqrt Real.pi * gaussianPDFReal 0 2 y := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcdf := cdf_gaussianReal_two_sqrt_two (y / Real.sqrt 2)
  have hpdf := gaussianPDFReal_two_sqrt_two (y / Real.sqrt 2)
  have hy : Real.sqrt 2 * (y / Real.sqrt 2) = y := by field_simp
  rw [hy] at hcdf hpdf
  have h := gaussian_cdf_product_le_density (y / Real.sqrt 2)
  rw [← hcdf, ← hpdf] at h
  have h0 : gaussianPDFReal 0 1 0 = (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ := by
    simp [gaussianPDFReal_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * cdf (gaussianReal 0 2) y * (1 - cdf (gaussianReal 0 2) y) =
        (Real.sqrt 2 * Real.sqrt Real.pi / 2) *
          (4 * gaussianPDFReal 0 1 0 * cdf (gaussianReal 0 2) y *
            (1 - cdf (gaussianReal 0 2) y)) := by
      rw [h0]
      field_simp
      ring
    _ ≤ (Real.sqrt 2 * Real.sqrt Real.pi / 2) *
        (Real.sqrt 2 * gaussianPDFReal 0 2 y) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (Real.sqrt 2 ^ 2 / 2) * (Real.sqrt Real.pi * gaussianPDFReal 0 2 y) := by ring
    _ = Real.sqrt Real.pi * gaussianPDFReal 0 2 y := by rw [hs2]; ring

/-- The sharp L1 endpoint for the same complex test operator. The added mean is
kept with coefficient one, so it is also bounded by the common coefficient sqrt pi. -/
theorem gaussianCenteredPrimitive_integral_norm_add_le {v : ℝ → ℂ}
    (hv : Continuous v) (hs : HasCompactSupport v) (m : ℂ) :
    Integrable (fun x => gaussianCenteredPrimitive v x + m) (gaussianReal 0 2) ∧
      Integrable (fun x => ‖v x‖) (gaussianReal 0 2) ∧
      (∫ x, ‖gaussianCenteredPrimitive v x + m‖ ∂gaussianReal 0 2) ≤
        Real.sqrt Real.pi * (∫ x, ‖v x‖ ∂gaussianReal 0 2) + ‖m‖ := by
  have hc := centered_data hv hs
  have hi : Integrable v := hv.integrable_of_hasCompactSupport hs
  have hiv : Integrable v (gaussianReal 0 2) := hv.integrable_of_hasCompactSupport hs
  have hk := integrable_kernel hv hs
  have hkreal : Integrable (fun p : ℝ × ℝ => |primitiveKernel p.1 p.2| * ‖v p.2‖)
      ((gaussianReal 0 2).prod volume) := by
    simpa only [norm_smul, Real.norm_eq_abs] using hk.norm
  have hl : (∫ x, ‖gaussianCenteredPrimitive v x‖ ∂gaussianReal 0 2) ≤
      Real.sqrt Real.pi * ∫ x, ‖v x‖ ∂gaussianReal 0 2 := by
    calc
      (∫ x, ‖gaussianCenteredPrimitive v x‖ ∂gaussianReal 0 2) ≤
          ∫ x, ∫ y, |primitiveKernel x y| * ‖v y‖ ∂volume ∂gaussianReal 0 2 := by
        apply integral_mono hc.2.1.norm hkreal.integral_prod_left
        intro x
        change ‖gaussianCenteredPrimitive v x‖ ≤ ∫ y, |primitiveKernel x y| * ‖v y‖
        rw [gaussianCenteredPrimitive_eq_integral_kernel hv hs]
        simpa only [primitiveKernel, norm_smul, Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y => primitiveKernel x y • v y)
      _ = ∫ y, (2 * cdf (gaussianReal 0 2) y * (1 - cdf (gaussianReal 0 2) y)) *
          ‖v y‖ := by
        rw [integral_integral_swap hkreal]
        simp_rw [integral_mul_const, integral_abs_primitiveKernel]
      _ ≤ ∫ y, (Real.sqrt Real.pi * gaussianPDFReal 0 2 y) * ‖v y‖ := by
        apply integral_mono
        · simpa only [integral_mul_const, integral_abs_primitiveKernel] using
            hkreal.integral_prod_right
        · apply Continuous.integrable_of_hasCompactSupport
            (((continuous_gaussianPDFReal 0 2).const_mul _).mul hv.norm)
          exact hs.norm.mul_left
        · intro y
          exact mul_le_mul_of_nonneg_right (kernel_column_le_density y) (norm_nonneg _)
      _ = Real.sqrt Real.pi * ∫ y, ‖v y‖ ∂gaussianReal 0 2 := by
        rw [integral_gaussianReal_eq_integral_smul (by norm_num : (2 : ℝ≥0) ≠ 0)]
        simp only [smul_eq_mul, mul_assoc, integral_const_mul]
  have him := hc.2.1.add (integrable_const m)
  refine ⟨him, hiv.norm, ?_⟩
  calc
    (∫ x, ‖gaussianCenteredPrimitive v x + m‖ ∂gaussianReal 0 2) ≤
        ∫ x, ‖gaussianCenteredPrimitive v x‖ + ‖m‖ ∂gaussianReal 0 2 :=
      integral_mono him.norm (hc.2.1.norm.add (integrable_const _)) fun x => norm_add_le _ _
    _ = (∫ x, ‖gaussianCenteredPrimitive v x‖ ∂gaussianReal 0 2) + ‖m‖ := by
      rw [integral_add hc.2.1.norm (integrable_const _)]
      simp
    _ ≤ _ := add_le_add hl le_rfl

private theorem centered_c2_bounds {v : ℝ → ℂ} (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport v) (m : ℂ) :
    let h := fun x => gaussianCenteredPrimitive v x + m
    ContDiff ℝ 2 h ∧ ∃ B D H : ℝ, (∀ x, ‖h x‖ ≤ B) ∧
      (∀ x, ‖fderiv ℝ h x‖ ≤ D) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) := by
  dsimp only
  let h (x : ℝ) := gaussianCenteredPrimitive v x + m
  have hd (x : ℝ) : HasDerivAt h (v x) x :=
    (hasDerivAt_gaussianCenteredPrimitive hv.continuous x).add_const m
  have hder : deriv h = v := funext fun x => (hd x).deriv
  have hc : ContDiff ℝ 2 h := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [hder]
    exact hv
  obtain ⟨B, hB⟩ := (centered_data hv.continuous hs).2.2
  obtain ⟨D, hD⟩ := hv.continuous.bounded_above_of_compact_support hs
  obtain ⟨H, hH⟩ := (hv.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hs.fderiv ℝ)
  let J : ℂ →L[ℝ] (ℝ →L[ℝ] ℂ) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have hj : fderiv ℝ h = fun x => J (v x) := funext fun x => (hd x).hasFDerivAt.fderiv
  refine ⟨hc, B + ‖m‖, D, ‖J‖ * H, ?_, ?_, ?_⟩
  · intro x
    exact (norm_add_le _ _).trans (add_le_add (hB x) le_rfl)
  · intro x
    rw [← norm_deriv_eq_norm_fderiv, hder]
    exact hD x
  · intro x
    rw [hj]
    change ‖fderiv ℝ (J ∘ v) x‖ ≤ _
    rw [(J.hasFDerivAt.comp x (hv.differentiable (by norm_num) x).hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hH x) (norm_nonneg _))

/-- The L2 endpoint retains exactly the squared norm of the freely specified
complex mean. The derivative energy is that of the arbitrary input v. -/
theorem gaussianCenteredPrimitive_integral_norm_sq_add_le {v : ℝ → ℂ}
    (hv : ContDiff ℝ 1 v) (hs : HasCompactSupport v) (m : ℂ) :
    Integrable (fun x => ‖gaussianCenteredPrimitive v x + m‖ ^ 2) (gaussianReal 0 2) ∧
      Integrable (fun x => ‖v x‖ ^ 2) (gaussianReal 0 2) ∧
      (∫ x, ‖gaussianCenteredPrimitive v x + m‖ ^ 2 ∂gaussianReal 0 2) ≤
        2 * (∫ x, ‖v x‖ ^ 2 ∂gaussianReal 0 2) + ‖m‖ ^ 2 := by
  obtain ⟨hc, B, D, H, hB, hD, hH⟩ := centered_c2_bounds hv hs m
  have he := gaussianReal_two_integral_norm_sq_le_mean_sq_add_energy hc hB hD hH
  have hd : deriv (fun x => gaussianCenteredPrimitive v x + m) = v :=
    funext fun x => ((hasDerivAt_gaussianCenteredPrimitive hv.continuous x).add_const m).deriv
  have hm : (∫ x, gaussianCenteredPrimitive v x + m ∂gaussianReal 0 2) = m := by
    rw [integral_add (centered_data hv.continuous hs).2.1 (integrable_const _),
      (gaussianCenteredPrimitive_integrable_mean_zero hv.continuous hs).2.1]
    simp
  rw [hd, hm] at he
  exact ⟨he.2.1, he.2.2.1, he.2.2.2⟩

/-- Recovery of a signed or complex function with compactly supported derivative.
The actual mean exists because the function is bounded, including both tails. -/
theorem gaussianCenteredPrimitive_deriv_add_mean {h : ℝ → ℂ}
    (hh : ContDiff ℝ 2 h) (hs : HasCompactSupport (deriv h)) :
    Integrable h (gaussianReal 0 2) ∧
      ∀ x, gaussianCenteredPrimitive (deriv h) x +
        (∫ y, h y ∂gaussianReal 0 2) = h x := by
  have hd := hh.continuous_deriv (by norm_num)
  have hp (x : ℝ) : (∫ y in 0..x, deriv h y) = h x - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => (hh.differentiable (by norm_num) y).hasDerivAt)
      (hd.intervalIntegrable _ _)
  have he : h = fun x => (∫ y in 0..x, deriv h y) + h 0 :=
    funext fun x => (eq_sub_iff_add_eq.mp (hp x)).symm
  have hi : Integrable h (gaussianReal 0 2) := by
    rw [he]
    exact (integrable_primitive hd hs).add (integrable_const _)
  refine ⟨hi, ?_⟩
  intro x
  simp only [gaussianCenteredPrimitive, hp,
    integral_sub hi (integrable_const (h 0)), integral_const, probReal_univ, one_smul]
  abel

end RicciFlow.Analysis.Gaussian
