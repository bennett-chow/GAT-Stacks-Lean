/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.Moments
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Group.Integral

/-!
# Real-power Gaussian tail moments

Exact excess-moment identities, Gaussian tail shifts, and explicit uniform
mass-logarithm bounds. Positive mass is required wherever a quantile is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- Positive Gaussian tail moments are integrable for every real exponent above minus one. -/
theorem integrableOn_rpow_mul_gaussianPDF_standard {p b : ℝ}
    (hp : -1 < p) (hb : 0 ≤ b) :
    IntegrableOn (fun r : ℝ => r ^ p * gaussianPDFReal 0 1 r) (Ioi b) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_rpow hp
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1/2)).const_mul
      (Real.sqrt (2*Real.pi))⁻¹
  have he : (fun r : ℝ => r ^ p * gaussianPDFReal 0 1 r) =
      (fun r => (Real.sqrt (2*Real.pi))⁻¹ * (r ^ p * Real.exp (-(1/2 : ℝ)*r^(2 : ℝ)))) := by
    funext r
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Real.rpow_two]
    rw [show -r^2/2 = -(1/2 : ℝ)*r^2 by ring]
    ring
  rw [he]
  exact IntegrableOn.mono_set hi (Ioi_subset_Ioi hb)

/-- The exact excess absolute moment of a standard Gaussian above a nonnegative threshold. -/
theorem integral_abs_rpow_hinge_standardGaussian {p b : ℝ}
    (hp : 0 < p) (hb : 0 ≤ b) :
    (∫ x : ℝ, max (|x| ^ p - b ^ p) 0 ∂gaussianReal 0 1) =
      2 * ((∫ r in Ioi b, r ^ p * gaussianPDFReal 0 1 r) -
        b ^ p * (1 - cdf (gaussianReal 0 1) b)) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  have he : (fun x : ℝ => gaussianPDFReal 0 1 x * max (|x| ^ p - b ^ p) 0) =
      (fun x => gaussianPDFReal 0 1 |x| * max (|x| ^ p - b ^ p) 0) := by
    funext x
    simp only [gaussianPDFReal, sub_zero, sq_abs]
  rw [he, integral_comp_abs (f := fun r => gaussianPDFReal 0 1 r * max (r ^ p - b ^ p) 0)]
  congr 1
  have hs : (∫ r in Ioi (0 : ℝ), gaussianPDFReal 0 1 r * max (r ^ p - b ^ p) 0) =
      ∫ r in Ioi (0 : ℝ), (Ioi b).indicator
        (fun r => r ^ p * gaussianPDFReal 0 1 r - b ^ p * gaussianPDFReal 0 1 r) r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    by_cases hbr : b < r
    · rw [indicator_of_mem (show r ∈ Ioi b from hbr), max_eq_left
        (sub_nonneg.mpr (Real.rpow_le_rpow hb hbr.le hp.le))]
      ring
    · rw [indicator_of_notMem (show r ∉ Ioi b from hbr), max_eq_right
        (sub_nonpos.mpr (Real.rpow_le_rpow (le_of_lt hr) (le_of_not_gt hbr) hp.le))]
      ring
  rw [hs, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi hb),
    integral_sub (integrableOn_rpow_mul_gaussianPDF_standard (by linarith) hb)
      ((integrable_gaussianPDFReal 0 1).const_mul (b^p)).integrableOn,
    integral_const_mul, integral_gaussianPDFReal_standard_Ioi]

/-- The exact excess absolute moment with an arbitrary positive Gaussian scale. -/
theorem integral_abs_rpow_hinge_gaussian_scale {p b σ : ℝ}
    (hp : 0 < p) (hb : 0 ≤ b) (hσ : 0 < σ) :
    (∫ x : ℝ, max (|x| ^ p - (σ*b) ^ p) 0
      ∂gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))) =
      2 * σ ^ p * ((∫ r in Ioi b, r ^ p * gaussianPDFReal 0 1 r) -
        b ^ p * (1 - cdf (gaussianReal 0 1) b)) := by
  have hm : (gaussianReal 0 1).map (fun x : ℝ => σ*x) =
      gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ)) := by
    simpa only [mul_zero, mul_one] using gaussianReal_map_const_mul (μ := 0) (v := 1) σ
  have hc : Continuous (fun x : ℝ => max (|x| ^ p - (σ*b) ^ p) 0) :=
    ((continuous_abs.rpow_const (fun _ => Or.inr hp.le)).sub continuous_const).max continuous_const
  rw [← hm, integral_map (by fun_prop) hc.measurable.aestronglyMeasurable]
  have he : (fun x : ℝ => max (|σ*x| ^ p - (σ*b) ^ p) 0) =
      (fun x => σ ^ p * max (|x| ^ p - b ^ p) 0) := by
    funext x
    rw [abs_mul, abs_of_pos hσ, Real.mul_rpow hσ.le (abs_nonneg x),
      Real.mul_rpow hσ.le hb]
    rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hσ.le _)]
    simp only [mul_sub, mul_zero]
  rw [he, integral_const_mul, integral_abs_rpow_hinge_standardGaussian hp hb]
  ring

/-- A nonnegative shift contracts the Gaussian upper tail by its Gaussian exponential factor. -/
theorem gaussian_tail_add_le {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    1 - cdf (gaussianReal 0 1) (b+u) ≤
      Real.exp (-u^2/2) * (1 - cdf (gaussianReal 0 1) b) := by
  have ht := (measurePreserving_add_right (volume : Measure ℝ) u).setIntegral_preimage_emb
    (Homeomorph.addRight u).measurableEmbedding (gaussianPDFReal 0 1) (Ioi (b+u))
  have hs : (fun x : ℝ => x+u) ⁻¹' Ioi (b+u) = Ioi b := by
    ext x
    simp only [mem_preimage, mem_Ioi, add_lt_add_iff_right]
  rw [hs] at ht
  rw [← integral_gaussianPDFReal_standard_Ioi (b+u), ← ht]
  calc
    _ ≤ ∫ x in Ioi b, Real.exp (-u^2/2) * gaussianPDFReal 0 1 x := by
      apply setIntegral_mono_on
        ((integrable_gaussianPDFReal 0 1).comp_add_right u).integrableOn
        ((integrable_gaussianPDFReal 0 1).const_mul (Real.exp (-u^2/2))).integrableOn
        measurableSet_Ioi
      intro x hx
      have hx0 : 0 ≤ x := hb.trans (le_of_lt hx)
      have he : gaussianPDFReal 0 1 (x+u) =
          gaussianPDFReal 0 1 x * Real.exp (-u*x-u^2/2) := by
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
        rw [show -(x+u)^2/2 = -x^2/2+(-u*x-u^2/2) by ring, Real.exp_add]
        ring
      rw [he, mul_comm (Real.exp (-u^2/2))]
      apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg 0 1 x)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hu hx0]
    _ = _ := by rw [integral_const_mul, integral_gaussianPDFReal_standard_Ioi]

/-- The two-sided mass quantile is nonnegative, including full mass. -/
theorem gaussianQuantile_one_sub_half_nonneg {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    0 ≤ gaussianQuantile 0 1 (1-a/2) := by
  apply (strictMono_cdf_gaussianReal 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).le_iff_le.mp
  rw [cdf_gaussianReal_zero_zero (by norm_num : (1 : ℝ≥0) ≠ 0),
    cdf_gaussianQuantile 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
      (show 1-a/2 ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)]
  linarith

/-- The two-sided mass quantile is bounded by the square root of twice the
logarithmic inverse mass. -/
theorem gaussianQuantile_one_sub_half_le_sqrt_log {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    gaussianQuantile 0 1 (1-a/2) ≤ Real.sqrt (2 * Real.log (2/a)) := by
  let b := gaussianQuantile 0 1 (1-a/2)
  have hb := gaussianQuantile_one_sub_half_nonneg ha ha1
  have ht := gaussian_tail_add_le (b := 0) (u := b) le_rfl hb
  rw [zero_add, cdf_gaussianReal_zero_zero (by norm_num : (1 : ℝ≥0) ≠ 0)] at ht
  dsimp only [b] at ht
  rw [cdf_gaussianQuantile 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
      (show 1-a/2 ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)] at ht
  have he : a ≤ Real.exp (-b^2/2) := by dsimp only [b]; linarith
  have hl := Real.log_le_log ha he
  rw [Real.log_exp] at hl
  apply Real.le_sqrt_of_sq_le
  rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) ha.ne']
  have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  change b ^ 2 ≤ _
  nlinarith

private theorem gaussian_real_Ioi_eq_tail (b : ℝ) :
    (gaussianReal 0 1).real (Ioi b) = 1 - cdf (gaussianReal 0 1) b := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]

/-- The conditional positive-tail excess moment has a uniform Gaussian Gamma bound. -/
theorem integral_centered_tail_rpow_le {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) :
    (∫ x in Ioi b, |x-b| ^ p ∂gaussianReal 0 1) ≤
      (1-cdf (gaussianReal 0 1) b) *
        ((2 : ℝ)^(p/2) * Real.Gamma (1+p/2)) := by
  let ν := (gaussianReal 0 1).restrict (Ioi b)
  have hfi : Integrable (fun x : ℝ => |x-b| ^ p) (gaussianReal 0 1) := by
    simpa only [ENNReal.coe_toReal, NNReal.coe_mk, id_eq, Pi.sub_apply, Real.norm_eq_abs] using
      ((memLp_id_gaussianReal (μ := 0) (v := 1) (NNReal.mk p hp.le)).sub
        (memLp_const b)).integrable_norm_rpow'
  have hlevel (t : ℝ) (ht : 0 < t) :
      ν.real {x : ℝ | t < |x-b| ^ p} =
        1-cdf (gaussianReal 0 1) (b + t^(1/p)) := by
    rw [measureReal_restrict_apply (measurableSet_lt measurable_const (by fun_prop))]
    have he : {x : ℝ | t < |x-b| ^ p} ∩ Ioi b = Ioi (b+t^(1/p)) := by
      ext x
      constructor
      · rintro ⟨hx,hxb⟩
        change t < |x-b| ^ p at hx
        have hab : 0 < x-b := sub_pos.mpr hxb
        rw [abs_of_pos hab] at hx
        have hroot := (Real.rpow_inv_lt_iff_of_pos ht.le hab.le hp).mpr hx
        rw [← one_div] at hroot
        change b+t^(1/p) < x
        linarith
      · intro hx
        change b+t^(1/p) < x at hx
        have ht0 : 0 ≤ t^(1/p) := Real.rpow_nonneg ht.le _
        have hxb : b < x := by exact lt_of_le_of_lt (le_add_of_nonneg_right ht0) hx
        refine ⟨?_,hxb⟩
        change t < |x-b|^p
        rw [abs_of_pos (sub_pos.mpr hxb)]
        apply (Real.rpow_inv_lt_iff_of_pos ht.le (sub_nonneg.mpr hxb.le) hp).mp
        simpa only [one_div] using (show t^(1/p) < x-b by linarith)
    rw [he, gaussian_real_Ioi_eq_tail]
  have hdom : IntegrableOn (fun t : ℝ =>
      (1-cdf (gaussianReal 0 1) b) * Real.exp (-(1/2 : ℝ)*t^(2/p))) (Ioi 0) := by
    have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 0)
      (div_pos (by norm_num : (0 : ℝ) < 2) hp) (by norm_num : (0 : ℝ) < 1/2)
    simp only [Real.rpow_zero, one_mul] at hi
    exact hi.const_mul _
  have hbound (t : ℝ) (ht : 0 < t) :
      ν.real {x : ℝ | t < |x-b|^p} ≤
        (1-cdf (gaussianReal 0 1) b) * Real.exp (-(1/2 : ℝ)*t^(2/p)) := by
    rw [hlevel t ht]
    have hs := gaussian_tail_add_le hb (Real.rpow_nonneg ht.le (1/p))
    have he : -(t^(1/p))^2/2 = -(1/2 : ℝ)*t^(2/p) := by
      rw [← Real.rpow_natCast (t^(1/p)) 2, ← Real.rpow_mul ht.le]
      norm_num only [Nat.cast_ofNat]
      rw [show (1/p)*2 = 2/p by ring]
      ring
    simpa only [he, mul_comm] using hs
  have hm : Measurable (fun t : ℝ => ν.real {x : ℝ | t < |x-b| ^ p}) := by
    apply Measurable.ennreal_toReal
    exact (show Antitone (fun t : ℝ => ν {x : ℝ | t < |x-b|^p}) from
      fun _ _ hst => measure_mono (fun _ hx => lt_of_le_of_lt hst hx)).measurable
  have htail : IntegrableOn (fun t : ℝ => ν.real {x : ℝ | t < |x-b|^p}) (Ioi 0) := by
    apply hdom.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact hbound t ht
  rw [hfi.integrableOn.integral_eq_integral_meas_lt
    (ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg (x-b)) p))]
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ),
        (1-cdf (gaussianReal 0 1) b) * Real.exp (-(1/2 : ℝ)*t^(2/p)) :=
      setIntegral_mono_on htail hdom measurableSet_Ioi hbound
    _ = _ := by
      rw [integral_const_mul, integral_exp_neg_mul_rpow
        (div_pos (by norm_num : (0 : ℝ) < 2) hp) (by norm_num : (0 : ℝ) < 1/2)]
      have he : -1 / (2/p) = -(p/2) := by field_simp
      have he' : 1 / (2/p) + 1 = 1+p/2 := by field_simp; ring
      rw [he, he', show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]

private theorem setIntegral_gaussianReal_eq_integral_mul {m : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) {A : Set ℝ} (hA : MeasurableSet A) (f : ℝ → ℝ) :
    (∫ x in A, f x ∂gaussianReal m v) = ∫ x in A, f x * gaussianPDFReal m v x := by
  rw [← integral_indicator hA, integral_gaussianReal_eq_integral_smul hv,
    ← integral_indicator hA]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x ∈ A <;> simp [hx, smul_eq_mul, mul_comm]

/-- A real-power Gaussian tail moment is controlled by its tail mass and threshold. -/
theorem integral_gaussian_tail_rpow_le {p b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) :
    (∫ x in Ioi b, x ^ p * gaussianPDFReal 0 1 x) ≤
      (2 : ℝ)^(p-1) * (1-cdf (gaussianReal 0 1) b) *
        (b ^ p + (2 : ℝ)^(p/2) * Real.Gamma (1+p/2)) := by
  have hp0 : 0 ≤ p := by linarith
  have hfi : Integrable (fun x : ℝ => |x|^p) (gaussianReal 0 1) := by
    simpa only [ENNReal.coe_toReal, NNReal.coe_mk, id_eq, Real.norm_eq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) (NNReal.mk p hp0)).integrable_norm_rpow'
  have hshift : Integrable (fun x : ℝ => |x-b|^p) (gaussianReal 0 1) := by
    simpa only [ENNReal.coe_toReal, NNReal.coe_mk, id_eq, Pi.sub_apply, Real.norm_eq_abs] using
      ((memLp_id_gaussianReal (μ := 0) (v := 1) (NNReal.mk p hp0)).sub
        (memLp_const b)).integrable_norm_rpow'
  have hi : IntegrableOn (fun x : ℝ => x^p) (Ioi b) (gaussianReal 0 1) := by
    apply hfi.integrableOn.congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_nonneg (hb.trans (le_of_lt hx))]
  rw [← setIntegral_gaussianReal_eq_integral_mul (by norm_num : (1 : ℝ≥0) ≠ 0)
    measurableSet_Ioi]
  calc
    _ ≤ ∫ x in Ioi b, (2 : ℝ)^(p-1) * (b^p + |x-b|^p) ∂gaussianReal 0 1 := by
      apply setIntegral_mono_on hi
        (((integrable_const (b^p)).add hshift).const_mul _).integrableOn measurableSet_Ioi
      intro x hx
      have hxb : 0 ≤ x-b := sub_nonneg.mpr (le_of_lt hx)
      have h := NNReal.rpow_add_le_mul_rpow_add_rpow (NNReal.mk b hb) (NNReal.mk (x-b) hxb) hp
      have hr : (b+(x-b))^p ≤ (2 : ℝ)^(p-1) * (b^p+(x-b)^p) := by exact_mod_cast h
      simpa only [Pi.add_apply, add_sub_cancel, abs_of_nonneg hxb] using hr
    _ = (2 : ℝ)^(p-1) * (b^p*(1-cdf (gaussianReal 0 1) b) +
        ∫ x in Ioi b, |x-b|^p ∂gaussianReal 0 1) := by
      rw [integral_const_mul, integral_add (integrable_const _) hshift.integrableOn,
        integral_const]
      simp only [smul_eq_mul, measureReal_restrict_apply_univ,
        gaussian_real_Ioi_eq_tail]
      ring
    _ ≤ _ := by
      have h := integral_centered_tail_rpow_le (by linarith : 0 < p) hb
      have h2 : 0 ≤ (2 : ℝ)^(p-1) := Real.rpow_nonneg (by norm_num) _
      nlinarith

/-- The standard Gaussian tail moment bound, with a constant depending only on the exponent. -/
theorem gaussian_tail_moment_bound {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 ≤ b →
      (∫ x in Ioi b, x ^ p * gaussianPDFReal 0 1 x) ≤
        C * (1-cdf (gaussianReal 0 1) b) * (1+b)^p := by
  let K := (2 : ℝ)^(p/2) * Real.Gamma (1+p/2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨(2 : ℝ)^(p-1)*(1+K), by positivity, ?_⟩
  intro b hb
  have h := integral_gaussian_tail_rpow_le hp hb
  have hbpow : b^p ≤ (1+b)^p :=
    Real.rpow_le_rpow hb (by linarith) (by linarith)
  have h1pow : 1 ≤ (1+b)^p := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
        (show 1 ≤ 1+b by linarith) (by linarith : 0 ≤ p)
  have htail : 0 ≤ 1-cdf (gaussianReal 0 1) b := sub_nonneg.mpr (cdf_le_one _ _)
  have h2 : 0 ≤ (2 : ℝ)^(p-1) := Real.rpow_nonneg (by norm_num) _
  calc
    _ ≤ (2 : ℝ)^(p-1) * (1-cdf (gaussianReal 0 1) b) * (b^p+K) := h
    _ ≤ (2 : ℝ)^(p-1) * (1-cdf (gaussianReal 0 1) b) * ((1+K)*(1+b)^p) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg h2 htail)
      nlinarith [mul_le_mul_of_nonneg_left h1pow hK.le]
    _ = _ := by ring

/-- An explicit uniform constant for Gaussian localized moments. Its exponent is real. -/
def gaussianLocalizedMomentConstant (p : ℝ) : ℝ :=
  (2 : ℝ)^(p-1) * ((2 : ℝ)^(p/2) +
    ((2 : ℝ)^(p/2) * Real.Gamma (1+p/2)) / (Real.log 2)^(p/2))

/-- The localized moment constant is positive on the required exponent range. -/
theorem gaussianLocalizedMomentConstant_pos {p : ℝ} (hp : 1 ≤ p) :
    0 < gaussianLocalizedMomentConstant p := by
  unfold gaussianLocalizedMomentConstant
  have hG : 0 < Real.Gamma (1+p/2) := Real.Gamma_pos_of_pos (by linarith)
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  positivity

/-- A Gaussian two-sided tail moment obeys the mass-logarithm bound for every positive mass. -/
theorem gaussian_quantile_tail_moment_le_mass_log {p a : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (ha1 : a ≤ 1) :
    2 * (∫ x in Ioi (gaussianQuantile 0 1 (1-a/2)),
      x ^ p * gaussianPDFReal 0 1 x) ≤
        gaussianLocalizedMomentConstant p * a * (Real.log (2/a))^(p/2) := by
  let b := gaussianQuantile 0 1 (1-a/2)
  let L := Real.log (2/a)
  let K := (2 : ℝ)^(p/2) * Real.Gamma (1+p/2)
  have hb : 0 ≤ b := gaussianQuantile_one_sub_half_nonneg ha ha1
  have hbL : b ≤ Real.sqrt (2*L) := gaussianQuantile_one_sub_half_le_sqrt_log ha ha1
  have hl0 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hl : Real.log (2 : ℝ) ≤ L := by
    apply Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    apply (le_div_iff₀ ha).mpr
    linarith
  have hL : 0 < L := hl0.trans_le hl
  have hp0 : 0 ≤ p/2 := by linarith
  have hbpow : b^p ≤ (2 : ℝ)^(p/2) * L^(p/2) := by
    have h := Real.rpow_le_rpow hb hbL (by linarith : 0 ≤ p)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 2*L),
      show (1/2 : ℝ)*p = p/2 by ring, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hL.le] at h
    exact h
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.Gamma_pos_of_pos (by linarith)).le
  have hlogpow : 0 < (Real.log (2 : ℝ))^(p/2) := Real.rpow_pos_of_pos hl0 _
  have hLpow : (Real.log (2 : ℝ))^(p/2) ≤ L^(p/2) :=
    Real.rpow_le_rpow hl0.le hl hp0
  have hKpow : K ≤ (K/(Real.log (2 : ℝ))^(p/2)) * L^(p/2) := by
    calc
      _ = (K/(Real.log (2 : ℝ))^(p/2)) * (Real.log (2 : ℝ))^(p/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hLpow (div_nonneg hK hlogpow.le)
  have ht := integral_gaussian_tail_rpow_le hp hb
  have hbCDF : cdf (gaussianReal 0 1) b = 1-a/2 :=
    cdf_gaussianQuantile 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
      (show 1-a/2 ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  rw [hbCDF] at ht
  calc
    _ ≤ 2 * ((2 : ℝ)^(p-1) * (1-(1-a/2)) * (b^p+K)) :=
      mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = (2 : ℝ)^(p-1) * a * (b^p+K) := by ring
    _ ≤ (2 : ℝ)^(p-1) * a *
        (((2 : ℝ)^(p/2)+K/(Real.log (2 : ℝ))^(p/2))*L^(p/2)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ha.le)
      nlinarith
    _ = _ := by dsimp only [gaussianLocalizedMomentConstant,K,L]; ring

end ProbabilityTheory
