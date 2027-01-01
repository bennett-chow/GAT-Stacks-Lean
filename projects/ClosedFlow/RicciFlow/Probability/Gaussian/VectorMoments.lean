/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.Moments
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sharp vector moments by Gaussian averaging

The product Gaussian density and Haar radial integration give the exact norm moment.
Fubini and the scalar projection law then give the sharp directional-to-vector comparison.
Positive dimension is explicit in the radial Gamma formula; the projection identity also
covers the zero vector. Real exponents are not restricted to integers.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Real WithLp
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

private theorem pi_standardGaussian_eq_density {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  classical
  have hprod : Integrable (fun x : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) volume :=
    Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 1)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hprod.integrableOn
      (ae_of_all _ (fun x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (x i))))]
  change ENNReal.ofReal (∫ x, (∏ i, gaussianPDFReal 0 1 (x i))
      ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  simp_rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0) ≠ 0)]
  exact ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))

private theorem prod_gaussianPDFReal_eq {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    (∏ i, gaussianPDFReal 0 1 (z i)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
        Real.exp (-‖toLp 2 z‖ ^ 2 / 2) := by
  classical
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

private theorem integral_stdGaussian_density {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) :
    ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
        ∫ x : EuclideanSpace ℝ ι, Real.exp (-‖x‖ ^ 2 / 2) * f x := by
  classical
  rw [← map_pi_eq_stdGaussian]
  erw [(MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding.integral_map,
    pi_standardGaussian_eq_density]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have hprod (z : ι → ℝ) : 0 ≤ ∏ i, gaussianPDFReal 0 1 (z i) :=
      Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (z i))
    simp_rw [ENNReal.toReal_ofReal (hprod _), smul_eq_mul, prod_gaussianPDFReal_eq,
      mul_assoc]
    rw [integral_const_mul]
    congr 1
    exact (PiLp.volume_preserving_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
      (fun x : EuclideanSpace ℝ ι => Real.exp (-‖x‖ ^ 2 / 2) * f x)
  · exact ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ (fun i _ =>
        (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)))
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

private theorem integral_gaussian_norm_rpow_volume {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ} (hp : 0 ≤ p) :
    (∫ x : EuclideanSpace ℝ ι, Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ p) =
      (Fintype.card ι : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1) *
        ((2 : ℝ) ^ (((Fintype.card ι : ℝ) + p) / 2) *
          Real.Gamma (((Fintype.card ι : ℝ) + p) / 2) / 2) := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hnr : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => Real.exp (-r ^ 2 / 2) * r ^ p)]
  simp only [finrank_euclideanSpace, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  have he : (∫ r in Ioi (0 : ℝ),
      r ^ (Fintype.card ι - 1) * (Real.exp (-r ^ 2 / 2) * r ^ p)) =
      ∫ r in Ioi (0 : ℝ),
        r ^ ((Fintype.card ι : ℝ) - 1 + p) * Real.exp (-(1/2 : ℝ) * r ^ (2 : ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr0 : 0 < r := hr
    dsimp only
    rw [Real.rpow_two, ← Real.rpow_natCast r (Fintype.card ι - 1),
      Nat.cast_sub hn, Nat.cast_one, Real.rpow_add hr0]
    rw [show -r ^ 2 / 2 = -(1/2 : ℝ) * r ^ 2 by ring]
    ring
  rw [he, integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
    (by linarith : -1 < (Fintype.card ι : ℝ) - 1 + p) (by norm_num : (0 : ℝ) < 1/2)]
  have hsum : ((Fintype.card ι : ℝ) - 1 + p + 1) / 2 =
      ((Fintype.card ι : ℝ) + p) / 2 := by ring
  rw [neg_div, hsum]
  rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  ring

/-- The sharp radial real-power moment of the standard Gaussian in positive finite dimension. -/
theorem integral_norm_rpow_stdGaussian {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ} (hp : 0 ≤ p) :
    (∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ p ∂stdGaussian (EuclideanSpace ℝ ι)) =
      (2 : ℝ) ^ (p / 2) * Real.Gamma (((Fintype.card ι : ℝ) + p) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2) := by
  let C := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
    (Fintype.card ι : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1)
  have hf (q : ℝ) (hq : 0 ≤ q) :
      (∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ q ∂stdGaussian (EuclideanSpace ℝ ι)) =
        C * (2 : ℝ) ^ (((Fintype.card ι : ℝ) + q) / 2) *
          Real.Gamma (((Fintype.card ι : ℝ) + q) / 2) / 2 := by
    rw [integral_stdGaussian_density, integral_gaussian_norm_rpow_volume hq]
    dsimp [C]
    ring
  have hz : C * (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
      Real.Gamma ((Fintype.card ι : ℝ) / 2) / 2 = 1 := by
    simpa using (hf 0 le_rfl).symm
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hG : Real.Gamma ((Fintype.card ι : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  rw [hf p hp]
  calc
    _ = (C * (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.Gamma ((Fintype.card ι : ℝ) / 2) / 2) *
        ((2 : ℝ) ^ (p / 2) * Real.Gamma (((Fintype.card ι : ℝ) + p) / 2) /
          Real.Gamma ((Fintype.card ι : ℝ) / 2)) := by
      rw [show ((Fintype.card ι : ℝ) + p) / 2 =
        (Fintype.card ι : ℝ) / 2 + p / 2 by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      field_simp
    _ = _ := by rw [hz, one_mul]

/-- Every linear projection of the standard Gaussian has the exact scalar Gaussian moment. -/
theorem integral_abs_inner_rpow_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) {p : ℝ} (hp : 0 < p) :
    (∫ z, |inner ℝ v z| ^ p ∂stdGaussian E) =
      ‖v‖ ^ p * ((2 : ℝ) ^ (p / 2) *
        Real.Gamma ((p+1)/2) / Real.sqrt Real.pi) := by
  by_cases hv : v = 0
  · simp [hv, Real.zero_rpow hp.ne']
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm,
    Real.toNNReal_of_nonneg (sq_nonneg ‖v‖)] at hmap
  have hm : Measurable (fun x : ℝ => |x| ^ p) :=
    continuous_abs.measurable.pow_const p
  calc
    _ = ∫ x : ℝ, |x| ^ p ∂(stdGaussian E).map (innerSL ℝ v) :=
      (integral_map (innerSL ℝ v).continuous.measurable.aemeasurable
        hm.aestronglyMeasurable).symm
    _ = _ := by rw [hmap, integral_abs_rpow_gaussianReal_scale (by linarith) hnorm]

/-- All nonnegative real powers of the standard Gaussian norm are integrable. -/
theorem integrable_norm_rpow_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun z : E => ‖z‖ ^ p) (stdGaussian E) := by
  simpa only [ENNReal.coe_toReal, NNReal.coe_mk, id_eq] using
    (IsGaussian.memLp_id (stdGaussian E) (NNReal.mk p hp) ENNReal.coe_ne_top).integrable_norm_rpow'

/-- Gaussian averaging converts uniform directional moments to the sharp radial bound.
The integrability hypothesis concerns the given random vector, not its numerical moment bound. -/
theorem integral_norm_rpow_le_of_directional_moments
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {μ : Measure Ω} [SFinite μ] {Q : Ω → EuclideanSpace ℝ ι}
    (hQ : Measurable Q) {p : ℝ} (hp : 0 < p)
    (hi : Integrable (fun y => ‖Q y‖ ^ p) μ) {A : ℝ}
    (hdir : ∀ z : EuclideanSpace ℝ ι,
      (∫ y, |inner ℝ (Q y) z| ^ p ∂μ) ≤ A * ‖z‖ ^ p) :
    (∫ y, ‖Q y‖ ^ p ∂μ) ≤
      A * (Real.sqrt Real.pi * Real.Gamma (((Fintype.card ι : ℝ) + p) / 2) /
        (Real.Gamma ((p+1)/2) * Real.Gamma ((Fintype.card ι : ℝ) / 2))) := by
  let ν := stdGaussian (EuclideanSpace ℝ ι)
  have hν : Integrable (fun z : EuclideanSpace ℝ ι => ‖z‖ ^ p) ν :=
    integrable_norm_rpow_stdGaussian hp.le
  have hjoint : Integrable (fun yz : Ω × EuclideanSpace ℝ ι =>
      |inner ℝ (Q yz.1) yz.2| ^ p) (μ.prod ν) := by
    apply (hi.mul_prod hν).mono'
    · have hm : Measurable (fun yz : Ω × EuclideanSpace ℝ ι => inner ℝ (Q yz.1) yz.2) :=
        (show Continuous (fun zz : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
          inner ℝ zz.1 zz.2) from continuous_fst.inner continuous_snd).measurable.comp
            ((hQ.comp measurable_fst).prodMk measurable_snd)
      exact (continuous_abs.measurable.comp hm).pow_const p |>.aestronglyMeasurable
    · apply ae_of_all
      intro yz
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      calc
        _ ≤ (‖Q yz.1‖ * ‖yz.2‖) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm _ _) hp.le
        _ = _ := Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  have hfub := integral_integral_swap (f := fun y z => |inner ℝ (Q y) z| ^ p) hjoint
  have hproj : (∫ y, ∫ z, |inner ℝ (Q y) z| ^ p ∂ν ∂μ) =
      (∫ y, ‖Q y‖ ^ p ∂μ) *
        ((2 : ℝ) ^ (p/2) * Real.Gamma ((p+1)/2) / Real.sqrt Real.pi) := by
    simp_rw [show ν = stdGaussian (EuclideanSpace ℝ ι) from rfl,
      integral_abs_inner_rpow_stdGaussian _ hp]
    exact integral_mul_const _ _
  have hle : (∫ y, ‖Q y‖ ^ p ∂μ) *
      ((2 : ℝ) ^ (p/2) * Real.Gamma ((p+1)/2) / Real.sqrt Real.pi) ≤
      A * ((2 : ℝ) ^ (p/2) * Real.Gamma (((Fintype.card ι : ℝ) + p)/2) /
        Real.Gamma ((Fintype.card ι : ℝ)/2)) := by
    rw [← hproj, hfub]
    calc
      _ ≤ ∫ z, A * ‖z‖ ^ p ∂ν :=
        integral_mono hjoint.integral_prod_right (hν.const_mul A) hdir
      _ = _ := by rw [integral_const_mul, integral_norm_rpow_stdGaussian hp.le]
  have hG : 0 < Real.Gamma ((p+1)/2) := Real.Gamma_pos_of_pos (by linarith)
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have htwo : 0 < (2 : ℝ) ^ (p/2) := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < (2 : ℝ) ^ (p/2) * Real.Gamma ((p+1)/2) / Real.sqrt Real.pi := by positivity
  apply (mul_le_mul_iff_left₀ hc).mp
  calc
    _ ≤ A * ((2 : ℝ) ^ (p/2) * Real.Gamma (((Fintype.card ι : ℝ) + p)/2) /
        Real.Gamma ((Fintype.card ι : ℝ)/2)) := by simpa only [mul_comm] using hle
    _ = _ := by field_simp

end ProbabilityTheory
