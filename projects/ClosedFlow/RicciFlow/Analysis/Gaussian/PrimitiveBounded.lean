/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.PrimitiveInterpolation
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Recovery of functions with bounded derivative by the same Gaussian operator

Smooth cutoffs identify the accepted common L2 operator on bounded C1 derivative
data. The resulting lower-exponent inequality applies to C2 complex functions
with bounded derivative, including affine functions with noncompact derivative
support. The measure is the actual variance-two Gaussian; the mean atom retains
mass one. This is an analytic input for the geometric transfer, not that transfer.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal ContDiff

namespace RicciFlow.Analysis.Gaussian

private instance : MeasurableSingletonClass (ℝ ⊕ Unit) := by
  constructor
  intro a
  cases a with
  | inl x => simpa only [image_singleton] using (measurableSet_singleton x).inl_image
  | inr u => simpa only [image_singleton] using (measurableSet_singleton u).inr_image

private theorem inl_embedding : MeasurableEmbedding (Sum.inl : ℝ → ℝ ⊕ Unit) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩

private theorem data_aestronglyMeasurable {v : ℝ → ℂ}
    (hv : AEStronglyMeasurable v (gaussianReal 0 2)) (m : ℂ) :
    AEStronglyMeasurable (gaussianMeanData v m) gaussianMeanMeasure := by
  have hm : AEStronglyMeasurable (gaussianMeanData v m)
      ((gaussianReal 0 2).map Sum.inl) :=
    inl_embedding.aestronglyMeasurable_map_iff.mpr hv
  exact hm.add_measure aestronglyMeasurable_dirac

/-- Every finite positive moment of the augmented data is its Gaussian moment
plus the freely specified mean atom. No probability normalization is introduced. -/
theorem gaussianMeanData_rpow_lpNorm {p : ℝ} (hp : 0 < p)
    {v : ℝ → ℂ} (hv : MemLp v (ENNReal.ofReal p) (gaussianReal 0 2)) (m : ℂ) :
    lpNorm (gaussianMeanData v m) (ENNReal.ofReal p) gaussianMeanMeasure ^ p =
      (∫ x, ‖v x‖ ^ p ∂gaussianReal 0 2) + ‖m‖ ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hi : Integrable (fun x => ‖v x‖ ^ p) (gaussianReal 0 2) := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      hv.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hd : Integrable (fun a => ‖gaussianMeanData v m a‖ ^ p) gaussianMeanMeasure := by
    rw [gaussianMeanMeasure, integrable_add_measure]
    exact ⟨inl_embedding.integrable_map_iff.mpr hi, integrable_dirac (by finiteness)⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top
    (data_aestronglyMeasurable hv.aestronglyMeasurable m),
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  rw [gaussianMeanMeasure] at hd ⊢
  rw [integral_add_measure hd.left_of_add_measure hd.right_of_add_measure,
    inl_embedding.integral_map, integral_dirac]
  rfl

private theorem bounded_memLp {v : ℝ → ℂ} (hv : Continuous v) {D : ℝ}
    (hD : ∀ x, ‖v x‖ ≤ D) (p : ℝ≥0∞) : MemLp v p (gaussianReal 0 2) :=
  (memLp_const D).mono' hv.aestronglyMeasurable (Eventually.of_forall hD)

/-- Linear growth from the derivative bound supplies square-integrability of
the function itself, without a supplied moment or compact-support hypothesis. -/
theorem gaussian_memLp_two_of_bounded_deriv {h : ℝ → ℂ}
    (hh : ContDiff ℝ 2 h) {D : ℝ} (hD : ∀ x, ‖deriv h x‖ ≤ D) :
    MemLp h 2 (gaussianReal 0 2) := by
  have hb (x : ℝ) : ‖h x‖ ≤ D * |x| + ‖h 0‖ := by
    have hd : ‖h x - h 0‖ ≤ D * |x| := by
      simpa only [sub_zero, Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_deriv_le
          (fun y (_ : y ∈ (univ : Set ℝ)) => hh.differentiable (by norm_num) y)
          (fun y _ => hD y) convex_univ (mem_univ 0) (mem_univ x)
    calc
      ‖h x‖ = ‖(h x - h 0) + h 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖h x - h 0‖ + ‖h 0‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hd le_rfl
  have hi : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 2) := by
    simpa only [id_eq, Real.norm_eq_abs] using
      (memLp_id_gaussianReal' (μ := 0) (v := 2) 2 (by norm_num)).norm
  exact ((hi.const_mul D).add (memLp_const ‖h 0‖)).mono'
    hh.continuous.aestronglyMeasurable (Eventually.of_forall hb)

/-- The bounded continuous derivative has every Gaussian moment, including L2. -/
theorem gaussian_deriv_memLp_of_bounded {h : ℝ → ℂ}
    (hh : ContDiff ℝ 2 h) {D : ℝ} (hD : ∀ x, ‖deriv h x‖ ≤ D) (p : ℝ≥0∞) :
    MemLp (deriv h) p (gaussianReal 0 2) :=
  bounded_memLp (hh.continuous_deriv (by norm_num)) hD p

private def cutoff (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := n + 1
  rOut := n + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private def cutData (v : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ := cutoff n x • v x

private theorem cutData_contDiff {v : ℝ → ℂ} (hv : ContDiff ℝ 1 v) (n : ℕ) :
    ContDiff ℝ 1 (cutData v n) := (cutoff n).contDiff.smul hv

private theorem cutData_support (v : ℝ → ℂ) (n : ℕ) :
    HasCompactSupport (cutData v n) := (cutoff n).hasCompactSupport.smul_right

private theorem cutData_bound {v : ℝ → ℂ} {D : ℝ}
    (hD : ∀ x, ‖v x‖ ≤ D) (n : ℕ) (x : ℝ) : ‖cutData v n x‖ ≤ D := by
  calc
    ‖cutData v n x‖ = cutoff n x * ‖v x‖ := by
      simp only [cutData, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (cutoff n).nonneg]
    _ ≤ ‖v x‖ := mul_le_of_le_one_left (norm_nonneg _) (cutoff n).le_one
    _ ≤ D := hD x

private theorem cutoff_eventually (x : ℝ) : ∀ᶠ n in atTop, cutoff n x = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
  apply (cutoff n).one_of_mem_closedBall
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, cutoff]
  linarith

private theorem primitive_continuous {v : ℝ → ℂ} (hv : Continuous v) :
    Continuous (fun x => ∫ y in 0..x, v y) :=
  continuous_iff_continuousAt.mpr fun _x =>
    (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).continuousAt

private theorem primitive_bound {v : ℝ → ℂ} {D : ℝ}
    (hD : ∀ x, ‖v x‖ ≤ D) (x : ℝ) : ‖∫ y in 0..x, v y‖ ≤ D * |x| := by
  simpa only [sub_zero] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (fun y _ => hD y)

private theorem primitive_cut_eventually (v : ℝ → ℂ) (x : ℝ) :
    (fun n => ∫ y in 0..x, cutData v n y) =ᶠ[atTop] (fun _ => ∫ y in 0..x, v y) := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
  apply intervalIntegral.integral_congr
  intro y hy
  have hyx : |y| ≤ |x| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hy
  have hcut : cutoff n y = 1 := by
    apply (cutoff n).one_of_mem_closedBall
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, cutoff]
    linarith
  simp only [cutData, hcut, one_smul]

private theorem primitive_mean_tendsto {v : ℝ → ℂ} (hv : Continuous v) {D : ℝ}
    (hD : ∀ x, ‖v x‖ ≤ D) :
    Tendsto (fun n => ∫ x, (∫ y in 0..x, cutData v n y) ∂gaussianReal 0 2) atTop
      (𝓝 (∫ x, (∫ y in 0..x, v y) ∂gaussianReal 0 2)) := by
  apply tendsto_integral_of_dominated_convergence (fun x : ℝ => D * |x|)
  · intro n
    exact (primitive_continuous ((cutoff n).continuous.smul hv)).aestronglyMeasurable
  · have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 2) := by
      simpa only [id_eq, Real.norm_eq_abs] using
        ((memLp_id_gaussianReal' (μ := 0) (v := 2) 1 (by norm_num)).integrable le_rfl).norm
    exact hi.const_mul D
  · exact fun n => Eventually.of_forall (primitive_bound (cutData_bound hD n))
  · exact Eventually.of_forall fun x =>
      tendsto_const_nhds.congr' (primitive_cut_eventually v x).symm

private theorem cutData_toLp_tendsto {v : ℝ → ℂ} (hv : ContDiff ℝ 1 v) {D : ℝ}
    (hD : ∀ x, ‖v x‖ ≤ D) (m : ℂ) :
    Tendsto (fun n => (gaussianMeanData_memLp
      ((cutData_contDiff hv n).continuous.memLp_of_hasCompactSupport (cutData_support v n)) m).toLp
        (gaussianMeanData (cutData v n) m)) atTop
      (𝓝 ((gaussianMeanData_memLp (bounded_memLp hv.continuous hD 2) m).toLp
        (gaussianMeanData v m))) := by
  let F (n : ℕ) := gaussianMeanData (cutData v n) m
  have hF (n : ℕ) : AEStronglyMeasurable (F n) gaussianMeanMeasure :=
    (gaussianMeanData_memLp
      ((cutData_contDiff hv n).continuous.memLp_of_hasCompactSupport
        (cutData_support v n)) m).aestronglyMeasurable
  have hD0 : 0 ≤ D := (norm_nonneg (v 0)).trans (hD 0)
  have hdom (n : ℕ) (a : ℝ ⊕ Unit) : ‖F n a‖ ≤ D + ‖m‖ := by
    cases a with
    | inl x => exact (cutData_bound hD n x).trans (le_add_of_nonneg_right (norm_nonneg m))
    | inr u => exact le_add_of_nonneg_left hD0
  have hui : UnifIntegrable F 2 gaussianMeanMeasure := by
    apply (unifIntegrable_const (ι := ℕ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num) (memLp_const (μ := gaussianMeanMeasure) ((D + ‖m‖ : ℝ) : ℂ))).ae_mono hF
    intro n
    exact Eventually.of_forall fun a => by
      rw [enorm_le_iff_norm_le]
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        (hdom n a).trans (le_abs_self _)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr
  apply tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) hF
    (gaussianMeanData_memLp (bounded_memLp hv.continuous hD 2) m) hui
  exact Eventually.of_forall fun a => by
    cases a with
    | inl x =>
      apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_eventually x] with n hn
      simp only [F, gaussianMeanData, Sum.elim_inl, cutData, hn, one_smul]
    | inr u => exact tendsto_const_nhds

/-- The SAME accepted L2 operator recovers bounded C1 derivative data. Smooth
compact cutoffs are internal to the proof; no recovery hypothesis is supplied. -/
theorem gaussianPrimitiveL2_apply_bounded {v : ℝ → ℂ} (hv : ContDiff ℝ 1 v)
    {D : ℝ} (hD : ∀ x, ‖v x‖ ≤ D) (m : ℂ) :
    gaussianPrimitiveL2 ((gaussianMeanData_memLp (bounded_memLp hv.continuous hD 2) m).toLp
      (gaussianMeanData v m)) =ᵐ[gaussianReal 0 2]
        fun x => gaussianCenteredPrimitive v x + m := by
  let f (n : ℕ) : Lp ℂ 2 gaussianMeanMeasure :=
    (gaussianMeanData_memLp
      ((cutData_contDiff hv n).continuous.memLp_of_hasCompactSupport (cutData_support v n)) m).toLp
        (gaussianMeanData (cutData v n) m)
  have ht := gaussianPrimitiveL2.continuous.tendsto
    ((gaussianMeanData_memLp (bounded_memLp hv.continuous hD 2) m).toLp
      (gaussianMeanData v m)) |>.comp (cutData_toLp_tendsto hv hD m)
  have he (n : ℕ) : gaussianPrimitiveL2 (f n) =ᵐ[gaussianReal 0 2]
      fun x => gaussianCenteredPrimitive (cutData v n) x + m :=
    gaussianPrimitiveL2_apply (cutData_contDiff hv n) (cutData_support v n) m
  apply tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp ht)
  apply tendstoInMeasure_of_tendsto_ae
    (fun n => Lp.aestronglyMeasurable (gaussianPrimitiveL2 (f n)))
  filter_upwards [ae_all_iff.mpr he] with x hx
  change Tendsto (fun n => gaussianPrimitiveL2 (f n) x) atTop
    (𝓝 (gaussianCenteredPrimitive v x + m))
  simp only [hx]
  have hp : Tendsto (fun n => ∫ y in 0..x, cutData v n y) atTop
      (𝓝 (∫ y in 0..x, v y)) :=
    tendsto_const_nhds.congr' (primitive_cut_eventually v x).symm
  simpa only [gaussianCenteredPrimitive] using
    (hp.sub (primitive_mean_tendsto hv.continuous hD)).add_const m

/-- Recovery using the actual Gaussian mean for any C2 complex function with
globally bounded derivative, with all L2 membership produced from that bound. -/
theorem gaussianPrimitiveL2_deriv_add_mean_bounded {h : ℝ → ℂ}
    (hh : ContDiff ℝ 2 h) {D : ℝ} (hD : ∀ x, ‖deriv h x‖ ≤ D) :
    gaussianPrimitiveL2 ((gaussianMeanData_memLp
      (gaussian_deriv_memLp_of_bounded hh hD 2) (∫ x, h x ∂gaussianReal 0 2)).toLp
        (gaussianMeanData (deriv h) (∫ x, h x ∂gaussianReal 0 2))) =ᵐ[gaussianReal 0 2] h := by
  have hi : Integrable h (gaussianReal 0 2) :=
    (gaussian_memLp_two_of_bounded_deriv hh hD).integrable (by norm_num)
  have hd : ContDiff ℝ 1 (deriv h) := hh.deriv'
  have hp (x : ℝ) : (∫ y in 0..x, deriv h y) = h x - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => (hh.differentiable (by norm_num) y).hasDerivAt)
      (hd.continuous.intervalIntegrable _ _)
  filter_upwards [gaussianPrimitiveL2_apply_bounded hd hD (∫ x, h x ∂gaussianReal 0 2)] with x hx
  rw [hx]
  simp only [gaussianCenteredPrimitive, hp,
    integral_sub hi (integrable_const (h 0)), integral_const, probReal_univ, one_smul]
  abel

/-- The continuous lower-exponent coefficient with sharp endpoints now bounds a
function with bounded derivative, using its actual derivative moment and mean. -/
theorem gaussian_bounded_deriv_rpow_lpNorm_le {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2)
    {h : ℝ → ℂ} (hh : ContDiff ℝ 2 h) {D : ℝ} (hD : ∀ x, ‖deriv h x‖ ≤ D) :
    lpNorm h (ENNReal.ofReal p) (gaussianReal 0 2) ^ p ≤
      gaussianPrimitiveLowerCoefficient p *
        ((∫ x, ‖deriv h x‖ ^ p ∂gaussianReal 0 2) + ‖∫ x, h x ∂gaussianReal 0 2‖ ^ p) := by
  have hi := gaussian_deriv_memLp_of_bounded hh hD 2
  let m := ∫ x, h x ∂gaussianReal 0 2
  have he := gaussianPrimitiveL2_rpow_lpNorm_le hp
    ((gaussianMeanData_memLp hi m).toLp (gaussianMeanData (deriv h) m))
  have hout := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := ENNReal.ofReal p)
    (gaussianPrimitiveL2_deriv_add_mean_bounded hh hD))
  have hin := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := ENNReal.ofReal p)
    (gaussianMeanData_memLp hi m).coeFn_toLp)
  rw [toReal_eLpNorm, toReal_eLpNorm] at hout hin
  rw [hout, hin, gaussianMeanData_rpow_lpNorm (lt_of_lt_of_le zero_lt_one hp.1)
    (gaussian_deriv_memLp_of_bounded hh hD (ENNReal.ofReal p)) m] at he
  exact he

/-- The same bound in the moment form needed by the Gaussian-noise transfer. -/
theorem gaussian_bounded_deriv_moment_le {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2)
    {h : ℝ → ℂ} (hh : ContDiff ℝ 2 h) {D : ℝ} (hD : ∀ x, ‖deriv h x‖ ≤ D) :
    (∫ x, ‖h x‖ ^ p ∂gaussianReal 0 2) ≤
      gaussianPrimitiveLowerCoefficient p *
        ((∫ x, ‖deriv h x‖ ^ p ∂gaussianReal 0 2) + ‖∫ x, h x ∂gaussianReal 0 2‖ ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp.1
  have he := gaussian_bounded_deriv_rpow_lpNorm_le hp hh hD
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
    hh.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
    ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
    inv_mul_cancel₀ hp0.ne', Real.rpow_one] at he
  exact he

end RicciFlow.Analysis.Gaussian
