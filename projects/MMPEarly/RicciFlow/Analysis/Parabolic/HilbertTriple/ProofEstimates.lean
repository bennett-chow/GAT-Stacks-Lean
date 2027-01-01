/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.ProofProducts

/-! The mass-dual Agmon bound and its two-curve version. The regular identity is integrated
in its base time, so the bound uses the dual mass derivative instead of the strong V derivative. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Rewrite the regular energy integrand using its actual L2 representatives. -/
theorem regular_energy_L2 (ι : V →L[ℝ] W) (T : ℝ) (v : timeH1 V T)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    ‖ι (v.toFun b)‖ ^ 2 - ‖ι (v.toFun a)‖ ^ 2 =
      2 * ∫ t in a..b,
        ((massOnV V W ι).compLpL 2 (timeMeasure T) v.deriv) t (v.toFunL2 t) := by
  rw [regular_energy V W ι T v a b ha hb, ← intervalIntegral.integral_const_mul]
  apply integral_congr_time_ae (ha := ha) (hb := hb)
  filter_upwards [(massOnV V W ι).coeFn_compLpL v.deriv,
    coeFn_ofContinuousOn v.continuousOn_toFun] with t hg hv
  change v.toFunL2 t = v.toFun t at hv
  rw [hg, hv]

/-- The oscillation is controlled by the mass-dual derivative and the V-valued L2 norm. -/
theorem regular_energy_oscillation (ι : V →L[ℝ] W) (T : ℝ) (v : timeH1 V T)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    |‖ι (v.toFun b)‖ ^ 2 - ‖ι (v.toFun a)‖ ^ 2| ≤
      2 * ‖(massOnV V W ι).compLpL 2 (timeMeasure T) v.deriv‖ * ‖v.toFunL2‖ := by
  rw [regular_energy_L2 V W ι T v ha hb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbnd := (norm_intervalIntegral_le_timeL1
    (dual_pair_integrable V T
      ((massOnV V W ι).compLpL 2 (timeMeasure T) v.deriv) v.toFunL2) ha hb).trans
    (dual_pair_L1_bound V T
      ((massOnV V W ι).compLpL 2 (timeMeasure T) v.deriv) v.toFunL2)
  simpa only [Real.norm_eq_abs, mul_assoc] using
    mul_le_mul_of_nonneg_left hbnd (by norm_num : (0 : ℝ) ≤ 2)

/-- The precise uniform mass-dual estimate, including the original inclusion norm. -/
theorem uniform_estimate_producer : UniformEstimateContract V W := by
  intro ι T hT v t ht
  let C := 2 * ‖(massOnV V W ι).compLpL 2 (timeMeasure T) v.deriv‖ * ‖v.toFunL2‖
  have hi : Integrable (fun s => ‖v.toFunL2 s‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v.toFunL2)).mp
      (Lp.memLp v.toFunL2)
  have hbound : ∀ᵐ s ∂timeMeasure T,
      ‖ι (v.toFun t)‖ ^ 2 ≤ ‖ι‖ ^ 2 * ‖v.toFunL2 s‖ ^ 2 + C := by
    filter_upwards [coeFn_ofContinuousOn v.continuousOn_toFun,
      ae_restrict_mem measurableSet_Icc] with s hs hsmem
    have hosc := (le_abs_self _).trans (regular_energy_oscillation V W ι T v hsmem ht)
    have hop := ι.le_opNorm (v.toFun s)
    have hop₂ : ‖ι (v.toFun s)‖ ^ 2 ≤ ‖ι‖ ^ 2 * ‖v.toFun s‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (ι (v.toFun s))) hop 2
    change v.toFunL2 s = v.toFun s at hs
    rw [hs]
    change ‖ι (v.toFun t)‖ ^ 2 ≤ ‖ι‖ ^ 2 * ‖v.toFun s‖ ^ 2 +
      2 * ‖(massOnV V W ι).compLpL 2 (timeMeasure T) v.deriv‖ * ‖v.toFunL2‖
    linarith
  have hint := integral_mono_ae (integrable_const (‖ι (v.toFun t)‖ ^ 2))
    ((hi.const_mul _).add (integrable_const C)) hbound
  change (∫ s, ‖ι (v.toFun t)‖ ^ 2 ∂timeMeasure T) ≤
    ∫ s, ‖ι‖ ^ 2 * ‖v.toFunL2 s‖ ^ 2 + C ∂timeMeasure T at hint
  have hnorm : (∫ s, ‖v.toFunL2 s‖ ^ 2 ∂timeMeasure T) = ‖v.toFunL2‖ ^ 2 :=
    (norm_sq_eq_integral v.toFunL2).symm
  rw [integral_add (hi.const_mul _) (integrable_const C), integral_const_mul, hnorm,
    integral_const, integral_const,
    timeMeasure_real_univ hT.le] at hint
  simp only [smul_eq_mul] at hint
  have hdiv : (‖ι‖ ^ 2 / T) * T = ‖ι‖ ^ 2 := div_mul_cancel₀ _ hT.ne'
  have hdivA := congrArg (fun x : ℝ => x * ‖v.toFunL2‖ ^ 2) hdiv
  change T * ‖ι (v.toFun t)‖ ^ 2 ≤ ‖ι‖ ^ 2 * ‖v.toFunL2‖ ^ 2 +
    T * (2 * ‖(massOnV V W ι).compLpL 2 (timeMeasure T) v.deriv‖ * ‖v.toFunL2‖) at hint
  nlinarith [hdivA]

omit [CompleteSpace V] in
/-- Pointwise subtraction agrees with the native H1 additive structure on the time interval. -/
theorem timeH1_toFun_sub (T : ℝ) (v z : timeH1 V T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) : (v - z).toFun t = v.toFun t - z.toFun t := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ z, timeH1.toFun_add _ _ ht,
    timeH1.toFun_smul _ _ ht, neg_one_smul, sub_eq_add_neg]

/-- The precise two-index estimate follows by applying the proved bound to the actual difference. -/
theorem difference_estimate_producer : DifferenceEstimateContract V W := by
  intro ι T hT v z t ht
  have h := uniform_estimate_producer V W ι T hT (v - z) t ht
  have hderiv : (v - z).deriv = v.deriv - z.deriv := rfl
  have hL2 : (v - z).toFunL2 = v.toFunL2 - z.toFunL2 :=
    (timeH1.toTimeL2 V T).map_sub v z
  rw [timeH1_toFun_sub V T v z ht, map_sub, hderiv, hL2] at h
  exact h

end Pro.HilbertTriple
