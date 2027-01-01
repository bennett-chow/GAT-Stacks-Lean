/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.SteklovEnergy
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDual

/-! # Weak dual pairing with translated L2 tests -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev
section Helpers
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma dual_integrable {T : ℝ} {f : ℝ → X →L[ℝ] ℝ} {u : ℝ → X}
    (hf : MemLp f 2 (timeMeasure T)) (hu : MemLp u 2 (timeMeasure T)) :
    Integrable (fun t => f t (u t)) (timeMeasure T) :=
  integrable_bilinear_of_apply_aestronglyMeasurable
    (fun _ => ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ))
    (fun _ _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => le_rfl) hf hu

private lemma cutoff_steklov_identity {T : ℝ} (hT : 0 < T)
    (p : timeH1 (X →L[ℝ] ℝ) T) (U : timeL2 X T)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hη0 : η 0 = 0) (hηT : η T = 0) (h : ℝ) :
    (∫ t, _root_.deriv η t*p.toFun t
      (steklovAverage h ((Icc (0 : ℝ) T).indicator U) t) ∂timeMeasure T)+
    (∫ t, η t*p.toFun t (h⁻¹ • ((Icc (0 : ℝ) T).indicator U (t+h)-
      (Icc (0 : ℝ) T).indicator U t)) ∂timeMeasure T)+
    (∫ t, η t*p.deriv t
      (steklovAverage h ((Icc (0 : ℝ) T).indicator U) t) ∂timeMeasure T) = 0 := by
  obtain ⟨w, _, hw, hwd, hwT⟩ := exists_timeH1_cutoff_steklovAverage_timeL2 hT.le U h
    hη.contDiffOn hη0 hηT
  have hw0 : w.toFun 0 = 0 := by rw [hw 0 ⟨le_rfl, hT.le⟩, hη0, zero_smul]
  have hh := p.integral_dual_deriv_add_deriv_dual hT.le w
  rw [hwT, hw0, map_zero, map_zero, sub_self] at hh
  have ha : MemLp (steklovAverage h ((Icc (0 : ℝ) T).indicator U)) 2 (timeMeasure T) :=
    (Lp.memLp (U.steklovAverage h)).ae_eq (U.coeFn_steklovAverage h)
  have hz : MemLp (fun t => h⁻¹ • ((Icc (0 : ℝ) T).indicator U (t+h)-
      (Icc (0 : ℝ) T).indicator U t)) 2 (timeMeasure T) := by
    have hu : MemLp ((Icc (0 : ℝ) T).indicator U) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp U)
    exact ((hu.comp_measurePreserving (measurePreserving_add_right volume h)).sub hu).const_smul _
      |>.restrict _
  have hi1 := IntegrableOn.mul_continuousOn (K := Icc (0 : ℝ) T)
    (dual_integrable (memLp_of_continuousOn p.continuousOn_toFun) ha)
    hη.continuous_deriv_one.continuousOn isCompact_Icc
  have hi2 := IntegrableOn.mul_continuousOn (K := Icc (0 : ℝ) T)
    (dual_integrable (memLp_of_continuousOn p.continuousOn_toFun) hz)
    hη.continuous.continuousOn isCompact_Icc
  have he1 : (∫ t, p.toFun t (w.deriv t) ∂timeMeasure T) =
      (∫ t, _root_.deriv η t*p.toFun t (steklovAverage h ((Icc (0 : ℝ) T).indicator U) t)
        ∂timeMeasure T)+
      (∫ t, η t*p.toFun t (h⁻¹ • ((Icc (0 : ℝ) T).indicator U (t+h)-
        (Icc (0 : ℝ) T).indicator U t)) ∂timeMeasure T) := by
    rw [← integral_add]
    · apply integral_congr_ae
      filter_upwards [hwd] with t ht
      rw [ht, map_add, map_smul, map_smul]
      rfl
    · simpa only [mul_comm, IntegrableOn, timeMeasure] using hi1
    · simpa only [mul_comm, IntegrableOn, timeMeasure] using hi2
  have he2 : (∫ t, p.deriv t (w.toFun t) ∂timeMeasure T) =
      ∫ t, η t*p.deriv t (steklovAverage h ((Icc (0 : ℝ) T).indicator U) t) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hw t ht, map_smul]
    rfl
  rwa [he1, he2] at hh

private lemma weighted_dual_steklov_limit {T : ℝ}
    (q : timeL2 (X →L[ℝ] ℝ) T) (u : timeL2 X T)
    {η : ℝ → ℝ} (hη : ContinuousOn η (Icc (0 : ℝ) T)) :
    Tendsto (fun h => ∫ t, η t*q t (steklovAverage h ((Icc (0 : ℝ) T).indicator u) t)
        ∂timeMeasure T) (𝓝[≠] 0) (𝓝 (∫ t, η t*q t (u t) ∂timeMeasure T)) := by
  let B := fun t => η t • ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
  have hm x y : AEStronglyMeasurable (fun t => B t x y) (timeMeasure T) := by
    simpa only [B, smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply, timeMeasure] using
      (hη.aestronglyMeasurable measurableSet_Icc).mul_const (x y)
  have hb : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ C*‖ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    dsimp only [B]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _)
  simpa only [B, smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply] using
    timeL2.tendsto_integral_bilinear_steklovAverage B hm hb q u

private lemma weighted_p_steklov_limit {T : ℝ}
    (p : timeH1 (X →L[ℝ] ℝ) T) (u : timeL2 X T)
    {η : ℝ → ℝ} (hη : ContinuousOn η (Icc (0 : ℝ) T)) :
    Tendsto (fun h => ∫ t, η t*p.toFun t (steklovAverage h ((Icc (0 : ℝ) T).indicator u) t)
        ∂timeMeasure T) (𝓝[≠] 0) (𝓝 (∫ t, η t*p.toFun t (u t) ∂timeMeasure T)) := by
  have hp : p.toFunL2 =ᵐ[timeMeasure T] p.toFun := coeFn_ofContinuousOn p.continuousOn_toFun
  have hh := weighted_dual_steklov_limit p.toFunL2 u hη
  have he : (∫ t, η t*p.toFunL2 t (u t) ∂timeMeasure T) =
      ∫ t, η t*p.toFun t (u t) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hp] with t ht
    rw [ht]
  rw [he] at hh
  apply hh.congr'
  filter_upwards [] with h
  apply integral_congr_ae
  filter_upwards [hp] with t ht
  rw [ht]

end Helpers

/-- The weak dual pairing has a two-sided translation limit for arbitrary time L2 tests. -/
theorem timeH1.dual_translation_limit
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : ℝ} (hT : 0 < T) (p : timeH1 (X →L[ℝ] ℝ) T) (W : timeL2 X T)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) :
    Integrable (fun t => _root_.deriv η t * p.toFun t (W t)) (timeMeasure T) ∧
    Integrable (fun t => η t * p.deriv t (W t)) (timeMeasure T) ∧
    (∀ h : ℝ, Integrable (fun t => η t * p.toFun t
      (h⁻¹ • ((Icc (0 : ℝ) T).indicator W (t + h) -
        (Icc (0 : ℝ) T).indicator W t))) (timeMeasure T)) ∧
    Tendsto (fun h : ℝ => ∫ t, η t * p.toFun t
      (h⁻¹ • ((Icc (0 : ℝ) T).indicator W (t + h) -
        (Icc (0 : ℝ) T).indicator W t)) ∂timeMeasure T)
      (𝓝[≠] 0) (𝓝 (-((∫ t, _root_.deriv η t * p.toFun t (W t) ∂timeMeasure T) +
        ∫ t, η t * p.deriv t (W t) ∂timeMeasure T))) := by
  have hη0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hηs ht).1.false)
  have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hηs ht).2.false)
  obtain ⟨B, hB⟩ := hηc.exists_bound_of_continuousOn hη.continuous.continuousOn
  have hb (t : ℝ) : ‖η t‖ ≤ max B 0 := by
    by_cases ht : t ∈ tsupport η
    · exact (hB t ht).trans (le_max_left _ _)
    · simp only [image_eq_zero_of_notMem_tsupport ht, norm_zero]
      exact le_max_right _ _
  have hi₁ : Integrable (fun t => _root_.deriv η t * p.toFun t (W t)) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn
      (dual_integrable (memLp_of_continuousOn p.continuousOn_toFun) (Lp.memLp W)) isCompact_Icc
  have hi₂ : Integrable (fun t => η t * p.deriv t (W t)) (timeMeasure T) :=
    (dual_integrable (Lp.memLp p.deriv) (Lp.memLp W)).bdd_mul
      hη.continuous.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hi₁, hi₂, ?_, ?_⟩
  · intro h
    have hw : MemLp ((Icc (0 : ℝ) T).indicator W) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp W)
    have hd : MemLp (fun t => h⁻¹ • ((Icc (0 : ℝ) T).indicator W (t + h) -
        (Icc (0 : ℝ) T).indicator W t)) 2 (timeMeasure T) :=
      ((hw.comp_measurePreserving (measurePreserving_add_right volume h)).sub hw).const_smul _
        |>.restrict _
    exact (dual_integrable (memLp_of_continuousOn p.continuousOn_toFun) hd).bdd_mul
      hη.continuous.aestronglyMeasurable (Eventually.of_forall hb)
  · have hP := (weighted_p_steklov_limit p W hη.continuous_deriv_one.continuousOn).add
      (weighted_dual_steklov_limit p.deriv W hη.continuous.continuousOn)
    apply hP.neg.congr'
    filter_upwards with h
    have he := cutoff_steklov_identity hT p W hη hη0 hηT h
    linarith

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
