/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow and Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.SteklovEnergy
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDual
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Energy from bounded scalar moving-mass variation

Adapted from Bennett Chow's `MovingMassEnergy` at #935. The centered
Steklov argument is retained; its operator derivative hypotheses are replaced
by bounded scalar pair derivatives. The dominated-convergence step uses the
scalar slope limit at the actual vector U(t), with uniform operator bounds.

Centered Steklov tests give the energy chain rule for an L² trajectory whose
moving mass belongs to the native dual time-H¹ space.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

section DifferenceQuotient
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma quotient_bound (A A' : ℝ → Y) (hd : ∀ t, HasDerivAt A (A' t) t)
    {N : ℝ} (hN : 0 ≤ N) (hb : ∀ t, ‖A' t‖ ≤ N) (h t : ℝ) :
    ‖h⁻¹ • (A (t+h)-A t)‖ ≤ N := by
  by_cases hh : h = 0
  · simp [hh, hN]
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (fun r _ => (hd r).hasDerivWithinAt)
    (fun r _ => hb r) convex_univ (mem_univ t) (mem_univ (t+h))
  simp only [add_sub_cancel_left, Real.norm_eq_abs] at he
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  calc
    _ ≤ |h|⁻¹*(N*|h|) := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (abs_nonneg h))
    _ = N := by field_simp

private lemma quotient_limit (A A' : ℝ → Y) (hd : ∀ t, HasDerivAt A (A' t) t) (t : ℝ) :
    Tendsto (fun h => h⁻¹ • (A (t+h)-A t)) (𝓝[≠] 0) (𝓝 (A' t)) :=
  (hd t).tendsto_slope_zero

end DifferenceQuotient

section BilinearLimit
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma weak_quotient_bound
    (A A' : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hd : ∀ a b t, HasDerivAt (fun r => A r a b) (A' t a b) t)
    {N : ℝ} (hN : 0 ≤ N) (hb : ∀ t, ‖A' t‖ ≤ N) (h t : ℝ) :
    ‖h⁻¹ • (A (t + h) - A t)‖ ≤ N := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ hN
  intro a b
  have hpair (r : ℝ) : ‖A' r a b‖ ≤ N * ‖a‖ * ‖b‖ :=
    ((A' r).le_opNorm₂ a b).trans (by gcongr; exact hb r)
  have hh := quotient_bound (fun r => A r a b) (fun r => A' r a b) (hd a b)
    (mul_nonneg (mul_nonneg hN (norm_nonneg _)) (norm_nonneg _)) hpair h t
  simpa only [smul_apply, sub_apply] using hh

private lemma quotient_continuous (A : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hA : Continuous A) (h : ℝ) :
    Continuous (fun t => h⁻¹ • (A (t+h)-A t)) :=
  by
  have hc : Continuous (fun t : ℝ => A (t+h)-A t) :=
    (hA.comp (continuous_id.add continuous_const)).sub hA
  exact hc.const_smul (h⁻¹)

private lemma integral_quotient_diag_limit
    (A A' : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (hA : Continuous A)
    (hd : ∀ a b t, HasDerivAt (fun r => A r a b) (A' t a b) t) {N : ℝ} (hN : 0 ≤ N)
    (hb : ∀ t, ‖A' t‖ ≤ N) (U : Lp X 2 (volume : Measure ℝ)) :
    Tendsto (fun h => ∫ t, (h⁻¹ • (A (t+h)-A t)) (U t) (U t))
      (𝓝[≠] 0) (𝓝 (∫ t, A' t (U t) (U t))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => N*(‖U t‖*‖U t‖))
  · exact Eventually.of_forall fun h =>
      (integrable_bilinear_of_apply_aestronglyMeasurable _
        (fun x y => (((quotient_continuous A hA h).clm_apply continuous_const).clm_apply
          continuous_const).aestronglyMeasurable)
        (ae_of_all _ fun t => weak_quotient_bound A A' hd hN hb h t)
        (Lp.memLp U) (Lp.memLp U)).aestronglyMeasurable
  · exact Eventually.of_forall fun h => ae_of_all _ fun t => by
      calc
        _ ≤ ‖h⁻¹ • (A (t+h)-A t)‖*‖U t‖*‖U t‖ :=
          (h⁻¹ • (A (t+h)-A t)).le_opNorm₂ _ _
        _ ≤ N*(‖U t‖*‖U t‖) := by
          have he := weak_quotient_bound A A' hd hN hb h t
          calc
            _ ≤ N*‖U t‖*‖U t‖ := by gcongr
            _ = _ := mul_assoc _ _ _
  · exact ((Lp.memLp U).norm.integrable_mul (Lp.memLp U).norm).const_mul N
  · exact ae_of_all _ fun t => by
      have hh := quotient_limit (fun r => A r (U t) (U t))
        (fun r => A' r (U t) (U t)) (hd (U t) (U t)) t
      simpa only [smul_apply, sub_apply] using hh


private lemma bilinear_integrable {A : ℝ → X →L[ℝ] X →L[ℝ] ℝ}
    (hA : Continuous A) {C : ℝ} (hb : ∀ t, ‖A t‖ ≤ C)
    {f g : ℝ → X} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun t => A t (f t) (g t)) :=
  integrable_bilinear_of_apply_aestronglyMeasurable A
    (fun _x _y => ((hA.clm_apply continuous_const).clm_apply continuous_const).aestronglyMeasurable)
    (ae_of_all _ hb) hf hg

private lemma integral_quotient_cross_limit
    (A A' : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (hA : Continuous A)
    (hd : ∀ a b t, HasDerivAt (fun r => A r a b) (A' t a b) t) {N : ℝ} (hN : 0 ≤ N)
    (hb : ∀ t, ‖A' t‖ ≤ N) (U : Lp X 2 (volume : Measure ℝ)) :
    Tendsto (fun h => ∫ t, (h⁻¹ • (A (t+h)-A t)) (U t) (U (t+h)))
      (𝓝[≠] 0) (𝓝 (∫ t, A' t (U t) (U t))) := by
  let D := fun h t => h⁻¹ • (A (t+h)-A t)
  have hm h x y : AEStronglyMeasurable (fun t => D h t x y) volume :=
    (((quotient_continuous A hA h).clm_apply continuous_const).clm_apply
      continuous_const).aestronglyMeasurable
  have hbD h t : ‖D h t‖ ≤ N := weak_quotient_bound A A' hd hN hb h t
  have hlim : Tendsto (fun h => ∫ t, D h t (U t) ((Lp.translate h U-U) t))
      (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm (fun h => norm_integral_bilinear_le_lp_norm
      (D h) (hm h) hN (ae_of_all _ (hbD h)) U (Lp.translate h U-U))
    have hh := (((Lp.continuous_translate U).tendsto 0).sub_const U).norm
    simpa only [Lp.translate_zero, sub_self, norm_zero, mul_zero] using
      (hh.const_mul ‖U‖).const_mul N |>.mono_left nhdsWithin_le_nhds
  have hi := (integral_quotient_diag_limit A A' hA hd hN hb U).add hlim
  simp only [add_zero] at hi
  apply hi.congr'
  filter_upwards [] with h
  rw [← integral_add
    (bilinear_integrable (quotient_continuous A hA h) (hbD h) (Lp.memLp U) (Lp.memLp U))
    (bilinear_integrable (quotient_continuous A hA h) (hbD h)
      (Lp.memLp U) (Lp.memLp (Lp.translate h U-U)))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (Lp.translate h U) U, Lp.coeFn_translate h U] with t hs ht
  rw [hs, Pi.sub_apply, ht, map_sub]
  ring

private lemma centered_integral_identity
    (A : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (hA : Continuous A)
    (hsym : ∀ t x y, A t x y = A t y x)
    {C : ℝ} (hb : ∀ t, ‖A t‖ ≤ C)
    {f : ℝ → X} (hf : MemLp f 2 volume) (h : ℝ) :
    (∫ t, A t (f t) ((2*h)⁻¹ • (f (t+h)-f (t-h)))) =
      -(1/2 : ℝ)*(∫ t, (h⁻¹ • (A (t+h)-A t)) (f t) (f (t+h))) := by
  have hp : MemLp (fun t => f (t+h)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume h)
  have hn : MemLp (fun t => f (t-h)) 2 volume := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      hf.comp_measurePreserving (measurePreserving_add_right volume (-h))
  have hc : Continuous (fun t => A (t+h)) := hA.comp (continuous_id.add continuous_const)
  have hIp := bilinear_integrable hA hb hf hp
  have hIn := bilinear_integrable hA hb hf hn
  have hIs := bilinear_integrable hc (fun t => hb (t+h)) hf hp
  have hshift : (∫ t, A t (f t) (f (t-h))) = ∫ t, A (t+h) (f t) (f (t+h)) := by
    rw [← integral_add_right_eq_self (fun t => A t (f t) (f (t-h))) h]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by dsimp only; rw [add_sub_cancel_right, hsym]
  calc
    _ = (2*h)⁻¹*((∫ t, A t (f t) (f (t+h)))-(∫ t, A t (f t) (f (t-h)))) := by
      simp only [map_smul, smul_eq_mul, map_sub]
      rw [integral_const_mul, integral_sub hIp hIn]
    _ = -(1/2 : ℝ)*(h⁻¹*((∫ t, A (t+h) (f t) (f (t+h)))-
        (∫ t, A t (f t) (f (t+h))))) := by rw [hshift, mul_inv_rev]; ring
    _ = _ := by
      rw [← integral_sub hIs hIp, ← integral_const_mul]
      simp only [smul_apply, smul_eq_mul, sub_apply]

private lemma centered_integral_limit
    (A A' : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (hA : Continuous A)
    (hsym : ∀ t x y, A t x y = A t y x)
    (hd : ∀ a b t, HasDerivAt (fun r => A r a b) (A' t a b) t)
    {C N : ℝ} (hN : 0 ≤ N) (hbA : ∀ t, ‖A t‖ ≤ C)
    (hb : ∀ t, ‖A' t‖ ≤ N) (U : Lp X 2 (volume : Measure ℝ)) :
    Tendsto (fun h => ∫ t, A t (U t) ((2*h)⁻¹ • (U (t+h)-U (t-h))))
      (𝓝[≠] 0) (𝓝 (-(1/2 : ℝ)*(∫ t, A' t (U t) (U t)))) := by
  have hh := (integral_quotient_cross_limit A A' hA hd hN hb U).const_mul (-(1/2 : ℝ))
  exact hh.congr' (Eventually.of_forall fun h =>
    (centered_integral_identity A hA hsym hbA (Lp.memLp U) h).symm)

end BilinearLimit

section Cutoff
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ Y] in
private lemma compact_norm_bound {f : ℝ → Y} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t, ‖f t‖ ≤ N := by
  obtain ⟨N, hN⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 N, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport f
  · exact (hN t ht).trans (le_max_right _ _)
  · simp only [image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact le_max_left _ _

private lemma cutoff_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} (hT : 0 < T)
    (J R : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ) (hJ : Continuous J)
    {N : ℝ} (hN : 0 ≤ N) (hRb : ∀ t, ‖R t‖ ≤ N)
    (hd : ∀ (a b : X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r) a b)
        (R ⟨t, ht⟩ a b) (Icc 0 T) t)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) :
    let A := fun t => η t • J (projIcc 0 T hT.le t)
    let A' := fun t => deriv η t • J (projIcc 0 T hT.le t) + η t • R (projIcc 0 T hT.le t)
    Continuous A ∧ (∀ a b t, HasDerivAt (fun r => A r a b) (A' t a b) t) ∧
      ∃ C N' : ℝ, 0 ≤ N' ∧ (∀ t, ‖A t‖ ≤ C) ∧ (∀ t, ‖A' t‖ ≤ N') := by
  dsimp only
  have hAc := hη.continuous.smul (hJ.comp (continuous_projIcc (h := hT.le)))
  have hAs : HasCompactSupport (fun t => η t • J (projIcc 0 T hT.le t)) :=
    hηc.smul_right
  refine ⟨hAc, ?_, ?_⟩
  · intro a b t
    by_cases ht : t ∈ tsupport η
    · have hi := hηs ht
      have hj := (hd a b t ⟨hi.1.le, hi.2.le⟩).hasDerivAt (Icc_mem_nhds hi.1 hi.2)
      have hr := (hη.differentiable (by norm_num) t).hasDerivAt.mul hj
      simpa only [smul_apply, add_apply,
        smul_eq_mul, Pi.mul_apply, projIcc_of_mem hT.le ⟨hi.1.le, hi.2.le⟩] using! hr
    · have ha : t ∉ tsupport (fun r => η r * J (projIcc 0 T hT.le r) a b) :=
        fun hh => ht (tsupport_mul_subset_left hh)
      simpa only [deriv_of_notMem_tsupport ht, image_eq_zero_of_notMem_tsupport ht,
        zero_smul, zero_add, zero_apply, smul_apply, smul_eq_mul] using!
        (HasDerivAt.of_notMem_tsupport ha)
  · obtain ⟨C, _, hC⟩ := compact_norm_bound hAc hAs
    obtain ⟨CJ, hCJ⟩ := isCompact_univ.exists_bound_of_continuousOn hJ.continuousOn
    obtain ⟨P, hP, hPb⟩ := compact_norm_bound hη.continuous_deriv_one hηc.deriv
    obtain ⟨Q, hQ, hQb⟩ := compact_norm_bound hη.continuous hηc
    refine ⟨C, P * max CJ 0 + Q * N, by positivity, hC, fun t => ?_⟩
    calc
      _ ≤ ‖deriv η t • J (projIcc 0 T hT.le t)‖ +
          ‖η t • R (projIcc 0 T hT.le t)‖ := norm_add_le _ _
      _ = ‖deriv η t‖ * ‖J (projIcc 0 T hT.le t)‖ +
          ‖η t‖ * ‖R (projIcc 0 T hT.le t)‖ := by rw [norm_smul, norm_smul]
      _ ≤ P * max CJ 0 + Q * N := by
        apply add_le_add
        · exact mul_le_mul (hPb t) ((hCJ _ (mem_univ _)).trans (le_max_left _ _))
            (norm_nonneg _) hP
        · exact mul_le_mul (hQb t) (hRb _) (norm_nonneg _) hQ

end Cutoff

section Testing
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
    (∫ t, deriv η t*p.toFun t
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
      (∫ t, deriv η t*p.toFun t (steklovAverage h ((Icc (0 : ℝ) T).indicator U) t)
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

omit [CompleteSpace X] in
private lemma centered_integral_limit_raw
    (A A' : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (hA : Continuous A)
    (hsym : ∀ t x y, A t x y = A t y x)
    (hd : ∀ a b t, HasDerivAt (fun r => A r a b) (A' t a b) t)
    {C N : ℝ} (hN : 0 ≤ N) (hbA : ∀ t, ‖A t‖ ≤ C)
    (hb : ∀ t, ‖A' t‖ ≤ N) {f : ℝ → X} (hf : MemLp f 2 volume) :
    Tendsto (fun h => ∫ t, A t (f t) ((2*h)⁻¹ • (f (t+h)-f (t-h))))
      (𝓝[≠] 0) (𝓝 (-(1/2 : ℝ)*(∫ t, A' t (f t) (f t)))) := by
  let u := hf.toLp f
  have hu : u =ᵐ[volume] f := MemLp.coeFn_toLp hf
  have hdiag : (∫ t, A' t (u t) (u t)) = ∫ t, A' t (f t) (f t) := by
    apply integral_congr_ae
    filter_upwards [hu] with t ht
    rw [ht]
  have hh := centered_integral_limit A A' hA hsym hd hN hbA hb u
  rw [hdiag] at hh
  apply hh.congr'
  filter_upwards [] with h
  apply integral_congr_ae
  have hp := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hu
  have hn := (measurePreserving_add_right volume (-h)).quasiMeasurePreserving.ae_eq_comp hu
  filter_upwards [hu, hp, hn] with t ht ht' ht''
  dsimp only [Function.comp_def] at ht' ht''
  simp only [sub_eq_add_neg, ht, ht', ht'']

omit [CompleteSpace X] in
private lemma indicator_integral_diag {T : ℝ}
    (A : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (u : timeL2 X T) :
    (∫ t, A t (u t) (u t) ∂timeMeasure T) =
      ∫ t, A t ((Icc (0 : ℝ) T).indicator u t) ((Icc (0 : ℝ) T).indicator u t) := by
  unfold timeMeasure
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Icc (0 : ℝ) T
  · simp only [indicator_of_mem ht]
  · simp only [indicator_of_notMem ht, map_zero]

omit [CompleteSpace X] in
private lemma indicator_integral_centered {T : ℝ}
    (A : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (u : timeL2 X T) (h : ℝ) :
    (∫ t, A t (u t) ((2*h)⁻¹ • ((Icc (0 : ℝ) T).indicator u (t+h)-
      (Icc (0 : ℝ) T).indicator u (t-h))) ∂timeMeasure T) =
      ∫ t, A t ((Icc (0 : ℝ) T).indicator u t)
        ((2*h)⁻¹ • ((Icc (0 : ℝ) T).indicator u (t+h)-
          (Icc (0 : ℝ) T).indicator u (t-h))) := by
  unfold timeMeasure
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Icc (0 : ℝ) T
  · simp only [indicator_of_mem ht]
  · simp only [indicator_of_notMem ht, map_zero, zero_apply]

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

omit [CompleteSpace X] in
private lemma weighted_dual_integrable {T : ℝ} {q : ℝ → X →L[ℝ] ℝ} {u : ℝ → X}
    (hq : MemLp q 2 (timeMeasure T)) (hu : MemLp u 2 (timeMeasure T))
    {η : ℝ → ℝ} (hη : ContinuousOn η (Icc (0 : ℝ) T)) :
    Integrable (fun t => η t*q t (u t)) (timeMeasure T) := by
  exact IntegrableOn.continuousOn_mul hη (dual_integrable hq hu) isCompact_Icc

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

private lemma neg_tendsto_punctured :
    Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hh : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [neg_zero] using hh.neg
  · filter_upwards [self_mem_nhdsWithin] with h hh
    simpa only [mem_compl_iff, mem_singleton_iff, neg_eq_zero] using hh


omit [CompleteSpace X] in
private lemma difference_memLp {T : ℝ} (U : timeL2 X T) (h : ℝ) :
    MemLp (fun t => h⁻¹ • ((Icc (0 : ℝ) T).indicator U (t+h)-
      (Icc (0 : ℝ) T).indicator U t)) 2 (timeMeasure T) := by
  have hu : MemLp ((Icc (0 : ℝ) T).indicator U) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp U)
  exact ((hu.comp_measurePreserving (measurePreserving_add_right volume h)).sub hu).const_smul _
    |>.restrict _

private lemma centered_steklov_identity {T : ℝ} (hT : 0 < T)
    (p : timeH1 (X →L[ℝ] ℝ) T) (U : timeL2 X T)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hη0 : η 0 = 0) (hηT : η T = 0) (h : ℝ) :
    let f := (Icc (0 : ℝ) T).indicator U
    let I := fun h => (∫ t, deriv η t*p.toFun t (steklovAverage h f t) ∂timeMeasure T)+
      (∫ t, η t*p.deriv t (steklovAverage h f t) ∂timeMeasure T)
    (I h+I (-h))/2 + (∫ t, η t*p.toFun t ((2*h)⁻¹ • (f (t+h)-f (t-h)))
      ∂timeMeasure T) = 0 := by
  dsimp only
  have hp := cutoff_steklov_identity hT p U hη hη0 hηT h
  have hn := cutoff_steklov_identity hT p U hη hη0 hηT (-h)
  have hi h := weighted_dual_integrable
    (memLp_of_continuousOn p.continuousOn_toFun) (difference_memLp U h) hη.continuous.continuousOn
  have he : (∫ t, η t*p.toFun t ((2*h)⁻¹ • ((Icc (0 : ℝ) T).indicator U (t+h)-
        (Icc (0 : ℝ) T).indicator U (t-h))) ∂timeMeasure T) =
      ((∫ t, η t*p.toFun t (h⁻¹ • ((Icc (0 : ℝ) T).indicator U (t+h)-
        (Icc (0 : ℝ) T).indicator U t)) ∂timeMeasure T)+
      (∫ t, η t*p.toFun t ((-h)⁻¹ • ((Icc (0 : ℝ) T).indicator U (t+(-h))-
        (Icc (0 : ℝ) T).indicator U t)) ∂timeMeasure T))/2 := by
    rw [← integral_add (hi h) (hi (-h)), ← integral_div]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [map_smul, smul_eq_mul, map_sub]
    simp only [inv_neg, mul_inv_rev, sub_eq_add_neg]
    ring
  rw [he]
  linarith

omit [CompleteSpace X] in
private lemma slab_bilinear_integrable {T : ℝ} (hT : 0 ≤ T)
    (J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ) (hJ : Continuous J)
    (u v : timeL2 X T) :
    Integrable (fun t => J (projIcc 0 T hT t) (u t) (v t)) (timeMeasure T) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hJ.continuousOn
  exact integrable_bilinear_of_apply_aestronglyMeasurable _
    (fun _x _y => (((hJ.comp (continuous_projIcc (h := hT))).clm_apply continuous_const).clm_apply
      continuous_const).aestronglyMeasurable)
    (ae_of_all _ fun t => hC _ (mem_univ _)) (Lp.memLp u) (Lp.memLp v)


omit [CompleteSpace X] in
private lemma slab_weak_bilinear_integrable {T : ℝ} (hT : 0 ≤ T)
    (R : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (hR : ∀ a b, Continuous (fun t => R t a b))
    {N : ℝ} (hb : ∀ t, ‖R t‖ ≤ N) (u v : timeL2 X T) :
    Integrable (fun t => R (projIcc 0 T hT t) (u t) (v t)) (timeMeasure T) :=
  integrable_bilinear_of_apply_aestronglyMeasurable _
    (fun a b => ((hR a b).comp (continuous_projIcc (h := hT))).aestronglyMeasurable)
    (ae_of_all _ fun t => hb (projIcc 0 T hT t)) (Lp.memLp u) (Lp.memLp v)

private lemma weak_mass_identity {T : ℝ} (hT : 0 < T)
    (J R : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : ∀ a b, Continuous (fun t => R t a b))
    {N : ℝ} (hN : 0 ≤ N) (hRb : ∀ t, ‖R t‖ ≤ N)
    (hsym : ∀ t x y, J t x y = J t y x)
    (hd : ∀ (a b : X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r) a b)
        (R ⟨t, ht⟩ a b) (Icc 0 T) t)
    (U : timeL2 X T) (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T] fun t => J (projIcc 0 T hT.le t) (U t))
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) :
    (∫ t, deriv η t*J (projIcc 0 T hT.le t) (U t) (U t) ∂timeMeasure T) =
      -(∫ t, η t*(2*p.deriv t (U t)-R (projIcc 0 T hT.le t) (U t) (U t))
        ∂timeMeasure T) := by
  let pt := projIcc 0 T hT.le
  let A := fun t => η t • J (pt t)
  let A' := fun t => deriv η t • J (pt t)+η t • R (pt t)
  let f := (Icc (0 : ℝ) T).indicator U
  let P := fun h => (∫ t, deriv η t*p.toFun t (steklovAverage h f t) ∂timeMeasure T)+
    (∫ t, η t*p.deriv t (steklovAverage h f t) ∂timeMeasure T)
  have hη0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hηs ht).1.false)
  have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hηs ht).2.false)
  obtain ⟨hAc, hAd, C, N, hN, hAb, hA'b⟩ :=
    cutoff_derivative hT J R hJ hN hRb hd hη hηc hηs
  have hAsym t x y : A t x y = A t y x := by
    change η t * J (pt t) x y = η t * J (pt t) y x
    rw [hsym]
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp U)
  have hCraw := centered_integral_limit_raw A A' hAc hAsym hAd hN hAb hA'b hf
  have hC : Tendsto
      (fun h => ∫ t, η t*p.toFun t ((2*h)⁻¹ • (f (t+h)-f (t-h))) ∂timeMeasure T)
      (𝓝[≠] 0) (𝓝 (-(1/2 : ℝ)*(∫ t, A' t (U t) (U t) ∂timeMeasure T))) := by
    rw [← indicator_integral_diag A' U] at hCraw
    apply hCraw.congr'
    filter_upwards [] with h
    rw [← indicator_integral_centered A U h]
    apply integral_congr_ae
    filter_upwards [hp] with t ht
    rw [ht]
    rfl
  have hP := (weighted_p_steklov_limit p U hη.continuous_deriv_one.continuousOn).add
    (weighted_dual_steklov_limit p.deriv U hη.continuous.continuousOn)
  have hP' := hP.comp neg_tendsto_punctured
  have hall := ((hP.add hP').div_const 2).add hC
  have hzero : ((∫ t, deriv η t*p.toFun t (U t) ∂timeMeasure T)+
      (∫ t, η t*p.deriv t (U t) ∂timeMeasure T)+
      ((∫ t, deriv η t*p.toFun t (U t) ∂timeMeasure T)+
      (∫ t, η t*p.deriv t (U t) ∂timeMeasure T)))/2+
      (-(1/2 : ℝ)*(∫ t, A' t (U t) (U t) ∂timeMeasure T)) = 0 := by
    exact tendsto_nhds_unique hall (tendsto_const_nhds.congr'
      (Eventually.of_forall fun h => (centered_steklov_identity hT p U hη hη0 hηT h).symm))
  have hiJ := slab_bilinear_integrable hT.le J hJ U U
  have hiR := slab_weak_bilinear_integrable hT.le R hR hRb U U
  have hiDJ : Integrable (fun t => deriv η t*J (pt t) (U t) (U t)) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn hiJ isCompact_Icc
  have hiηR : Integrable (fun t => η t*R (pt t) (U t) (U t)) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hη.continuous.continuousOn hiR isCompact_Icc
  have hiηq := weighted_dual_integrable (Lp.memLp p.deriv) (Lp.memLp U)
    hη.continuous.continuousOn
  have hJp : (∫ t, deriv η t*p.toFun t (U t) ∂timeMeasure T) =
      ∫ t, deriv η t*J (pt t) (U t) (U t) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hp] with t ht
    rw [ht]
  have hA'eq : (∫ t, A' t (U t) (U t) ∂timeMeasure T) =
      (∫ t, deriv η t*J (pt t) (U t) (U t) ∂timeMeasure T)+
      (∫ t, η t*R (pt t) (U t) (U t) ∂timeMeasure T) := by
    simp only [A', add_apply, smul_apply, smul_eq_mul]
    exact integral_add hiDJ hiηR
  have hRate : (∫ t, η t*(2*p.deriv t (U t)-R (pt t) (U t) (U t)) ∂timeMeasure T) =
      2*(∫ t, η t*p.deriv t (U t) ∂timeMeasure T)-
      (∫ t, η t*R (pt t) (U t) (U t) ∂timeMeasure T) := by
    rw [← integral_const_mul, ← integral_sub (hiηq.const_mul 2) hiηR]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by dsimp only; ring
  rw [hJp, hA'eq] at hzero
  change _ = -(∫ t, η t*(2*p.deriv t (U t)-R (pt t) (U t) (U t)) ∂timeMeasure T)
  rw [hRate]
  linarith

end Testing


private lemma scalar_ac_of_weak {T : ℝ} (hT : 0 < T) {F Q : ℝ → ℝ}
    (hF : Integrable F (timeMeasure T)) (hQ : Integrable Q (timeMeasure T))
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      (∫ t, deriv η t*F t ∂timeMeasure T) = -(∫ t, η t*Q t ∂timeMeasure T)) :
    ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E 0 T ∧
      ContinuousOn E (Icc 0 T) ∧ E =ᵐ[timeMeasure T] F ∧
      (∀ᵐ t ∂timeMeasure T, HasDerivAt E (Q t) t) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        E t-E s = ∫ r in s..t, Q r) ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
        Integrable (fun r => deriv η r*F r+η r*Q r) (timeMeasure T) ∧
        (∫ r, deriv η r*F r+η r*Q r ∂timeMeasure T) = η T*E T-η 0*E 0) ∧
      (∀ z : ℝ → ℝ, ContinuousOn z (Icc 0 T) → z =ᵐ[timeMeasure T] F →
        EqOn z E (Icc 0 T)) := by
  have hFI : IntegrableOn F (Icc (0 : ℝ) T) := hF
  have hQI : IntegrableOn Q (Icc (0 : ℝ) T) := hQ
  obtain ⟨c, hc⟩ := weakDeriv_primitive hT (hFI.mono_set Ioo_subset_Icc_self)
    (hQI.mono_set Ioo_subset_Icc_self) (fun η hη hηc hηs => by
      simpa only [smul_eq_mul, Measure.restrict_congr_set Ioo_ae_eq_Icc, timeMeasure] using
        hw η (hη.of_le (by norm_num)) hηc hηs)
  let E := fun t => c+∫ r in (0 : ℝ)..t, Q r
  have hEq : E =ᵐ[timeMeasure T] F := by
    simpa only [Measure.restrict_congr_set Ioo_ae_eq_Icc, timeMeasure] using hc.symm
  have hint : IntervalIntegrable Q volume 0 T := by
    rw [intervalIntegrable_iff', uIcc_of_le hT.le]
    exact hQI
  have h0 : (0 : ℝ) ∈ uIcc 0 T := by simp
  have hac : AbsolutelyContinuousOnInterval E 0 T :=
    ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hint.absolutelyContinuousOnInterval_intervalIntegral h0)
  have hEc : ContinuousOn E (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using hac.continuousOn
  have hd : ∀ᵐ t ∂timeMeasure T, HasDerivAt E (Q t) t := by
    rw [timeMeasure, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht htK
    exact (ht (by simpa only [uIcc_of_le hT.le] using htK) 0 h0).const_add c
  refine ⟨E, hac, hEc, hEq, hd, ?_, ?_, ?_⟩
  · intro s hs t ht
    have hsint : IntervalIntegrable Q volume 0 s :=
      (intervalIntegrable_iff').mpr (hQI.mono_set (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hs))
    have htint : IntervalIntegrable Q volume s t :=
      (intervalIntegrable_iff').mpr (hQI.mono_set (uIcc_subset_Icc hs ht))
    dsimp only [E]
    have h := intervalIntegral.integral_add_adjacent_intervals hsint htint
    linarith
  · intro η hη
    have hiF : Integrable (fun r => deriv η r*F r) (timeMeasure T) :=
      IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn hFI isCompact_Icc
    have hiQ : Integrable (fun r => η r*Q r) (timeMeasure T) :=
      IntegrableOn.continuousOn_mul hη.continuous.continuousOn hQI isCompact_Icc
    refine ⟨hiF.add hiQ, ?_⟩
    change (∫ r in Icc (0 : ℝ) T, deriv η r*F r+η r*Q r) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
    calc
      _ = ∫ r in (0 : ℝ)..T, deriv η r*E r+η r*deriv E r := by
        apply intervalIntegral.integral_congr_ae_restrict
        have hs : uIoc (0 : ℝ) T ⊆ Icc 0 T := by
          rw [uIoc_of_le hT.le]
          exact Ioc_subset_Icc_self
        filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hEq,
          ae_mono (Measure.restrict_mono hs le_rfl) hd] with r he hr
        rw [he, hr.deriv]
      _ = _ := hη.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hac
  · intro z hz hzF
    exact Measure.eqOn_Icc_of_ae_eq volume hT.ne (hzF.trans hEq.symm) hz hEc

section Pullback
variable {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

private def pullMass (i : X →L[ℝ] L) :
    (L →L[ℝ] L →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ X L (X →L[ℝ] ℝ)).flip i).comp
    ((ContinuousLinearMap.compL ℝ L (L →L[ℝ] ℝ) (X →L[ℝ] ℝ))
      ((ContinuousLinearMap.compL ℝ X L ℝ).flip i))

private lemma pullMass_apply (i : X →L[ℝ] L) (B : L →L[ℝ] L →L[ℝ] ℝ) (x y : X) :
    pullMass i B x y = B (i x) (i y) := rfl
end Pullback

variable {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup L] [NormedSpace ℝ L]


/-- An L² trajectory with native time-H¹ moving mass has a unique scalar absolutely
continuous energy representative. No positivity or invertibility is required. -/
theorem exists_weak_moving_mass_energy
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : ∀ a b, Continuous (fun t => R t a b))
    {N : ℝ} (hN : 0 ≤ N) (hRb : ∀ t, ‖R t‖ ≤ N)
    (hsym : ∀ t x y, J t x y = J t y x)
    (hd : ∀ (a b : L) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r) a b)
        (R ⟨t, ht⟩ a b) (Icc 0 T) t)
    (U : timeL2 X T) (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T]
      (fun t => (J (projIcc 0 T hT.le t) (i (U t))).comp i)) :
  let pt := projIcc 0 T hT.le
  let Energy := fun t => J (pt t) (i (U t)) (i (U t))
  let Rate := fun t => 2*p.deriv t (U t)-R (pt t) (i (U t)) (i (U t))
  Integrable Energy (timeMeasure T) ∧ Integrable Rate (timeMeasure T) ∧
  ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E 0 T ∧
    ContinuousOn E (Icc 0 T) ∧ E =ᵐ[timeMeasure T] Energy ∧
    (∀ᵐ t ∂timeMeasure T, HasDerivAt E (Rate t) t) ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      E t-E s = ∫ r in s..t, Rate r) ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
      Integrable (fun r => deriv η r*Energy r+η r*Rate r) (timeMeasure T) ∧
      (∫ r, deriv η r*Energy r+η r*Rate r ∂timeMeasure T) = η T*E T-η 0*E 0) ∧
    (∀ z : ℝ → ℝ, ContinuousOn z (Icc 0 T) → z =ᵐ[timeMeasure T] Energy →
      EqOn z E (Icc 0 T)) := by
  dsimp only
  let B := fun t => pullMass i (J t)
  let D := fun t => pullMass i (R t)
  have hB : Continuous B := (pullMass i).continuous.comp hJ
  have hD (a b : X) : Continuous (fun t => D t a b) := hR (i a) (i b)
  have hDb (t : Icc (0 : ℝ) T) : ‖D t‖ ≤ ‖pullMass i‖ * N :=
    ((pullMass i).le_opNorm (R t)).trans
      (mul_le_mul_of_nonneg_left (hRb t) (norm_nonneg _))
  have hs t x y : B t x y = B t y x := hsym t (i x) (i y)
  have hd' a b t (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (fun r => B (projIcc 0 T hT.le r) a b)
        (D ⟨t, ht⟩ a b) (Icc 0 T) t := hd (i a) (i b) t ht
  have hp' : p.toFun =ᵐ[timeMeasure T] fun t => B (projIcc 0 T hT.le t) (U t) := hp
  have hE := slab_bilinear_integrable hT.le B hB U U
  have hQ := (dual_integrable (Lp.memLp p.deriv) (Lp.memLp U)).const_mul 2 |>.sub
    (slab_weak_bilinear_integrable hT.le D hD hDb U U)
  refine ⟨hE, hQ, ?_⟩
  exact scalar_ac_of_weak hT hE hQ
    (fun η hη hηc hηs => weak_mass_identity hT B D hB hD
      (mul_nonneg (norm_nonneg _) hN) hDb hs hd' U p hp' hη hηc hηs)

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
