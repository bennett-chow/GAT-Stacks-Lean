/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedWeakEvolution
import RicciFlow.Analysis.Sobolev.ScalarRelativeOrderIdeal
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarPositivity
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryNegativePartEnergy
import RicciFlow.Analysis.Parabolic.TimeSobolev.WeakMovingMassEnergy
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian

/-! # Ordering of actual nested scalar evolutions

The relative negative-part argument tests only in the smaller-domain form
space, including every translated difference of nonlinear tests. The ambient
mass and physical volume remain those of the original evolving metric.
-/
noncomputable section
open Set Filter MeasureTheory Function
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

private lemma negative_step_tendsto :
    Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hh : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [neg_zero] using hh.neg
  · filter_upwards [self_mem_nhdsWithin] with h hh
    simpa only [mem_compl_iff, mem_singleton_iff, neg_eq_zero] using hh

private lemma translated_square_quotient_limit
    (A A' : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (hA : Continuous A)
    (hd : ∀ a b t, HasDerivAt (fun r => A r a b) (A' t a b) t)
    {C N : ℝ} (hN : 0 ≤ N) (hbA : ∀ t, ‖A t‖ ≤ C) (hb : ∀ t, ‖A' t‖ ≤ N)
    {f : ℝ → X} (hf : MemLp f 2 volume) :
    Tendsto (fun h => h⁻¹ * (∫ t, A t (f (t + h)) (f (t + h)) - A t (f t) (f t)))
      (𝓝[≠] 0) (𝓝 (-(∫ t, A' t (f t) (f t)))) := by
  let u := hf.toLp f
  have hu : u =ᵐ[volume] f := hf.coeFn_toLp
  have he : (∫ t, A' t (u t) (u t)) = ∫ t, A' t (f t) (f t) := by
    apply integral_congr_ae
    filter_upwards [hu] with t ht
    rw [ht]
  have hh := ((integral_quotient_diag_limit A A' hA hd hN hb u).comp
    negative_step_tendsto).neg
  rw [he] at hh
  apply hh.congr'
  filter_upwards [] with h
  have hp : MemLp (fun t => f (t + h)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume h)
  have hn : Continuous (fun t => A (t + -h)) :=
    hA.comp (continuous_id.add continuous_const)
  have hi₀ := bilinear_integrable hA hbA hf hf
  have hi₁ := bilinear_integrable hA hbA hp hp
  have hi₂ := bilinear_integrable hn (fun t => hbA (t + -h)) hf hf
  have ht : (∫ t, A t (f (t + h)) (f (t + h))) =
      ∫ t, A (t + -h) (f t) (f t) := by
    calc
      _ = ∫ t, A (t + -h) (f ((t + -h) + h)) (f ((t + -h) + h)) :=
        (integral_add_right_eq_self (fun t => A t (f (t + h)) (f (t + h))) (-h)).symm
      _ = _ := by simp only [add_assoc, neg_add_cancel, add_zero]
  have huq : (∫ t, ((-h)⁻¹ • (A (t + -h) - A t)) (u t) (u t)) =
      ∫ t, ((-h)⁻¹ • (A (t + -h) - A t)) (f t) (f t) := by
    apply integral_congr_ae
    filter_upwards [hu] with t ht
    rw [ht]
  dsimp only [Function.comp_def]
  rw [huq]
  simp only [smul_apply, smul_eq_mul, sub_apply]
  rw [integral_const_mul, integral_sub hi₂ hi₀, integral_sub hi₁ hi₀, ht, inv_neg]
  ring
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

private lemma weak_identity_of_nonneg {T : ℝ} {F Q : ℝ → ℝ}
    (hF : Integrable F (timeMeasure T)) (hQ : Integrable Q (timeMeasure T))
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T → (∀ t, 0 ≤ η t) →
      (∫ t, deriv η t * F t ∂timeMeasure T) = -(∫ t, η t * Q t ∂timeMeasure T))
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) :
    (∫ t, deriv η t * F t ∂timeMeasure T) = -(∫ t, η t * Q t ∂timeMeasure T) := by
  obtain ⟨O, hO, hηO, hOT, hOc⟩ :=
    exists_open_between_and_isCompact_closure hηc isOpen_Ioo hηs
  obtain ⟨κ, hκ, hκrange, hκsupp, hκone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (1 : ℕ∞)) hO (isClosed_tsupport η) hηO
  have hκc : HasCompactSupport κ := by
    change IsCompact (closure (support κ))
    rwa [hκsupp]
  have hκs : tsupport κ ⊆ Ioo (0 : ℝ) T := by
    change closure (support κ) ⊆ _
    rwa [hκsupp]
  obtain ⟨C, hC, hCb⟩ := compact_norm_bound hη.continuous hηc
  let ξ := fun t => C * κ t
  have hξ : ContDiff ℝ 1 ξ := contDiff_const.mul hκ
  have hξc : HasCompactSupport ξ := hκc.mul_left
  have hξs : tsupport ξ ⊆ Ioo (0 : ℝ) T :=
    (tsupport_mul_subset_right (f := fun _ : ℝ => C) (g := κ)).trans hκs
  have hξpos t : 0 ≤ ξ t := mul_nonneg hC (hκrange (mem_range_self t)).1
  have hsumpos t : 0 ≤ η t + ξ t := by
    by_cases ht : t ∈ tsupport η
    · have he := (hκone t).mp ht
      have hh := hCb t
      rw [Real.norm_eq_abs] at hh
      dsimp only [ξ]
      rw [he, mul_one]
      linarith [neg_abs_le (η t)]
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_add]
      exact hξpos t
  have hsum := hw (fun t => η t + ξ t) (hη.add hξ) (hηc.add hξc)
    ((tsupport_add _ _).trans (union_subset hηs hξs)) hsumpos
  have hξw := hw ξ hξ hξc hξs hξpos
  have hiF : Integrable (fun t => deriv η t * F t) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn hF isCompact_Icc
  have hiξF : Integrable (fun t => deriv ξ t * F t) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hξ.continuous_deriv_one.continuousOn hF isCompact_Icc
  have hiQ : Integrable (fun t => η t * Q t) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hη.continuous.continuousOn hQ isCompact_Icc
  have hiξQ : Integrable (fun t => ξ t * Q t) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hξ.continuous.continuousOn hQ isCompact_Icc
  have hd t : deriv (fun t => η t + ξ t) t = deriv η t + deriv ξ t :=
    deriv_add (hη.differentiable (by norm_num) t) (hξ.differentiable (by norm_num) t)
  simp_rw [hd, add_mul] at hsum
  rw [integral_add hiF hiξF, integral_add hiQ hiξQ] at hsum
  linarith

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

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma indicator_congr_nonlinear {T : ℝ} (N : X → X) (hN : N 0 = 0)
    (U W : timeL2 X T) (hW : W =ᵐ[timeMeasure T] fun t => N (U t)) :
    (Icc (0 : ℝ) T).indicator W =ᵐ[volume]
      fun t => N ((Icc (0 : ℝ) T).indicator U t) := by
  have hw := (ae_restrict_iff' measurableSet_Icc).mp hW
  filter_upwards [hw] with t ht
  by_cases h : t ∈ Icc (0 : ℝ) T
  · simp only [indicator_of_mem h, ht h]
  · simp only [indicator_of_notMem h, hN]

private lemma one_sided_zero {f : ℝ → ℝ} {l : ℝ}
    (hf : Tendsto f (𝓝[≠] 0) (𝓝 l))
    (hp : ∀ h, 0 < h → 0 ≤ f h) (hn : ∀ h, h < 0 → f h ≤ 0) : l = 0 := by
  have hpos : Tendsto f (𝓝[>] 0) (𝓝 l) := hf.mono_left (nhdsWithin_mono _ (by
    intro x hx
    exact ne_of_gt hx))
  have hneg : Tendsto f (𝓝[<] 0) (𝓝 l) := hf.mono_left (nhdsWithin_mono _ (by
    intro x hx
    exact ne_of_lt hx))
  have hl : 0 ≤ l := ge_of_tendsto hpos (by
    filter_upwards [self_mem_nhdsWithin] with h hh using hp h hh)
  have hu : l ≤ 0 := le_of_tendsto hneg (by
    filter_upwards [self_mem_nhdsWithin] with h hh using hn h hh)
  exact le_antisymm hu hl

private lemma weak_negative_identity_nonneg {T : ℝ} (hT : 0 < T)
    (J R : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : ∀ a b, Continuous (fun t => R t a b))
    {B : ℝ} (hB : 0 ≤ B) (hRb : ∀ t, ‖R t‖ ≤ B)
    (hd : ∀ (a b : X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r) a b)
        (R ⟨t, ht⟩ a b) (Icc 0 T) t)
    (N : X → X) (hN0 : N 0 = 0)
    (hsec : ∀ t x y, -2 * J t x (N y - N x) ≤ J t (N y) (N y) - J t (N x) (N x))
    (hcross : ∀ t x, J t x (N x) = -J t (N x) (N x))
    (U W : timeL2 X T) (hW : W =ᵐ[timeMeasure T] fun t => N (U t))
    (p : timeH1 (X →L[ℝ] ℝ) T)
    (V0 : Submodule ℝ X) (hWrel : ∀ᵐ t ∂timeMeasure T, W t ∈ V0)
    (hp : ∀ᵐ t ∂timeMeasure T, ∀ z ∈ V0,
      p.toFun t z = J (projIcc 0 T hT.le t) (U t) z)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) (hηpos : ∀ t, 0 ≤ η t) :
    (∫ t, deriv η t * J (projIcc 0 T hT.le t) (W t) (W t) ∂timeMeasure T) =
      (∫ t, η t * R (projIcc 0 T hT.le t) (W t) (W t) ∂timeMeasure T) +
        2 * (∫ t, η t * p.deriv t (W t) ∂timeMeasure T) := by
  let pt := projIcc 0 T hT.le
  let A := fun t => η t • J (pt t)
  let A' := fun t => deriv η t • J (pt t) + η t • R (pt t)
  let f := (Icc (0 : ℝ) T).indicator U
  let n := (Icc (0 : ℝ) T).indicator W
  let H := fun h => ∫ t, A t (n (t + h)) (n (t + h)) - A t (n t) (n t)
  let Q := fun h => ∫ t, η t * p.toFun t (h⁻¹ • (n (t + h) - n t)) ∂timeMeasure T
  have hη0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hηs ht).1.false)
  have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hηs ht).2.false)
  obtain ⟨hAc, hAd, C, D, hD, hAb, hA'b⟩ := cutoff_derivative hT J R hJ hB hRb hd hη hηc hηs
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp U)
  have hn : MemLp n 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp W)
  have hraw := indicator_congr_nonlinear N hN0 U W hW
  have hH := translated_square_quotient_limit A A' hAc hAd hD hAb hA'b hn
  rw [← indicator_integral_diag A' W] at hH
  have hP := (weighted_p_steklov_limit p W hη.continuous_deriv_one.continuousOn).add
    (weighted_dual_steklov_limit p.deriv W hη.continuous.continuousOn)
  have hQ : Tendsto Q (𝓝[≠] 0)
      (𝓝 (-((∫ t, deriv η t * p.toFun t (W t) ∂timeMeasure T) +
        ∫ t, η t * p.deriv t (W t) ∂timeMeasure T))) := by
    apply hP.neg.congr'
    exact Eventually.of_forall fun h => by
      have he := cutoff_steklov_identity hT p W hη hη0 hηT h
      dsimp only [Q, n]
      linarith
  have hnrel : ∀ᵐ t ∂(volume : Measure ℝ), n t ∈ V0 := by
    have hh := (ae_restrict_iff' measurableSet_Icc).mp hWrel
    filter_upwards [hh] with t ht
    by_cases hmem : t ∈ Icc (0 : ℝ) T
    · simpa only [n, indicator_of_mem hmem] using ht hmem
    · simpa only [n, indicator_of_notMem hmem] using V0.zero_mem
  have hQR (h : ℝ) : Q h = h⁻¹ * (∫ t, A t (f t) (n (t + h) - n t)) := by
    have he : Q h = ∫ t, A t (f t) (h⁻¹ • (n (t + h) - n t)) := by
      unfold Q timeMeasure
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      have hpa := (ae_restrict_iff' measurableSet_Icc).mp hp
      have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hnrel
      filter_upwards [hpa, hnrel, hshift] with t hpt hn0 hnh
      by_cases ht : t ∈ Icc (0 : ℝ) T
      · have hz := hpt ht (h⁻¹ • (n (t + h) - n t))
          (V0.smul_mem _ (V0.sub_mem hnh hn0))
        simp only [indicator_of_mem ht, f, A, pt, smul_apply, smul_eq_mul]
        rw [hz]
      · simp only [indicator_of_notMem ht, f, map_zero, zero_apply]
    rw [he]
    simp only [map_smul, smul_eq_mul]
    exact integral_const_mul _ _
  have hnonneg (h : ℝ) : 0 ≤ H h + 2 * (∫ t, A t (f t) (n (t + h) - n t)) := by
    have hn' := hn.comp_measurePreserving (measurePreserving_add_right volume h)
    have hi₁ := bilinear_integrable hAc hAb hn' hn'
    have hi₀ := bilinear_integrable hAc hAb hn hn
    have hic := bilinear_integrable hAc hAb hf (hn'.sub hn)
    have he : 0 ≤ ∫ t, A t (n (t + h)) (n (t + h)) - A t (n t) (n t) +
        2 * A t (f t) (n (t + h) - n t) := by
      apply integral_nonneg_of_ae
      have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hraw
      filter_upwards [hraw, hshift] with t ht hs
      dsimp only [Function.comp_def] at hs
      change n t = N (f t) at ht
      change n (t + h) = N (f (t + h)) at hs
      rw [ht, hs]
      have hh := mul_le_mul_of_nonneg_left (hsec (pt t) (f t) (f (t + h))) (hηpos t)
      simp only [A, smul_apply, smul_eq_mul, Pi.zero_apply]
      nlinarith
    have hsplit : (∫ t, A t (n (t + h)) (n (t + h)) - A t (n t) (n t) +
        2 * A t (f t) (n (t + h) - n t)) = H h +
        ∫ t, 2 * A t (f t) (n (t + h) - n t) := integral_add (hi₁.sub hi₀) (hic.const_mul 2)
    rw [hsplit, integral_const_mul] at he
    exact he
  have hzero : -(∫ t, A' t (W t) (W t) ∂timeMeasure T) +
      2 * (-((∫ t, deriv η t * p.toFun t (W t) ∂timeMeasure T) +
        ∫ t, η t * p.deriv t (W t) ∂timeMeasure T)) = 0 := by
    apply one_sided_zero (hH.add (hQ.const_mul 2))
    · intro h hh
      rw [hQR]
      have he := mul_nonneg (inv_nonneg.mpr hh.le) (hnonneg h)
      change 0 ≤ h⁻¹ * H h + 2 * (h⁻¹ * _)
      nlinarith
    · intro h hh
      rw [hQR]
      have he := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh.le) (hnonneg h)
      change h⁻¹ * H h + 2 * (h⁻¹ * _) ≤ 0
      nlinarith
  have hiJ := slab_bilinear_integrable hT.le J hJ W W
  have hiR := slab_weak_bilinear_integrable hT.le R hR hRb W W
  have hiDJ : Integrable (fun t => deriv η t * J (pt t) (W t) (W t)) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn hiJ isCompact_Icc
  have hiηR : Integrable (fun t => η t * R (pt t) (W t) (W t)) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hη.continuous.continuousOn hiR isCompact_Icc
  have hcrossint : (∫ t, deriv η t * p.toFun t (W t) ∂timeMeasure T) =
      -(∫ t, deriv η t * J (pt t) (W t) (W t) ∂timeMeasure T) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hp, hW, hWrel] with t ht hw hr
    rw [ht (W t) hr, hw, hcross]
    ring
  have hA'int : (∫ t, A' t (W t) (W t) ∂timeMeasure T) =
      (∫ t, deriv η t * J (pt t) (W t) (W t) ∂timeMeasure T) +
      ∫ t, η t * R (pt t) (W t) (W t) ∂timeMeasure T := by
    simp only [A', add_apply, smul_apply, smul_eq_mul]
    exact integral_add hiDJ hiηR
  rw [hcrossint, hA'int] at hzero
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

section NegativeAC
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma negative_mass_ac {T : ℝ} (hT : 0 < T)
    (J R : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : ∀ a b, Continuous (fun t => R t a b))
    {B : ℝ} (hB : 0 ≤ B) (hRb : ∀ t, ‖R t‖ ≤ B)
    (hd : ∀ (a b : X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r) a b)
        (R ⟨t, ht⟩ a b) (Icc 0 T) t)
    (N : X → X) (hN0 : N 0 = 0)
    (hsec : ∀ t x y, -2 * J t x (N y - N x) ≤ J t (N y) (N y) - J t (N x) (N x))
    (hcross : ∀ t x, J t x (N x) = -J t (N x) (N x))
    (U W : timeL2 X T) (hW : W =ᵐ[timeMeasure T] fun t => N (U t))
    (p : timeH1 (X →L[ℝ] ℝ) T)
    (V0 : Submodule ℝ X) (hWrel : ∀ᵐ t ∂timeMeasure T, W t ∈ V0)
    (hp : ∀ᵐ t ∂timeMeasure T, ∀ z ∈ V0,
      p.toFun t z = J (projIcc 0 T hT.le t) (U t) z) :
    let F := fun t => J (projIcc 0 T hT.le t) (W t) (W t)
    let Q := fun t => -2 * p.deriv t (W t) - R (projIcc 0 T hT.le t) (W t) (W t)
    Integrable F (timeMeasure T) ∧ Integrable Q (timeMeasure T) ∧
    ∃ E : ℝ → ℝ, ContinuousOn E (Icc 0 T) ∧ E =ᵐ[timeMeasure T] F ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, E t - E s = ∫ r in s..t, Q r) := by
  dsimp only
  have hF := slab_bilinear_integrable hT.le J hJ W W
  have hRint := slab_weak_bilinear_integrable hT.le R hR hRb W W
  have hq := dual_integrable (Lp.memLp p.deriv) (Lp.memLp W)
  have hQ := (hq.const_mul (-2)).sub hRint
  have hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      (∫ t, deriv η t * J (projIcc 0 T hT.le t) (W t) (W t) ∂timeMeasure T) =
        -(∫ t, η t * (-2 * p.deriv t (W t) -
          R (projIcc 0 T hT.le t) (W t) (W t)) ∂timeMeasure T) := by
    apply weak_identity_of_nonneg hF hQ
    intro η hη hηc hηs hηpos
    have hh := weak_negative_identity_nonneg hT J R hJ hR hB hRb hd N hN0 hsec hcross U W hW
      p V0 hWrel hp hη hηc hηs hηpos
    have hiq := IntegrableOn.continuousOn_mul hη.continuous.continuousOn hq isCompact_Icc
    have hiR := IntegrableOn.continuousOn_mul hη.continuous.continuousOn hRint isCompact_Icc
    have he : (∫ t, η t * (-2 * p.deriv t (W t) -
          R (projIcc 0 T hT.le t) (W t) (W t)) ∂timeMeasure T) =
        -2 * (∫ t, η t * p.deriv t (W t) ∂timeMeasure T) -
          ∫ t, η t * R (projIcc 0 T hT.le t) (W t) (W t) ∂timeMeasure T := by
      calc
        _ = ∫ t, -2 * (η t * p.deriv t (W t)) -
            η t * R (projIcc 0 T hT.le t) (W t) (W t) ∂timeMeasure T := by
          apply integral_congr_ae
          exact ae_of_all _ fun t => by dsimp only; ring
        _ = _ := by
          have hs := integral_sub (μ := timeMeasure T) (hiq.const_mul (-2)) hiR
          rw [hs, integral_const_mul]
    simp only [Pi.sub_apply]
    rw [he]
    linarith
  obtain ⟨E, _, hEc, hEa, _, hFTC, _, _⟩ := scalar_ac_of_weak hT hF hQ hw
  exact ⟨hF, hQ, E, hEc, hEa, hFTC⟩
end NegativeAC

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.PDE.RicciFlow

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private lemma scalar_neg_l2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (a : TensorH1Compl q 0 0) :
    scalarH1ToL2 q (scalarH1NegPart q a) = Lp.negPart (scalarH1ToL2 q a) :=
  Lp.ext ((scalarH1NegPart_scalar q a).trans (Filter.EventuallyEq.symm (Lp.coeFn_negPart_eq_max _)))

private lemma negative_product (a : ℝ) : a * max (-a) 0 = -(max (-a) 0 * max (-a) 0) := by
  rcases le_total 0 a with h | h
  · rw [max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_left (neg_nonneg.mpr h)]
    ring

private lemma scalar_negative_mass_cross
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    scalarL2MetricFamilyMass q g hb t f (Lp.negPart f) =
      -scalarL2MetricFamilyMass q g hb t (Lp.negPart f) (Lp.negPart f) := by
  have hμ : riemannianVolumeMeasure I M (g t) ≪ riemannianVolumeMeasure I M q := by
    apply Measure.absolutelyContinuous_of_le_smul
    exact volumeMeasure_le q (g t) (zero_lt_one.trans_le (hb t t.property).1)
      (fun x v => ((hb t t.property).2 x (mem_univ x) v).2)
  rw [(scalarL2MetricFamilyMass_pair q g hb t f (Lp.negPart f)).2,
    (scalarL2MetricFamilyMass_pair q g hb t (Lp.negPart f) (Lp.negPart f)).2, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hμ.ae_eq (Lp.coeFn_negPart_eq_max f)] with x hx
  rw [hx]
  exact negative_product (f x)

private lemma negative_projection_secant (a b : ℝ) :
    -2 * a * (max (-b) 0 - max (-a) 0) ≤ (max (-b) 0)^2 - (max (-a) 0)^2 := by
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
  · rw [max_eq_left (by linarith : 0 ≤ -a), max_eq_left (by linarith : 0 ≤ -b)]
    nlinarith [sq_nonneg (b - a)]
  · rw [max_eq_left (by linarith : 0 ≤ -a), max_eq_right (by linarith : -b ≤ 0)]
    nlinarith [sq_nonneg a]
  · rw [max_eq_right (by linarith : -a ≤ 0), max_eq_left (by linarith : 0 ≤ -b)]
    nlinarith [sq_nonneg b]
  · rw [max_eq_right (by linarith : -a ≤ 0), max_eq_right (by linarith : -b ≤ 0)]
    norm_num

private lemma mass_negative_secant {Y : Type*} [MeasurableSpace Y] {μ₀ μ : Measure Y}
    (χ : Y → ℝ) (hχ : ∀ x, 0 ≤ χ x) (hμ : μ ≪ μ₀)
    (B : Lp ℝ 2 μ₀ →L[ℝ] Lp ℝ 2 μ₀ →L[ℝ] ℝ)
    (hB : ∀ f g, B f g = ∫ x, χ x * f x * g x ∂μ)
    (hi : ∀ f g : Lp ℝ 2 μ₀, Integrable (fun x => χ x * f x * g x) μ)
    (f g : Lp ℝ 2 μ₀) :
    -2 * B f (Lp.negPart g - Lp.negPart f) ≤
      B (Lp.negPart g) (Lp.negPart g) - B (Lp.negPart f) (Lp.negPart f) := by
  have hle : (∫ x, -2 * (χ x * f x * Lp.negPart g x - χ x * f x * Lp.negPart f x) ∂μ) ≤
      ∫ x, χ x * Lp.negPart g x * Lp.negPart g x -
        χ x * Lp.negPart f x * Lp.negPart f x ∂μ := by
    apply integral_mono_ae (((hi f _).sub (hi f _)).const_mul (-2)) ((hi _ _).sub (hi _ _))
    filter_upwards [hμ.ae_eq (Lp.coeFn_negPart_eq_max f),
      hμ.ae_eq (Lp.coeFn_negPart_eq_max g)] with x hf hg
    simp only [Pi.sub_apply]
    rw [hf, hg]
    have hh := mul_le_mul_of_nonneg_left (negative_projection_secant (f x) (g x)) (hχ x)
    nlinarith
  rw [integral_const_mul, integral_sub (hi f _) (hi f _), integral_sub (hi _ _) (hi _ _)] at hle
  rw [map_sub]
  simpa only [hB] using hle

private lemma scalar_mass_coercivity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    (Real.sqrt (C ^ Module.finrank ℝ E))⁻¹ * ‖f‖ ^ 2 ≤
      scalarL2MetricFamilyMass q g hb t f f := by
  have hC : 0 < C := zero_lt_one.trans_le (hb t t.property).1
  have hV : 0 < Real.sqrt (C ^ Module.finrank ℝ E) := Real.sqrt_pos.2 (pow_pos hC _)
  have hμ : riemannianVolumeMeasure I M q ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) •
        riemannianVolumeMeasure I M (g t) :=
    volumeMeasure_le (g t) q hC
      (fun x v => ((metricUniformEquivalentOn_symm (hb t t.property)).2 x (mem_univ x) v).2)
  have hf := (scalarL2MetricFamilyMass_pair q g hb t f f).1
  have hh := integral_mono_measure hμ (ae_of_all _ fun x => mul_self_nonneg (f x))
    (hf.smul_measure ENNReal.ofReal_ne_top)
  have hn : (∫ x, f x * f x ∂riemannianVolumeMeasure I M q) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    rfl
  rw [hn, integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul,
    ← (scalarL2MetricFamilyMass_pair q g hb t f f).2] at hh
  exact (inv_mul_le_iff₀ hV).2 hh

private lemma curvature_integral_lower_bound
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (φ f : Y → ℝ) (k : ℝ)
    (hi : Integrable (fun x => f x * f x) μ)
    (hr : Integrable (fun x => φ x * (f x * f x)) μ)
    (hb : ∀ x, -k ≤ φ x) :
    -k * (∫ x, f x * f x ∂μ) ≤ ∫ x, φ x * (f x * f x) ∂μ := by
  have hh := integral_mono (hi.const_mul (-k)) hr
    (fun x => mul_le_mul_of_nonneg_right (hb x) (mul_self_nonneg (f x)))
  rwa [integral_const_mul] at hh

private lemma native_scalar_rate_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let m := scalarMetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    ∀ (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 0 0),
      -KS * m t a a ≤
        ∫ x, metricScalarAt (g t) x * (j a x * j a x)
          ∂riemannianVolumeMeasure I M (g t) := by
  intro q g m j t a
  obtain ⟨_R, hRval, hsame, _hRc, _hftc, _hderiv, _L, _hL, _hbd, _hLip⟩ :=
    reversed_scalarL2_mass_variation S hS hT hKS hreg hb hSc
  have hh := curvature_integral_lower_bound (riemannianVolumeMeasure I M (g t))
    (metricScalarAt (g t)) (j a) KS
    (scalarL2MetricFamilyMass_pair q g hb t (j a) (j a)).1
    (hRval t (j a) (j a)).1
    (fun x => (abs_le.mp (hSc t t.property x)).1)
  rw [← (scalarL2MetricFamilyMass_pair q g hb t (j a) (j a)).2, hsame] at hh
  exact hh


private lemma scalar_negative_energy_cross
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a : TensorH1Compl q 0 0) :
    scalarMetricFamilyEnergy q g hb t a (scalarH1NegPart q a) =
      -scalarMetricFamilyEnergy q g hb t (scalarH1NegPart q a) (scalarH1NegPart q a) := by
  let h := g t
  let A := scalarH1MetricEquiv q h (hb t t.property)
  have hμ : riemannianVolumeMeasure I M h ≪ riemannianVolumeMeasure I M q := by
    apply Measure.absolutelyContinuous_of_le_smul
    exact volumeMeasure_le q h (zero_lt_one.trans_le (hb t t.property).1)
      (fun x v => ((hb t t.property).2 x (mem_univ x) v).2)
  have hn : A (scalarH1NegPart q a) = scalarH1NegPart h (A a) := by
    apply scalarH1ToL2_injective h
    apply Lp.ext
    filter_upwards [(scalarH1MetricEquiv_ae q h (hb t t.property) (scalarH1NegPart q a)).2,
      hμ.ae_eq (scalarH1NegPart_scalar q a), scalarH1NegPart_scalar h (A a),
      (scalarH1MetricEquiv_ae q h (hb t t.property) a).2] with x ha hb hc hd
    rw [ha, hb, hc, hd]
  change scalarMinimalEnergy h (A a) (A (scalarH1NegPart q a)) =
    -scalarMinimalEnergy h (A (scalarH1NegPart q a)) (A (scalarH1NegPart q a))
  rw [hn]
  have hz : scalarMinimalEnergy h (scalarH1PosPart h (A a)) (scalarH1NegPart h (A a)) = 0 := by
    rw [(scalarMinimalEnergy_eq_integral_globalGradient h _ _).2]
    rw [integral_congr_ae (scalarH1Parts_gradient_orthogonal h (A a))]
    simp
  calc
    _ = scalarMinimalEnergy h
        (scalarH1PosPart h (A a) - scalarH1NegPart h (A a)) (scalarH1NegPart h (A a)) :=
      congrArg (fun b => scalarMinimalEnergy h b (scalarH1NegPart h (A a)))
        (scalarH1Parts_sub h (A a))
    _ = _ := by rw [map_sub, sub_apply, hz, zero_sub]

private lemma scalar_negative_mass_secant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    -2 * scalarL2MetricFamilyMass q g hb t a (Lp.negPart b - Lp.negPart a) ≤
      scalarL2MetricFamilyMass q g hb t (Lp.negPart b) (Lp.negPart b) -
        scalarL2MetricFamilyMass q g hb t (Lp.negPart a) (Lp.negPart a) := by
  have hμ : riemannianVolumeMeasure I M (g t) ≪ riemannianVolumeMeasure I M q := by
    apply Measure.absolutelyContinuous_of_le_smul
    exact volumeMeasure_le q (g t) (zero_lt_one.trans_le (hb t t.property).1)
      (fun x v => ((hb t t.property).2 x (mem_univ x) v).2)
  exact mass_negative_secant (fun _ => 1) (fun _ => zero_le_one) hμ
    (scalarL2MetricFamilyMass q g hb t)
    (fun f k => by simpa only [one_mul] using (scalarL2MetricFamilyMass_pair q g hb t f k).2)
    (fun f k => by simpa only [one_mul] using (scalarL2MetricFamilyMass_pair q g hb t f k).1) a b


private lemma zero_of_energy_rate {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (F Q : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 T)) (hQ : Integrable Q (timeMeasure T))
    (h0 : F 0 = 0) (hpos : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ F t)
    (hrate : ∀ᵐ t ∂timeMeasure T, Q t ≤ K * F t)
    (hFTC : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, F t - F s = ∫ r in s..t, Q r) :
    ∀ t ∈ Icc (0 : ℝ) T, F t = 0 := by
  have hh := energy_and_dissipation_le_exp hT hK F (fun _ => 0) Q hF
    (integrable_zero _ _ _) hQ (ae_of_all _ fun _ => le_rfl)
    (by simpa only [mul_zero, add_zero] using hrate) (hFTC 0 ⟨le_rfl, hT.le⟩)
  intro t ht
  apply le_antisymm _ (hpos t ht)
  simpa only [intervalIntegral.integral_zero, mul_zero, add_zero, h0, zero_mul] using hh t ht

private lemma native_negative_energy_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    ∀ (U N : timeL2 (TensorH1Compl q 0 0) T)
      (p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T)
      (EN : Icc (0 : ℝ) T → ℝ) (V0 : Submodule ℝ (TensorH1Compl q 0 0)),
      (∀ᵐ t ∂ν, N t ∈ V0) →
      (∀ᵐ t ∂ν, ∀ z ∈ V0, p.toFun t z = m (pt t) (U t) z) →
      (∀ᵐ t ∂ν, ∀ z ∈ V0, p.deriv t z = -e (pt t) (U t) z) →
      (N =ᵐ[ν] fun t => scalarH1NegPart q (U t)) →
      Continuous EN → EN ⟨0, le_rfl, hT.le⟩ = 0 → (∀ t, 0 ≤ EN t) →
      ((fun t => EN (pt t)) =ᵐ[ν] fun t => m (pt t) (N t) (N t)) →
      ∀ t, EN t = 0 := by
  intro q g ν pt m e U N p EN V0 hNrel hp hd hN hEC hE0 hEp hEa
  let j := scalarH1ToL2 q
  let J := scalarL2MetricFamilyMass q g hb
  obtain ⟨R, hRv, hsame, hRc, _hftc, hderiv, L, hL, hbd, hLip⟩ :=
    reversed_scalarL2_mass_variation S hS hT hKS hreg hb hSc
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨L, zero_le_one.trans hL⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  let B := fun t : Icc (0 : ℝ) T => (J t).bilinearComp j j
  let Rb := fun t : Icc (0 : ℝ) T => (R t).bilinearComp j j
  have hB : Continuous B := by
    exact (ContinuousLinearMap.flipₗᵢ ℝ _ _ ℝ).continuous.comp
      (((ContinuousLinearMap.flipₗᵢ ℝ _ _ ℝ).continuous.comp
        (hJ.clm_comp continuous_const)).clm_comp continuous_const)
  have hRb (a b : TensorH1Compl q 0 0) : Continuous (fun t => Rb t a b) :=
    hRc.comp ((continuous_id : Continuous (fun t : Icc (0 : ℝ) T => t)).prodMk
      (continuous_const (y := (j a, j b))))
  have hRB : ∀ t, ‖Rb t‖ ≤ L * ‖j‖ ^ 2 := by
    intro t
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg (zero_le_one.trans hL) (sq_nonneg _))
    intro a b
    change |R t (j a) (j b)| ≤ _
    calc
      _ ≤ L * ‖j a‖ * ‖j b‖ := (hbd t (j a) (j b)).2.1
      _ ≤ L * (‖j‖ * ‖a‖) * (‖j‖ * ‖b‖) := by
        gcongr
        · exact j.le_opNorm a
        · exact j.le_opNorm b
      _ = _ := by ring
  have hsameB t a b : B t a b = m t a b := hsame t a b
  have hN0 : scalarH1NegPart q 0 = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa only [norm_zero] using (scalarH1Parts_norm_le q 0).2)
      (norm_nonneg _)
  have hsec t a b : -2 * B t a (scalarH1NegPart q b - scalarH1NegPart q a) ≤
      B t (scalarH1NegPart q b) (scalarH1NegPart q b) -
        B t (scalarH1NegPart q a) (scalarH1NegPart q a) := by
    simpa only [B, ContinuousLinearMap.bilinearComp_apply, j, map_sub, scalar_neg_l2] using
      scalar_negative_mass_secant q g hb t (j a) (j b)
  have hcross t a : B t a (scalarH1NegPart q a) =
      -B t (scalarH1NegPart q a) (scalarH1NegPart q a) := by
    simpa only [B, ContinuousLinearMap.bilinearComp_apply, j, scalar_neg_l2] using
      scalar_negative_mass_cross q g hb t (j a)
  have hpB : ∀ᵐ t ∂ν, ∀ z ∈ V0, p.toFun t z = B (pt t) (U t) z := by
    filter_upwards [hp] with t ht
    intro z hz
    exact (ht z hz).trans (hsameB _ _ z).symm
  obtain ⟨_hF, hQ, EE, hEEc, hEEa, hFTC⟩ := negative_mass_ac hT B Rb hB hRb
    (mul_nonneg (zero_le_one.trans hL) (sq_nonneg _)) hRB
    (fun a b t ht => hderiv (j a) (j b) t ht)
    (scalarH1NegPart q) hN0 hsec hcross U N hN p V0 hNrel hpB
  have hFEE : (fun t => EN (pt t)) =ᵐ[ν] EE := by
    filter_upwards [hEa, hEEa] with t he hf
    rw [he, hf, hsameB]
  have heq : EqOn (fun t => EN (pt t)) EE (Icc 0 T) :=
    Measure.eqOn_Icc_of_ae_eq volume hT.ne hFEE
      (hEC.comp (continuous_projIcc (h := hT.le))).continuousOn hEEc
  have hEE0 : EE 0 = 0 := by
    rw [← heq ⟨le_rfl, hT.le⟩]
    simpa only [pt, projIcc_left] using hE0
  have hEEpos t (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ EE t := by
    rw [← heq ht]
    exact hEp _
  have hrate : ∀ᵐ t ∂ν,
      -2 * p.deriv t (N t) - Rb (pt t) (N t) (N t) ≤ KS * EE t := by
    filter_upwards [hd, hN, hEEa, hNrel] with t hdt hnt het hnr
    have he := scalar_negative_energy_cross q g hb (pt t) (U t)
    rw [← hnt] at he
    change e (pt t) (U t) (N t) = -e (pt t) (N t) (N t) at he
    have hn := (scalarMetricFamilyForms_norm q g hb (pt t) (N t)).2.1
    have hr := native_scalar_rate_bound S hS hT hKS hreg hb hSc (pt t) (N t)
    rw [← (hRv (pt t) (j (N t)) (j (N t))).2] at hr
    rw [hdt (N t) hnr, he, het, hsameB]
    change -2 * - -e (pt t) (N t) (N t) - R (pt t) (j (N t)) (j (N t)) ≤
      KS * m (pt t) (N t) (N t)
    linarith
  have hz := zero_of_energy_rate hT hKS EE _ hEEc hQ hEE0 hEEpos hrate hFTC
  intro t
  have hh := (heq t.property).trans (hz t t.property)
  simpa only [pt, projIcc_of_mem hT.le t.property] using hh



private lemma scalar_neg_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : Ω → TensorH1Compl q 0 0} (hU : MemLp U 2 μ) :
    MemLp (fun t => scalarH1NegPart q (U t)) 2 μ := by
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  have hm : Measurable (scalarH1NegPart q) := by
    apply ((scalarH1ToL2 q).continuous.measurableEmbedding
      (scalarH1ToL2_injective q)).measurable_comp_iff.mp
    have he : (scalarH1ToL2 q) ∘ (scalarH1NegPart q) =
        Lp.negPart ∘ (scalarH1ToL2 q) := funext (scalar_neg_l2 q)
    rw [he]
    exact (Lp.continuous_negPart.comp (scalarH1ToL2 q).continuous).measurable
  have hms : AEStronglyMeasurable (fun t => scalarH1NegPart q (U t)) μ :=
    (hm.comp_aemeasurable hU.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  exact hU.norm.mono' hms (ae_of_all _ fun t => (scalarH1Parts_norm_le q (U t)).2)

private lemma scalar_mass_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    0 ≤ scalarL2MetricFamilyMass q g hb t f f := by
  rw [(scalarL2MetricFamilyMass_pair q g hb t f f).2]
  exact integral_nonneg (fun x => mul_self_nonneg (f x))

private lemma negative_zero {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (u : Lp ℝ 2 μ) (hu : ∀ᵐ x ∂μ, 0 ≤ u x) : Lp.negPart u = 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_negPart_eq_max u, hu, Lp.coeFn_zero ℝ 2 μ] with x hn hx hz
  rw [hn, hz]
  exact max_eq_right (neg_nonpos.mpr hx)

private lemma relative_scalar_positive_of_negative_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (p : timeH1 (TensorH1Compl (S.family.metric c) 0 0 →L[ℝ] ℝ) T)
    (v : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))))
    (V0 : Submodule ℝ (TensorH1Compl (S.family.metric c) 0 0)) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    (∀ᵐ t ∂ν, ∀ z ∈ V0, p.toFun t z = m (pt t) (U t) z) →
    (∀ᵐ t ∂ν, ∀ z ∈ V0, p.deriv t z = -e (pt t) (U t) z) →
    ((fun t => v (pt t)) =ᵐ[ν] fun t => j (U t)) →
    (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ v ⟨0, le_rfl, hT.le⟩ x) →
    (∀ᵐ t ∂ν, scalarH1NegPart q (U t) ∈ V0) →
    (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ v t x) ∧
    (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ j (U t) x) := by
  intro q g ν pt m e j hp hd hva hv0 hrel
  let J := scalarL2MetricFamilyMass q g hb
  have hNmem := scalar_neg_memLp q (Lp.memLp U)
  let N : timeL2 (TensorH1Compl q 0 0) T := hNmem.toLp (fun t => scalarH1NegPart q (U t))
  have hN : N =ᵐ[ν] (fun t => scalarH1NegPart q (U t)) := MemLp.coeFn_toLp _
  have hNnorm : ‖N‖ ≤ ‖U‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hN] with t ht
    rw [ht]
    exact (scalarH1Parts_norm_le q (U t)).2
  have hNj : ∀ᵐ t ∂ν, j (N t) = Lp.negPart (v (pt t)) := by
    filter_upwards [hN, hva] with t hn hv
    rw [hn, scalar_neg_l2, hv]
  obtain ⟨_R, _hRval, hsame, _hRc, _hFTC, _hderiv, L, hL, _hbd, hLip⟩ :=
    reversed_scalarL2_mass_variation S hS hT hKS hreg hb hSc
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨L, zero_le_one.trans hL⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  let EN := fun t : Icc (0 : ℝ) T => J t (Lp.negPart (v t)) (Lp.negPart (v t))
  have hc : Continuous EN :=
    (hJ.clm_apply (Lp.continuous_negPart.comp v.continuous)).clm_apply
      (Lp.continuous_negPart.comp v.continuous)
  have hE0 : EN ⟨0, le_rfl, hT.le⟩ = 0 := by
    dsimp only [EN]
    rw [negative_zero _ hv0, map_zero]
  have hEa : (fun t => EN (pt t)) =ᵐ[ν] (fun t => m (pt t) (N t) (N t)) := by
    filter_upwards [hNj] with t ht
    dsimp only [EN]
    rw [← ht, hsame]
  have hNrel : ∀ᵐ t ∂ν, N t ∈ V0 := by
    filter_upwards [hN, hrel] with t hn hr
    rw [hn]
    exact hr
  have hEp (t) : 0 ≤ EN t := scalar_mass_nonneg q g hb t _
  have hzero : ∀ t, EN t = 0 :=
    native_negative_energy_zero S hS hT hKS hreg hb hSc U N p EN V0 hNrel hp hd hN
      hc hE0 hEp hEa
  have hC : 0 < C := zero_lt_one.trans_le (hb 0 ⟨le_rfl, hT.le⟩).1
  have hco : 0 < (Real.sqrt (C ^ Module.finrank ℝ E))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (pow_pos hC _))
  have hneg t : Lp.negPart (v t) = 0 := by
    have hh := scalar_mass_coercivity q g hb t (Lp.negPart (v t))
    change _ ≤ EN t at hh
    rw [hzero] at hh
    have hn : ‖Lp.negPart (v t)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖Lp.negPart (v t)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hvpos (t : Icc (0 : ℝ) T) :
      ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ v t x := by
    filter_upwards [Lp.coeFn_negPart_eq_max (v t),
      Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M q)] with x hn hz
    simp only [Pi.zero_apply] at hz
    rw [hneg, hz] at hn
    have hh := le_max_left (-v t x) 0
    rw [← hn] at hh
    linarith
  have hUpos : ∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ j (U t) x := by
    filter_upwards [hva] with t ht
    rw [← ht]
    exact hvpos _
  exact ⟨hvpos, hUpos⟩


open DifferentialGeometry.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private lemma scalar_positive_of_trace
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let mass := scalarL2MetricFamilyMass q g hb
    ∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I M q))
      (W : timeL2 (TensorH1Compl q 0 0) T)
      (p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T)
      (v : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
      p.toFun =ᵐ[timeMeasure T] (fun t => m (pt t) (W t)) →
      p.deriv =ᵐ[timeMeasure T] (fun t => -e (pt t) (W t)) →
      p.initial = (innerSL ℝ u).comp j →
      (∀ t z, mass t (v t) (j z) = p.toFun t z) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ u x) →
      ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ v t x := by
  intro q g pt m e j mass u W p v hp hd hi hm hu
  obtain ⟨W', p', v', hp', hd', hi', _ha', hm', _h0', _hI', _hb',
    N, _hN, _hn, _hj, _hc, _hzero, _hnonneg, _ha, _hcross, _hz, _hNz, hpos, _hWpos⟩ :=
    exists_native_reversed_scalar_positive S hS hT hKS hreg hb hSc u hu
  have hv := native_reversed_scalar_mass_trace_unique S hS hT hKS hreg hb hSc
    W W' p p' hp hp' hd hd' (hi.trans hi'.symm) v v' v.continuous v'.continuous hm hm'
  intro t
  simpa only [congrFun hv t] using hpos t

private lemma relative_difference_dual
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {T : ℝ}
    (J : X →ₗᵢ[ℝ] Y) (p : timeH1 (Y →L[ℝ] ℝ) T) (r : timeH1 (X →L[ℝ] ℝ) T) :
    ∃ w : timeH1 (Y →L[ℝ] ℝ) T,
      (∀ y, w.initial y = p.initial (J (J.toContinuousLinearMap.adjoint y)) -
        r.initial (J.toContinuousLinearMap.adjoint y)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z, w.toFun t (J z) = p.toFun t (J z) - r.toFun t z) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ z, w.deriv t (J z) = p.deriv t (J z) - r.deriv t z) := by
  let R := J.toContinuousLinearMap.adjoint
  let A := (ContinuousLinearMap.compL ℝ Y Y ℝ).flip (J.toContinuousLinearMap.comp R)
  let B := (ContinuousLinearMap.compL ℝ Y X ℝ).flip R
  obtain ⟨a, ha0, hat, had⟩ := exists_timeH1_comp_clm A p
  obtain ⟨b, hb0, hbt, hbd⟩ := exists_timeH1_comp_clm B r
  have hj (z : X) : R (J z) = z :=
    congrArg (fun L : X →L[ℝ] X => L z) J.adjoint_comp_self
  refine ⟨a + (-1 : ℝ) • b, ?_, ?_, ?_⟩
  · intro y
    rw [timeH1.initial_add, timeH1.initial_smul, ha0, hb0]
    simp [A, B, R, sub_eq_add_neg]
  · intro t ht z
    rw [timeH1.toFun_add _ _ ht, timeH1.toFun_smul _ _ ht, hat t ht, hbt t ht]
    simp [A, B, hj, sub_eq_add_neg, add_comm]
  · have hdadd := Lp.coeFn_add a.deriv ((-1 : ℝ) • b.deriv)
    have hdsmul := Lp.coeFn_smul (-1 : ℝ) b.deriv
    filter_upwards [had, hbd, hdadd, hdsmul] with t hat hbt hadd hsmul
    intro z
    simp only [timeH1.deriv_add, timeH1.deriv_smul, hadd, Pi.add_apply, hsmul, Pi.smul_apply]
    rw [hat, hbt]
    simp [A, B, hj, sub_eq_add_neg]



private lemma relative_weak_difference
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {T : ℝ}
    (J : X →ₗᵢ[ℝ] Y) (m f : ℝ → Y →L[ℝ] Y →L[ℝ] ℝ) (V : ℝ → Y) (U : ℝ → X)
    (p : timeH1 (Y →L[ℝ] ℝ) T) (r : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T] fun t => m t (V t))
    (hr : ∀ᵐ t ∂timeMeasure T, ∀ z, r.toFun t z = m t (J (U t)) (J z))
    (hd : p.deriv =ᵐ[timeMeasure T] fun t => f t (V t))
    (hdr : ∀ᵐ t ∂timeMeasure T, ∀ z, r.deriv t z = f t (J (U t)) (J z)) :
    ∃ w : timeH1 (Y →L[ℝ] ℝ) T,
      (∀ y, w.initial y = p.initial (J (J.toContinuousLinearMap.adjoint y)) -
        r.initial (J.toContinuousLinearMap.adjoint y)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z, w.toFun t (J z) = p.toFun t (J z) - r.toFun t z) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ z, w.toFun t (J z) = m t (V t - J (U t)) (J z)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ z, w.deriv t (J z) = f t (V t - J (U t)) (J z)) := by
  obtain ⟨w, hw0, hwt, hwd⟩ := relative_difference_dual J p r
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T := ae_restrict_mem measurableSet_Icc
  refine ⟨w, hw0, hwt, ?_, ?_⟩
  · filter_upwards [hp, hr, ht] with t hpt hrt htK
    intro z
    rw [hwt t htK z, hpt, hrt z, map_sub, sub_apply]
  · filter_upwards [hd, hdr, hwd] with t hdt hdrt hwdt
    intro z
    rw [hwdt z, hdt, hdrt z, map_sub, sub_apply]

private lemma scalar_open_nonnegative (q : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ v : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)),
      (∀ᵐ x ∂riemannianVolumeMeasure I U (q.restrictOpen U), 0 ≤ v x) →
      ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarOpenL2Isometry q U v x := by
  intro v hv
  have he := scalarOpenL2Isometry_coe_of_ae q U v (fun x => max (v x) 0)
    (hv.mono fun x hx => (max_eq_left hx).symm)
  filter_upwards [he] with x hx
  rw [hx]
  by_cases hmem : x ∈ U
  · rw [show x = (↑(⟨x, hmem⟩ : U) : M) from rfl,
      Subtype.val_injective.extend_apply]
    exact le_max_right _ _
  · have hz : (Subtype.val : U → M).extend (fun x => max (v x) 0) 0 x = 0 := by
      apply Function.extend_apply'
      rintro ⟨y, rfl⟩
      exact hmem y.property
    rw [hz]

private lemma scalar_negative_difference_relative (q : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (a b : TensorH1Compl q 0 0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q a x)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q b x)
    (hr : b ∈ scalarRelativeFormDomain q (U : Set M)) :
    scalarH1NegPart q (a - b) ∈ scalarRelativeFormDomain q (U : Set M) := by
  have hn := scalarH1NegPart_scalar q (a - b)
  have hs := Lp.coeFn_sub (scalarH1ToL2 q a) (scalarH1ToL2 q b)
  rw [map_sub] at hn
  apply scalarRelativeFormDomain_order_ideal q U _ b _ _ hr
  · filter_upwards [hn] with x hx
    rw [hx]
    exact le_max_right _ _
  · filter_upwards [hn, hs, ha, hb] with x hx hsx hax hbx
    rw [hx, hsx]
    simp only [Pi.sub_apply]
    exact max_le (by linarith) hbx

private lemma scalar_relative_difference_order
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (O : TopologicalSpace.Opens M)
    (A B : ℝ → TensorH1Compl (S.family.metric c) 0 0)
    (hA : MemLp A 2 (timeMeasure T)) (hB : MemLp B 2 (timeMeasure T))
    (w : timeH1 (TensorH1Compl (S.family.metric c) 0 0 →L[ℝ] ℝ) T)
    (a b : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let R := scalarRelativeFormDomain q (O : Set M)
    (∀ᵐ t ∂ν, ∀ z ∈ R, w.toFun t z = m (pt t) (A t - B t) z) →
    (∀ᵐ t ∂ν, ∀ z ∈ R, w.deriv t z = -e (pt t) (A t - B t) z) →
    ((fun t => a (pt t)) =ᵐ[ν] fun t => j (A t)) →
    ((fun t => b (pt t)) =ᵐ[ν] fun t => j (B t)) →
    a ⟨0, le_rfl, hT.le⟩ = b ⟨0, le_rfl, hT.le⟩ →
    (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ j (A t) x) →
    (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ j (B t) x) →
    (∀ᵐ t ∂ν, B t ∈ R) →
    (∀ t, ∀ᵐ x ∂riemannianVolumeMeasure I M q, b t x ≤ a t x) := by
  intro q g ν pt m e j R hm hd ha hbtrace h0 hapos hbpos hrel
  let V : timeL2 (TensorH1Compl q 0 0) T := (hA.sub hB).toLp (fun t => A t - B t)
  have hV : V =ᵐ[ν] fun t => A t - B t := MemLp.coeFn_toLp _
  have hVm : ∀ᵐ t ∂ν, ∀ z ∈ R, w.toFun t z = m (pt t) (V t) z := by
    filter_upwards [hm, hV] with t ht hv
    simpa only [hv] using ht
  have hVd : ∀ᵐ t ∂ν, ∀ z ∈ R, w.deriv t z = -e (pt t) (V t) z := by
    filter_upwards [hd, hV] with t ht hv
    simpa only [hv] using ht
  have htr : (fun t => (a - b) (pt t)) =ᵐ[ν] fun t => j (V t) := by
    filter_upwards [ha, hbtrace, hV] with t hat hbt hv
    simp only [ContinuousMap.sub_apply, hat, hbt, hv, map_sub]
  have hinit : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ (a - b) ⟨0, le_rfl, hT.le⟩ x := by
    simp only [ContinuousMap.sub_apply, h0, sub_self]
    filter_upwards [Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M q)] with x hx
    simp only [hx, Pi.zero_apply, le_refl]
  have hnrel : ∀ᵐ t ∂ν, scalarH1NegPart q (V t) ∈ R := by
    filter_upwards [hV, hapos, hbpos, hrel] with t hv hap hbp hr
    rw [hv]
    exact scalar_negative_difference_relative q O (A t) (B t) hap hbp hr
  obtain ⟨hpos, _⟩ := relative_scalar_positive_of_negative_test S hS hT hKS hreg hb hSc
    V w (a - b) R hVm hVd htr hinit hnrel
  intro t
  filter_upwards [hpos t, Lp.coeFn_sub (a t) (b t)] with x hx he
  change 0 ≤ (a t - b t) x at hx
  rw [he] at hx
  exact sub_nonneg.mp hx

private lemma native_scalar_nested_of_evolutions
    (S : SolutionOn (I := I) (M := M) D) (_hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (_hKS : 0 ≤ KS)
    (_hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (_hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let mass := scalarL2MetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    let jU := scalarH1ToL2 qU
    let J := scalarOpenH1Isometry q U
    let L := scalarOpenL2Isometry q U
    ∀ (P : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
      ∀ (Q : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
          timeL2 (TensorH1Compl q 0 0) T),
        ∀ (PU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
            C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU))),
          ∀ (QU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
              timeL2 (TensorH1Compl qU 0 0) T),
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
                ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
                p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
                p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q u t)) ∧
                p.initial = (innerSL ℝ u).comp j ∧
                (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
                (∀ t z, mass t ((P u) t) (j z) = p.toFun t z) ∧
                (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                    mass t ((P u) t) ((P u) t) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                      ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))) →
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
                ‖QU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
                (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (QU u t)) (J z)) ∧
                (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -e (pt t) (J (QU u t)) (J z)) ∧
                (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
                (fun t => (PU u) (pt t)) =ᵐ[ν] (fun t => jU (QU u t)) ∧
                (∀ t z, mass t (L ((PU u) t)) (j (J z)) = p.toFun t z) ∧
                (PU u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (J (QU u t)) (J (QU u t))) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                  mass t (L ((PU u) t)) (L ((PU u) t)) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (QU u r)) (J (QU u r))) ≤
                    ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
                ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
                  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PU u) t x) ∧
                  (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jU (QU u t) x))) →
            (∀ u v, ∃ w : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
              (∀ᵐ t ∂ν, ∀ z,
                w.toFun t (J z) = m (pt t) (Q u t - J (QU v t)) (J z)) ∧
              (∀ᵐ t ∂ν, ∀ z,
                w.deriv t (J z) = -e (pt t) (Q u t - J (QU v t)) (J z)) ∧
              (∀ y, w.initial y =
                ⟪u - L v, j (J (J.toContinuousLinearMap.adjoint y))⟫_ℝ) ∧
              (∀ t z, mass t ((P u) t - L ((PU v) t)) (j (J z)) = w.toFun t (J z)) ∧
              (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
              (PU v) ⟨0, le_rfl, hT.le⟩ = v ∧
              (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
              (fun t => (PU v) (pt t)) =ᵐ[ν] (fun t => jU (QU v t)) ∧
              ((∀ z, ⟪u - L v, j (J z)⟫_ℝ = 0) → w.initial = 0)) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q qU g ν pt m e mass j jU J L P Q PU QU hbigAll hsmallAll
  obtain ⟨_A, _hA, hbig⟩ := hbigAll
  obtain ⟨_AU, _hAU, hsmall⟩ := hsmallAll
  intro u v
  obtain ⟨_hn, p, hp, hd, hp0, hPQ, hpTrace, hP0, _hi, _he⟩ := hbig u
  obtain ⟨_hnU, r, hr, hdr, hr0, hPQU, hrTrace, hPU0, _hiU, _heU, _hpos⟩ := hsmall v
  obtain ⟨w, hw0, hwt, hwm, hwd⟩ := relative_weak_difference J
    (fun t => m (pt t)) (fun t => -e (pt t))
    (fun t => Q u t) (fun t => QU v t) p r hp hr hd hdr
  have hinit (y) : w.initial y =
      ⟪u - L v, j (J (J.toContinuousLinearMap.adjoint y))⟫_ℝ := by
    rw [hw0, hp0, hr0, inner_sub_left]
    rfl
  refine ⟨w, hwm, hwd, hinit, ?_, hP0, hPU0, hPQ, hPQU, ?_⟩
  · intro t z
    rw [hwt t t.property z, map_sub, sub_apply, hpTrace, hrTrace]
  · intro hzero
    ext y
    rw [hinit, hzero]
    rfl

private lemma native_scalar_order_of_evolutions
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let mass := scalarL2MetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    let jU := scalarH1ToL2 qU
    let J := scalarOpenH1Isometry q U
    let L := scalarOpenL2Isometry q U
    ∀ (P : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
      ∀ (Q : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
          timeL2 (TensorH1Compl q 0 0) T),
        ∀ (PU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
            C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU))),
          ∀ (QU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
              timeL2 (TensorH1Compl qU 0 0) T),
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
                ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
                p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
                p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q u t)) ∧
                p.initial = (innerSL ℝ u).comp j ∧
                (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
                (∀ t z, mass t ((P u) t) (j z) = p.toFun t z) ∧
                (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                    mass t ((P u) t) ((P u) t) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                      ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))) →
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
                ‖QU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
                (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (QU u t)) (J z)) ∧
                (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -e (pt t) (J (QU u t)) (J z)) ∧
                (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
                (fun t => (PU u) (pt t)) =ᵐ[ν] (fun t => jU (QU u t)) ∧
                (∀ t z, mass t (L ((PU u) t)) (j (J z)) = p.toFun t z) ∧
                (PU u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (J (QU u t)) (J (QU u t))) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                  mass t (L ((PU u) t)) (L ((PU u) t)) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (QU u r)) (J (QU u r))) ≤
                    ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
                ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
                  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PU u) t x) ∧
                  (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jU (QU u t) x))) →
            ∀ v : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
              (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
              (∀ t : Icc (0 : ℝ) T,
                ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                  0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P (L v)) t x) ∧
              (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
                0 ≤ scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ∧
                scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ≤
                  scalarH1ToL2 (g (pt r))
                    (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                      (Q (L v) r)) x) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q qU g ν pt m e mass j jU J L P Q PU QU hbigAll hsmallAll
  obtain ⟨_A, _hA, hbig⟩ := hbigAll
  obtain ⟨_AU, _hAU, hsmall⟩ := hsmallAll
  intro v hv
  obtain ⟨_hn, p, hp, hd, hp0, hPQ, hpTrace, hP0, _hi, _he⟩ := hbig (L v)
  obtain ⟨_hnU, r, hr, hdr, _hr0, hPQU, _hrTrace, hPU0, _hiU, _heU, hpos⟩ := hsmall v
  obtain ⟨hPUpos, hQUpos⟩ := hpos hv
  have hLv := scalar_open_nonnegative q U v hv
  have hPpos := scalar_positive_of_trace S hS hT hKS hreg hb hSc
    (L v) (Q (L v)) p (P (L v)) hp hd hp0 hpTrace hLv
  obtain ⟨w, _hw0, _hwt, hwm, hwd⟩ := relative_weak_difference J
    (fun t => m (pt t)) (fun t => -e (pt t))
    (fun t => Q (L v) t) (fun t => QU v t) p r hp hr hd hdr
  let R := scalarRelativeFormDomain q (U : Set M)
  have hrange : ∀ z ∈ R, ∃ y, J y = z := by
    intro z hz
    change z ∈ scalarRelativeFormDomain q (U : Set M) at hz
    rw [← scalarOpenH1Isometry_range q U] at hz
    exact hz
  have hmR : ∀ᵐ t ∂ν, ∀ z ∈ R,
      w.toFun t z = m (pt t) (Q (L v) t - J (QU v t)) z := by
    filter_upwards [hwm] with t ht
    intro z hz
    obtain ⟨y, rfl⟩ := hrange z hz
    exact ht y
  have hdR : ∀ᵐ t ∂ν, ∀ z ∈ R,
      w.deriv t z = -e (pt t) (Q (L v) t - J (QU v t)) z := by
    filter_upwards [hwd] with t ht
    intro z hz
    obtain ⟨y, rfl⟩ := hrange z hz
    exact ht y
  let b : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)) :=
    ⟨fun t => L ((PU v) t), L.continuous.comp (PU v).continuous⟩
  have hbtrace : (fun t => b (pt t)) =ᵐ[ν] fun t => j (J (QU v t)) := by
    filter_upwards [hPQU] with t ht
    change L ((PU v) (pt t)) = j (J (QU v t))
    rw [ht]
    exact (scalarOpenH1Isometry_scalar q U (QU v t)).symm
  have hQpos : ∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ j (Q (L v) t) x := by
    filter_upwards [hPQ] with t ht
    rw [← ht]
    exact hPpos _
  have hBpos : ∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ j (J (QU v t)) x := by
    filter_upwards [hQUpos] with t ht
    have he : j (J (QU v t)) = L (jU (QU v t)) :=
      scalarOpenH1Isometry_scalar q U (QU v t)
    rw [he]
    exact scalar_open_nonnegative q U _ ht
  have hBrel : ∀ᵐ t ∂ν, J (QU v t) ∈ R := by
    apply ae_of_all
    intro t
    change J (QU v t) ∈ scalarRelativeFormDomain q (U : Set M)
    rw [← scalarOpenH1Isometry_range q U]
    exact ⟨QU v t, rfl⟩
  have hBmem : MemLp (fun t => J (QU v t)) 2 ν :=
    J.toContinuousLinearMap.comp_memLp (QU v)
  have hinit : (P (L v)) ⟨0, le_rfl, hT.le⟩ = b ⟨0, le_rfl, hT.le⟩ := by
    change _ = L ((PU v) ⟨0, le_rfl, hT.le⟩)
    rw [hP0, hPU0]
  have hord := scalar_relative_difference_order S hS hT hKS hreg hb hSc U
    (fun t => Q (L v) t) (fun t => J (QU v t)) (Lp.memLp _) hBmem
    w (P (L v)) b hmR hdR hPQ hbtrace hinit hQpos hBpos hBrel
  have htrace (t) : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P (L v)) t x :=
    (scalar_open_nonnegative q U _ (hPUpos t)).and (hord t)
  refine ⟨htrace, ?_⟩
  filter_upwards [hPQ, hbtrace] with t ht hbt
  have hq : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ j (J (QU v t)) x ∧ j (J (QU v t)) x ≤ j (Q (L v) t) x := by
    have hh := htrace (pt t)
    change b (pt t) = _ at hbt
    change (∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ b (pt t) x ∧ b (pt t) x ≤ (P (L v)) (pt t) x) at hh
    simpa only [ht, hbt] using hh
  have hac : riemannianVolumeMeasure I M (g (pt t)) ≪ riemannianVolumeMeasure I M q :=
    Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q (g (pt t))
      (zero_lt_one.trans_le (hb (pt t) (pt t).property).1)
      (fun x v => ((hb (pt t) (pt t).property).2 x (mem_univ x) v).2))
  filter_upwards [hac.ae_le hq,
    (scalarH1MetricEquiv_ae q (g (pt t)) (hb (pt t) (pt t).property) (J (QU v t))).2,
    (scalarH1MetricEquiv_ae q (g (pt t)) (hb (pt t) (pt t).property) (Q (L v) t)).2]
    with x hx hs hl
  simpa only [hs, hl] using hx


private lemma native_scalar_base
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let mass := scalarL2MetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    let jU := scalarH1ToL2 qU
    let J := scalarOpenH1Isometry q U
    let L := scalarOpenL2Isometry q U
    ∃ P : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      ∃ Q : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
          timeL2 (TensorH1Compl q 0 0) T,
        ∃ PU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
            C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
          ∃ QU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
              timeL2 (TensorH1Compl qU 0 0) T,
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
                ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
                p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
                p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q u t)) ∧
                p.initial = (innerSL ℝ u).comp j ∧
                (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
                (∀ t z, mass t ((P u) t) (j z) = p.toFun t z) ∧
                (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                    mass t ((P u) t) ((P u) t) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                      ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))) ∧
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
                ‖QU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
                (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (QU u t)) (J z)) ∧
                (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -e (pt t) (J (QU u t)) (J z)) ∧
                (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
                (fun t => (PU u) (pt t)) =ᵐ[ν] (fun t => jU (QU u t)) ∧
                (∀ t z, mass t (L ((PU u) t)) (j (J z)) = p.toFun t z) ∧
                (PU u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (J (QU u t)) (J (QU u t))) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                  mass t (L ((PU u) t)) (L ((PU u) t)) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (QU u r)) (J (QU u r))) ≤
                    ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
                ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
                  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PU u) t x) ∧
                  (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jU (QU u t) x))) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q qU g ν pt m e mass j jU J L
  obtain ⟨PU, QU, hsmall⟩ :=
    exists_native_relative_scalar_evolution S hS hT hKS hreg hb hSc U
  obtain ⟨P, Q, hbig⟩ :=
    exists_native_reversed_scalar_evolution S hS hT hKS hreg hb hSc
  refine ⟨P, Q, PU, QU, ?_, ?_⟩
  · apply hbig
  · apply hsmall

private lemma upgrade_native_scalar_base
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
(    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let mass := scalarL2MetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    let jU := scalarH1ToL2 qU
    let J := scalarOpenH1Isometry q U
    let L := scalarOpenL2Isometry q U
    ∃ P : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      ∃ Q : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
          timeL2 (TensorH1Compl q 0 0) T,
        ∃ PU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
            C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
          ∃ QU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
              timeL2 (TensorH1Compl qU 0 0) T,
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
                ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
                p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
                p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q u t)) ∧
                p.initial = (innerSL ℝ u).comp j ∧
                (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
                (∀ t z, mass t ((P u) t) (j z) = p.toFun t z) ∧
                (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                    mass t ((P u) t) ((P u) t) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                      ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))) ∧
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
                ‖QU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
                (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (QU u t)) (J z)) ∧
                (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -e (pt t) (J (QU u t)) (J z)) ∧
                (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
                (fun t => (PU u) (pt t)) =ᵐ[ν] (fun t => jU (QU u t)) ∧
                (∀ t z, mass t (L ((PU u) t)) (j (J z)) = p.toFun t z) ∧
                (PU u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (J (QU u t)) (J (QU u t))) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                  mass t (L ((PU u) t)) (L ((PU u) t)) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (QU u r)) (J (QU u r))) ≤
                    ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
                ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
                  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PU u) t x) ∧
                  (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jU (QU u t) x)))) →
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let mass := scalarL2MetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    let jU := scalarH1ToL2 qU
    let J := scalarOpenH1Isometry q U
    let L := scalarOpenL2Isometry q U
    ∃ P : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      ∃ Q : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
          timeL2 (TensorH1Compl q 0 0) T,
        ∃ PU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
            C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
          ∃ QU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
              timeL2 (TensorH1Compl qU 0 0) T,
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
                ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
                p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
                p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q u t)) ∧
                p.initial = (innerSL ℝ u).comp j ∧
                (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
                (∀ t z, mass t ((P u) t) (j z) = p.toFun t z) ∧
                (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                    mass t ((P u) t) ((P u) t) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                      ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))) ∧
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
                ‖QU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
                (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (QU u t)) (J z)) ∧
                (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -e (pt t) (J (QU u t)) (J z)) ∧
                (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
                (fun t => (PU u) (pt t)) =ᵐ[ν] (fun t => jU (QU u t)) ∧
                (∀ t z, mass t (L ((PU u) t)) (j (J z)) = p.toFun t z) ∧
                (PU u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (J (QU u t)) (J (QU u t))) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                  mass t (L ((PU u) t)) (L ((PU u) t)) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (QU u r)) (J (QU u r))) ≤
                    ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
                ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
                  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PU u) t x) ∧
                  (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jU (QU u t) x))) ∧
            (∀ u v, ∃ w : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
              (∀ᵐ t ∂ν, ∀ z,
                w.toFun t (J z) = m (pt t) (Q u t - J (QU v t)) (J z)) ∧
              (∀ᵐ t ∂ν, ∀ z,
                w.deriv t (J z) = -e (pt t) (Q u t - J (QU v t)) (J z)) ∧
              (∀ y, w.initial y =
                ⟪u - L v, j (J (J.toContinuousLinearMap.adjoint y))⟫_ℝ) ∧
              (∀ t z, mass t ((P u) t - L ((PU v) t)) (j (J z)) = w.toFun t (J z)) ∧
              (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
              (PU v) ⟨0, le_rfl, hT.le⟩ = v ∧
              (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
              (fun t => (PU v) (pt t)) =ᵐ[ν] (fun t => jU (QU v t)) ∧
              ((∀ z, ⟪u - L v, j (J z)⟫_ℝ = 0) → w.initial = 0)) ∧
            ∀ v : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
              (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
              (∀ t : Icc (0 : ℝ) T,
                ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                  0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P (L v)) t x) ∧
              (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
                0 ≤ scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ∧
                scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ≤
                  scalarH1ToL2 (g (pt r))
                    (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                      (Q (L v) r)) x)
 := by
  intro hbase
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q qU g ν pt m e mass j jU J L
  obtain ⟨P, Q, PU, QU, hbig, hsmall⟩ := hbase
  refine ⟨P, Q, PU, QU, hbig, hsmall, ?_, ?_⟩
  · apply native_scalar_nested_of_evolutions S hS hT hKS hreg hb hSc U P Q PU QU hbig hsmall
  · apply native_scalar_order_of_evolutions S hS hT hKS hreg hb hSc U P Q PU QU hbig hsmall

/-- The native relative scalar evolution is ordered by the ambient evolution of the
same zero-extended nonnegative source, including on the actual moving volume. -/
theorem exists_native_nested_scalar_order
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let mass := scalarL2MetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    let jU := scalarH1ToL2 qU
    let J := scalarOpenH1Isometry q U
    let L := scalarOpenL2Isometry q U
    ∃ P : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      ∃ Q : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
          timeL2 (TensorH1Compl q 0 0) T,
        ∃ PU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
            C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
          ∃ QU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
              timeL2 (TensorH1Compl qU 0 0) T,
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
                ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
                p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
                p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q u t)) ∧
                p.initial = (innerSL ℝ u).comp j ∧
                (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
                (∀ t z, mass t ((P u) t) (j z) = p.toFun t z) ∧
                (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                    mass t ((P u) t) ((P u) t) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                      ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))) ∧
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
                ‖QU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
                (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (QU u t)) (J z)) ∧
                (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -e (pt t) (J (QU u t)) (J z)) ∧
                (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
                (fun t => (PU u) (pt t)) =ᵐ[ν] (fun t => jU (QU u t)) ∧
                (∀ t z, mass t (L ((PU u) t)) (j (J z)) = p.toFun t z) ∧
                (PU u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (J (QU u t)) (J (QU u t))) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                  mass t (L ((PU u) t)) (L ((PU u) t)) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (QU u r)) (J (QU u r))) ≤
                    ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
                ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
                  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PU u) t x) ∧
                  (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jU (QU u t) x))) ∧
            (∀ u v, ∃ w : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
              (∀ᵐ t ∂ν, ∀ z,
                w.toFun t (J z) = m (pt t) (Q u t - J (QU v t)) (J z)) ∧
              (∀ᵐ t ∂ν, ∀ z,
                w.deriv t (J z) = -e (pt t) (Q u t - J (QU v t)) (J z)) ∧
              (∀ y, w.initial y =
                ⟪u - L v, j (J (J.toContinuousLinearMap.adjoint y))⟫_ℝ) ∧
              (∀ t z, mass t ((P u) t - L ((PU v) t)) (j (J z)) = w.toFun t (J z)) ∧
              (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
              (PU v) ⟨0, le_rfl, hT.le⟩ = v ∧
              (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
              (fun t => (PU v) (pt t)) =ᵐ[ν] (fun t => jU (QU v t)) ∧
              ((∀ z, ⟪u - L v, j (J z)⟫_ℝ = 0) → w.initial = 0)) ∧
            ∀ v : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
              (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
              (∀ t : Icc (0 : ℝ) T,
                ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                  0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P (L v)) t x) ∧
              (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
                0 ≤ scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ∧
                scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ≤
                  scalarH1ToL2 (g (pt r))
                    (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                      (Q (L v) r)) x)
 := by
  apply upgrade_native_scalar_base S hS hT hKS hreg hb hSc U
  apply native_scalar_base S hS hT hKS hreg hb hSc U

end DifferentialGeometry.PDE.RicciFlow
