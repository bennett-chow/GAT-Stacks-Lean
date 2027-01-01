/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryLocalEnergy
import RicciFlow.Analysis.Sobolev.ScalarH1Lattice

/-!
# Negative-part energy for the original moving-metric weak boundary problem

The native negative-part map and nonlinear moving-mass secants identify the
localized scalar energy and its original-data endpoint.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma bounded_inner_tendsto_zero
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (J : X →L[ℝ] Y) (hJ : Function.Injective J) (z : ℕ → X) (C : ℝ)
    (hC : 0 ≤ C) (hz : ∀ n, ‖z n‖ ≤ C)
    (hlim : Tendsto (fun n => J (z n)) atTop (𝓝 0)) (a : X) :
    Tendsto (fun n => ⟪z n, a⟫_ℝ) atTop (𝓝 0) := by
  have hcl : (ContinuousLinearMap.adjoint J).range.topologicalClosure = ⊤ := by
    rw [← J.orthogonal_ker, LinearMap.ker_eq_bot.mpr hJ, Submodule.bot_orthogonal_eq_top]
  have hac : a ∈ closure (Set.range (ContinuousLinearMap.adjoint J)) := by
    change a ∈ (ContinuousLinearMap.adjoint J).range.topologicalClosure
    rw [hcl]
    trivial
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp hac _ hδ
  have hp : Tendsto (fun n => ⟪z n, (ContinuousLinearMap.adjoint J) v⟫_ℝ)
      atTop (𝓝 0) := by
    simp_rw [J.adjoint_inner_right]
    simpa only [inner_zero_left] using hlim.inner (tendsto_const_nhds (x := v))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hp) (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro n hn
  rw [dist_zero_right, Real.norm_eq_abs]
  have he : ⟪z n, a⟫_ℝ = ⟪z n, a - (ContinuousLinearMap.adjoint J) v⟫_ℝ +
      ⟪z n, (ContinuousLinearMap.adjoint J) v⟫_ℝ := by rw [inner_sub_right]; ring
  have hv' : ‖a - (ContinuousLinearMap.adjoint J) v‖ < ε / (2 * (C + 1)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hv
  have ht := abs_real_inner_le_norm (z n) (a - (ContinuousLinearMap.adjoint J) v)
  have hp' := hN n hn
  rw [dist_zero_right, Real.norm_eq_abs] at hp'
  have hsmall : C * ‖a - (ContinuousLinearMap.adjoint J) v‖ < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hv' (by linarith : 0 < C + 1)
    have heq : (C + 1) * (ε / (2 * (C + 1))) = ε / 2 := by
      field_simp
    rw [heq] at hmul
    nlinarith [norm_nonneg (a - (ContinuousLinearMap.adjoint J) v)]
  rw [he]
  have hbound := mul_le_mul_of_nonneg_right (hz n)
    (norm_nonneg (a - (ContinuousLinearMap.adjoint J) v))
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma negative_product (a : ℝ) : a * max (-a) 0 = -(max (-a) 0)^2 := by
  by_cases ha : a ≤ 0
  · rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith)]
    ring

private lemma negative_square_secant (a b : ℝ) :
    -2 * (b - a) * max (-a) 0 ≤ (max (-b) 0)^2 - (max (-a) 0)^2 := by
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
  · rw [max_eq_left (by linarith : 0 ≤ -a), max_eq_left (by linarith : 0 ≤ -b)]
    nlinarith [sq_nonneg (b - a)]
  · rw [max_eq_left (by linarith : 0 ≤ -a), max_eq_right (by linarith : -b ≤ 0)]
    nlinarith
  · rw [max_eq_right (by linarith : -a ≤ 0), max_eq_left (by linarith : 0 ≤ -b)]
    nlinarith [sq_nonneg b]
  · rw [max_eq_right (by linarith : -a ≤ 0), max_eq_right (by linarith : -b ≤ 0)]
    norm_num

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

private lemma negative_fenchel (a b : ℝ) :
    -2 * a * max (-b) 0 - (max (-b) 0)^2 ≤ (max (-a) 0)^2 := by
  nlinarith [negative_square_secant b a, negative_product b]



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

private lemma quotient_continuous (A : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hA : Continuous A) (h : ℝ) :
    Continuous (fun t => h⁻¹ • (A (t+h)-A t)) :=
  by
  have hc : Continuous (fun t : ℝ => A (t+h)-A t) :=
    (hA.comp (continuous_id.add continuous_const)).sub hA
  exact hc.const_smul (h⁻¹)

private lemma integral_quotient_diag_limit
    (A A' : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (hA : Continuous A)
    (hd : ∀ t, HasDerivAt A (A' t) t) {N : ℝ} (hN : 0 ≤ N)
    (hb : ∀ t, ‖A' t‖ ≤ N) (U : Lp X 2 (volume : Measure ℝ)) :
    Tendsto (fun h => ∫ t, (h⁻¹ • (A (t+h)-A t)) (U t) (U t))
      (𝓝[≠] 0) (𝓝 (∫ t, A' t (U t) (U t))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => N*(‖U t‖*‖U t‖))
  · exact Eventually.of_forall fun h =>
      (integrable_bilinear_of_apply_aestronglyMeasurable _
        (fun x y => (((quotient_continuous A hA h).clm_apply continuous_const).clm_apply
          continuous_const).aestronglyMeasurable)
        (ae_of_all _ fun t => quotient_bound A A' hd hN hb h t)
        (Lp.memLp U) (Lp.memLp U)).aestronglyMeasurable
  · exact Eventually.of_forall fun h => ae_of_all _ fun t => by
      calc
        _ ≤ ‖h⁻¹ • (A (t+h)-A t)‖*‖U t‖*‖U t‖ :=
          (h⁻¹ • (A (t+h)-A t)).le_opNorm₂ _ _
        _ ≤ N*(‖U t‖*‖U t‖) := by
          have he := quotient_bound A A' hd hN hb h t
          calc
            _ ≤ N*‖U t‖*‖U t‖ := by gcongr
            _ = _ := mul_assoc _ _ _
  · exact ((Lp.memLp U).norm.integrable_mul (Lp.memLp U).norm).const_mul N
  · exact ae_of_all _ fun t => by
      have hev : Continuous (fun B : X →L[ℝ] X →L[ℝ] ℝ => B (U t) (U t)) :=
        (continuous_id.clm_apply continuous_const).clm_apply continuous_const
      exact hev.continuousAt.tendsto.comp (quotient_limit A A' hd t)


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
    (hd : ∀ t, HasDerivAt A (A' t) t)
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

private lemma cutoff_derivative {T : ℝ} (hT : 0 < T)
    (J R : Icc (0 : ℝ) T → Y) (hJ : Continuous J) (hR : Continuous R)
    (hd : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r)) (R ⟨t, ht⟩) (Icc 0 T) t)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) :
    let A := fun t => η t • J (projIcc 0 T hT.le t)
    let A' := fun t => deriv η t • J (projIcc 0 T hT.le t)+η t • R (projIcc 0 T hT.le t)
    Continuous A ∧ Continuous A' ∧
      (∀ t, HasDerivAt A (A' t) t) ∧
      ∃ C N : ℝ, 0 ≤ N ∧ (∀ t, ‖A t‖ ≤ C) ∧ (∀ t, ‖A' t‖ ≤ N) := by
  dsimp only
  have hAc := hη.continuous.smul (hJ.comp (continuous_projIcc (h := hT.le)))
  have hA'c := (hη.continuous_deriv_one.smul (hJ.comp (continuous_projIcc (h := hT.le)))).add
    (hη.continuous.smul (hR.comp (continuous_projIcc (h := hT.le))))
  have hAs : HasCompactSupport (fun t => η t • J (projIcc 0 T hT.le t)) :=
    hηc.smul_right
  have hA's : HasCompactSupport (fun t => deriv η t • J (projIcc 0 T hT.le t)+
      η t • R (projIcc 0 T hT.le t)) :=
    hηc.deriv.smul_right.add hηc.smul_right
  refine ⟨hAc, hA'c, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ tsupport η
    · have hi := hηs ht
      have hj := (hd t ⟨hi.1.le, hi.2.le⟩).hasDerivAt (Icc_mem_nhds hi.1 hi.2)
      have hr := (hη.differentiable (by norm_num) t).hasDerivAt.smul hj
      change HasDerivAt (fun r => η r • J (projIcc 0 T hT.le r))
        (η t • R ⟨t, ⟨hi.1.le, hi.2.le⟩⟩ + deriv η t • J (projIcc 0 T hT.le t)) t at hr
      simpa only [projIcc_of_mem hT.le ⟨hi.1.le, hi.2.le⟩, add_comm] using hr
    · have ha : t ∉ tsupport (fun t => η t • J (projIcc 0 T hT.le t)) :=
        fun hh => ht (tsupport_smul_subset_left _ _ hh)
      simpa only [deriv_of_notMem_tsupport ht, image_eq_zero_of_notMem_tsupport ht,
        zero_smul, zero_add] using (HasDerivAt.of_notMem_tsupport ha)
  · obtain ⟨C, _, hC⟩ := compact_norm_bound hAc hAs
    obtain ⟨N, hN, hNb⟩ := compact_norm_bound hA'c hA's
    exact ⟨C, N, hN, hC, hNb⟩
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
    (hJ : Continuous J) (hR : Continuous R)
    (hd : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r)) (R ⟨t, ht⟩) (Icc 0 T) t)
    (N : X → X) (hN0 : N 0 = 0)
    (hsec : ∀ t x y, -2 * J t x (N y - N x) ≤ J t (N y) (N y) - J t (N x) (N x))
    (hcross : ∀ t x, J t x (N x) = -J t (N x) (N x))
    (U W : timeL2 X T) (hW : W =ᵐ[timeMeasure T] fun t => N (U t))
    (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T] fun t => J (projIcc 0 T hT.le t) (U t))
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
  obtain ⟨hAc, _, hAd, C, D, hD, hAb, hA'b⟩ := cutoff_derivative hT J R hJ hR hd hη hηc hηs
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
  have hQR (h : ℝ) : Q h = h⁻¹ * (∫ t, A t (f t) (n (t + h) - n t)) := by
    have he : Q h = ∫ t, A t (f t) (h⁻¹ • (n (t + h) - n t)) := by
      unfold Q timeMeasure
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      have hpa := (ae_restrict_iff' measurableSet_Icc).mp hp
      filter_upwards [hpa] with t hpt
      by_cases ht : t ∈ Icc (0 : ℝ) T
      · simp only [indicator_of_mem ht, hpt ht, f, A, pt, smul_apply, smul_eq_mul]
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
  have hiR := slab_bilinear_integrable hT.le R hR W W
  have hiDJ : Integrable (fun t => deriv η t * J (pt t) (W t) (W t)) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn hiJ isCompact_Icc
  have hiηR : Integrable (fun t => η t * R (pt t) (W t) (W t)) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hη.continuous.continuousOn hiR isCompact_Icc
  have hcrossint : (∫ t, deriv η t * p.toFun t (W t) ∂timeMeasure T) =
      -(∫ t, deriv η t * J (pt t) (W t) (W t) ∂timeMeasure T) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hp, hW] with t ht hw
    rw [ht, hw, hcross]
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

private lemma continuous_nonneg_of_ae {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (ha : ∀ᵐ t ∂timeMeasure T, 0 ≤ f t) :
    ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ f t := by
  have he : f =ᵐ[timeMeasure T] fun t => max 0 (f t) := by
    filter_upwards [ha] with t ht
    exact (max_eq_right ht).symm
  have h := Measure.eqOn_Icc_of_ae_eq volume hT.ne he hf (by fun_prop)
  intro t ht
  rw [h ht]
  exact le_max_left _ _

private lemma average_tendsto {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) :
    Tendsto (fun t => t⁻¹ * ∫ s in 0..t, f s) (𝓝[>] 0) (𝓝 (f 0)) := by
  let F := fun t => f (projIcc 0 T hT.le t)
  have hF : Continuous F := hf.comp_continuous
    ((continuous_projIcc (h := hT.le)).subtype_val) (fun t => (projIcc 0 T hT.le t).property)
  have hd := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 0)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hl : Tendsto (fun t => t⁻¹ * ∫ s in 0..t, F s) (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa only [zero_add, intervalIntegral.integral_same, sub_zero, smul_eq_mul,
      F, projIcc_left] using hd.tendsto_slope_zero_right
  apply hl.congr'
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) T := by
    rw [uIcc_of_le ht.1.le] at hs
    exact ⟨hs.1, hs.2.trans ht.2.le⟩
  simp only [F, projIcc_of_mem hT.le hs']

private lemma small_time_sq_tendsto {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (hT : 0 < T) (U : timeL2 X T) :
    Tendsto (fun t => ∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hi : IntegrableOn (fun s => ‖U s‖ ^ 2) (Icc (0 : ℝ) T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hc := intervalIntegral.continuousOn_primitive_Icc hi
  have h0 := hc 0 (left_mem_Icc.mpr hT.le)
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
    apply le_inf nhdsWithin_le_nhds
    exact le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self)
  simpa using h0.tendsto.mono_left hsub

private lemma norm_integral_small {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (U : timeL2 X T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in Icc (0 : ℝ) t, ‖U s‖) ≤
      Real.sqrt t * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) := by
  have hμ : timeMeasure t ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
  have hm : MemLp (fun s => ‖U s‖) 2 (timeMeasure t) := (Lp.memLp U).norm.mono_measure hμ
  let z : timeL2 ℝ t := hm.toLp _
  have hz : z =ᵐ[timeMeasure t] fun s => ‖U s‖ := hm.coeFn_toLp
  calc
    (∫ s in Icc (0 : ℝ) t, ‖U s‖) = ∫ s in Icc (0 : ℝ) t, ‖z s‖ := by
      apply integral_congr_ae
      filter_upwards [hz] with s hs
      rw [hs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt t * ‖z‖ := integral_norm_le z
    _ = _ := by
      rw [norm_eq_sqrt_integral]
      congr 2
      apply integral_congr_ae
      filter_upwards [hz] with s hs
      rw [hs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

private lemma average_bound {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (U : timeL2 X T) {f : ℝ → ℝ} (hf : Integrable f (timeMeasure T))
    {a C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ᵐ s ∂timeMeasure T,
      f s ≤ a + C * Real.sqrt s * ‖U s‖ + D * s * ‖U s‖ ^ 2)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    t⁻¹ * (∫ s in 0..t, f s) ≤
      a + C * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) +
        D * (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) := by
  have hμ : timeMeasure t ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
  have hu : MemLp (fun s => U s) 2 (timeMeasure t) := (Lp.memLp U).mono_measure hμ
  have hn : Integrable (fun s => ‖U s‖) (timeMeasure t) := hu.norm.integrable (by norm_num)
  have hs : Integrable (fun s => ‖U s‖ ^ 2) (timeMeasure t) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hbound : (∫ s in Icc (0 : ℝ) t, f s) ≤
      ∫ s in Icc (0 : ℝ) t, a + C * Real.sqrt t * ‖U s‖ + D * t * ‖U s‖ ^ 2 := by
    apply integral_mono_ae (hf.mono_measure hμ)
      (((integrable_const a).add (hn.const_mul (C * Real.sqrt t))).add (hs.const_mul (D*t)))
    filter_upwards [ae_mono hμ hb, ae_restrict_mem measurableSet_Icc] with s hbs hst
    apply hbs.trans
    dsimp only [Pi.add_apply]
    gcongr <;> exact hst.2
  have hsplit : (∫ s in Icc (0 : ℝ) t,
      a + C * Real.sqrt t * ‖U s‖ + D * t * ‖U s‖ ^ 2) =
      t * a + C * Real.sqrt t * (∫ s in Icc (0 : ℝ) t, ‖U s‖) +
        D * t * (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) := by
    have h1 := integral_add (μ := timeMeasure t)
      ((integrable_const a).add (hn.const_mul (C * Real.sqrt t))) (hs.const_mul (D*t))
    have h2 := integral_add (μ := timeMeasure t) (integrable_const a)
      (hn.const_mul (C * Real.sqrt t))
    simp only [Pi.add_apply] at h1 h2
    change (∫ s, a + C * Real.sqrt t * ‖U s‖ + D * t * ‖U s‖ ^ 2 ∂timeMeasure t) = _
    rw [h1, h2, integral_const_mul, integral_const_mul]
    simp only [integral_const, timeMeasure, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht.1.le, smul_eq_mul]
  rw [hsplit] at hbound
  have hnorm := norm_integral_small U ⟨ht.1.le,ht.2⟩
  have hfinal : (∫ s in Icc (0 : ℝ) t, f s) ≤
      t * a + C * Real.sqrt t * (Real.sqrt t * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2)) +
        D * t * (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) := by
    apply hbound.trans
    gcongr
  rw [intervalIntegral.integral_of_le ht.1.le, setIntegral_congr_set Ioc_ae_eq_Icc]
  apply (mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr ht.1.le)).trans_eq
  have hsq := Real.mul_self_sqrt ht.1.le
  have he : C * Real.sqrt t *
      (Real.sqrt t * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2)) =
      t * (C * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2)) := by
    calc
      _ = (Real.sqrt t * Real.sqrt t) *
          (C * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2)) := by ring
      _ = _ := by rw [hsq]
  rw [he]
  field_simp [ht.1.ne']

private lemma initial_le_of_bound {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (hT : 0 < T) (U : timeL2 X T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) {a C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ᵐ s ∂timeMeasure T,
      f s ≤ a + C * Real.sqrt s * ‖U s‖ + D * s * ‖U s‖ ^ 2) : f 0 ≤ a := by
  have hH := small_time_sq_tendsto hT U
  have hr : Tendsto (fun t => a + C * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) +
      D * (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2)) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hH.sqrt)).add
      (tendsto_const_nhds.mul hH)
  apply le_of_tendsto_of_tendsto (average_tendsto hT hf) hr
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  exact average_bound U (hf.integrableOn_Icc) hC hD hb ⟨ht.1,ht.2.le⟩


private lemma moving_mass_lipschitz {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T : ℝ} (hT : 0 < T)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ) (hR : Continuous R)
    (hd : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r)) (R ⟨t, ht⟩) (Icc 0 T) t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : Icc (0 : ℝ) T,
      ‖J t-J ⟨0,le_rfl,hT.le⟩‖ ≤ B * t := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
  let C := max B 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro t
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => by simpa only [projIcc_of_mem hT.le hs] using hd s hs)
    (fun s hs => (hB (projIcc 0 T hT.le s) (mem_univ _)).trans (le_max_left B 0))
    (convex_Icc (0 : ℝ) T) (left_mem_Icc.mpr hT.le) t.property
  simpa only [projIcc_left, projIcc_of_mem hT.le t.property, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg t.property.1] using hm

private lemma negative_mass_initial
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L) (hi : DenseRange i)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : Continuous R)
    (hd : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r)) (R ⟨t, ht⟩) (Icc 0 T) t)
    (N : X → X) (m : L → L) (hm : Continuous m)
    (hcomm : ∀ x, i (N x) = m (i x)) (hN : ∀ x, ‖N x‖ ≤ ‖x‖)
    (hcross : ∀ t x, J t x (m x) = -J t (m x) (m x))
    (hfen : ∀ t x y, -2 * J t x (m y) - J t (m y) (m y) ≤ J t (m x) (m x))
    (U : timeL2 X T) (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T]
      fun t => (J (projIcc 0 T hT.le t) (i (U t))).comp i)
    (f₀ : L) (hp₀ : p.toFun 0 = (J ⟨0, le_rfl, hT.le⟩ f₀).comp i)
    (E : ℝ → ℝ) (hE : ContinuousOn E (Icc 0 T))
    (hEa : E =ᵐ[timeMeasure T]
      fun t => J (projIcc 0 T hT.le t) (i (N (U t))) (i (N (U t)))) :
    E 0 = J ⟨0, le_rfl, hT.le⟩ (m f₀) (m f₀) := by
  let J₀ := J ⟨0, le_rfl, hT.le⟩
  have hge : J₀ (m f₀) (m f₀) ≤ E 0 := by
    have hx (x : X) : 0 ≤ E 0 + 2 * J₀ f₀ (m (i x)) + J₀ (m (i x)) (m (i x)) := by
      have hc : ContinuousOn (fun t => E t + 2 * p.toFun t (N x) +
          J (projIcc 0 T hT.le t) (i (N x)) (i (N x))) (Icc 0 T) := by
        exact (hE.add (continuousOn_const.mul
          (p.continuousOn_toFun.clm_apply continuousOn_const))).add
          (((hJ.comp (continuous_projIcc (h := hT.le))).continuousOn.clm_apply
            continuousOn_const).clm_apply continuousOn_const)
      have ha : ∀ᵐ t ∂timeMeasure T, 0 ≤ E t + 2 * p.toFun t (N x) +
          J (projIcc 0 T hT.le t) (i (N x)) (i (N x)) := by
        filter_upwards [hp, hEa] with t hpt het
        rw [hpt, het]
        simp only [ContinuousLinearMap.comp_apply, hcomm]
        have hh := hfen (projIcc 0 T hT.le t) (i (U t)) (i x)
        linarith
      have hh := continuous_nonneg_of_ae hT hc ha 0 ⟨le_rfl, hT.le⟩
      simpa only [hp₀, ContinuousLinearMap.comp_apply, projIcc_left, hcomm, J₀] using hh
    have hf : 0 ≤ E 0 + 2 * J₀ f₀ (m f₀) + J₀ (m f₀) (m f₀) :=
      hi.induction_on (p := fun y => 0 ≤ E 0 + 2 * J₀ f₀ (m y) + J₀ (m y) (m y)) f₀
        (isClosed_le continuous_const (by fun_prop)) hx
    have hc := hcross ⟨0, le_rfl, hT.le⟩ f₀
    change J₀ f₀ (m f₀) = -J₀ (m f₀) (m f₀) at hc
    linarith
  apply le_antisymm ?_ hge
  obtain ⟨B, hB, hJB⟩ := moving_mass_lipschitz hT J R hR hd
  apply initial_le_of_bound hT U hE (C := 2 * ‖p.deriv‖) (D := B * ‖i‖ ^ 2)
    (mul_nonneg (by norm_num) (norm_nonneg _)) (mul_nonneg hB (sq_nonneg _))
  filter_upwards [hp, hEa, ae_restrict_mem measurableSet_Icc] with t hpt het ht
  let v := i (N (U t))
  let Jt := J (projIcc 0 T hT.le t)
  have hv : ‖v‖ ≤ ‖i‖ * ‖U t‖ := (i.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _))
  have hpu : p.toFun t (N (U t)) = -E t := by
    rw [hpt, het]
    simp only [ContinuousLinearMap.comp_apply, hcomm, hcross]
  have hpz : p.toFun 0 (N (U t)) = J₀ f₀ v := by rw [hp₀]; rfl
  have hpest : p.toFun 0 (N (U t)) - p.toFun t (N (U t)) ≤
      ‖p.deriv‖ * Real.sqrt t * ‖U t‖ := by
    calc
      _ ≤ ‖(p.toFun 0 - p.toFun t) (N (U t))‖ := le_abs_self _
      _ ≤ ‖p.toFun 0 - p.toFun t‖ * ‖N (U t)‖ := (p.toFun 0 - p.toFun t).le_opNorm _
      _ ≤ (Real.sqrt t * ‖p.deriv‖) * ‖U t‖ := by
        gcongr
        · rw [norm_sub_rev]
          simpa only [sub_zero, abs_of_nonneg ht.1] using p.toFun_sub_le ⟨le_rfl, hT.le⟩ ht
        · exact hN _
      _ = _ := by ring
  have hJest : J₀ v v - Jt v v ≤ (B * ‖i‖ ^ 2) * t * ‖U t‖ ^ 2 := by
    have hnorm : ‖J₀ - Jt‖ ≤ B * t := by
      rw [norm_sub_rev]
      simpa only [projIcc_of_mem hT.le ht, Jt, J₀] using hJB ⟨t, ht⟩
    calc
      _ ≤ ‖(J₀ - Jt) v v‖ := le_abs_self _
      _ ≤ ‖(J₀ - Jt) v‖ * ‖v‖ := ((J₀ - Jt) v).le_opNorm _
      _ ≤ (‖J₀ - Jt‖ * ‖v‖) * ‖v‖ := by gcongr; exact (J₀ - Jt).le_opNorm _
      _ ≤ (B * t * (‖i‖ * ‖U t‖)) * (‖i‖ * ‖U t‖) := by
        have hb : 0 ≤ B * t := mul_nonneg hB ht.1
        gcongr
      _ = _ := by ring
  have hfen' : -2 * J₀ f₀ v - J₀ v v ≤ J₀ (m f₀) (m f₀) := by
    simpa only [← hcomm] using hfen ⟨0, le_rfl, hT.le⟩ f₀ (i (U t))
  have het' : E t = Jt v v := het
  rw [hpu, hpz] at hpest
  change E t ≤ J₀ (m f₀) (m f₀) + _ + _
  nlinarith

section NonlinearAC
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma negative_mass_ac {T : ℝ} (hT : 0 < T)
    (J R : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : Continuous R)
    (hd : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r)) (R ⟨t, ht⟩) (Icc 0 T) t)
    (N : X → X) (hN0 : N 0 = 0)
    (hsec : ∀ t x y, -2 * J t x (N y - N x) ≤ J t (N y) (N y) - J t (N x) (N x))
    (hcross : ∀ t x, J t x (N x) = -J t (N x) (N x))
    (U W : timeL2 X T) (hW : W =ᵐ[timeMeasure T] fun t => N (U t))
    (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T] fun t => J (projIcc 0 T hT.le t) (U t)) :
    let F := fun t => J (projIcc 0 T hT.le t) (W t) (W t)
    let Q := fun t => -2 * p.deriv t (W t) - R (projIcc 0 T hT.le t) (W t) (W t)
    ∃ E : ℝ → ℝ, ContinuousOn E (Icc 0 T) ∧ E =ᵐ[timeMeasure T] F ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, E t - E s = ∫ r in s..t, Q r) := by
  dsimp only
  have hF := slab_bilinear_integrable hT.le J hJ W W
  have hRint := slab_bilinear_integrable hT.le R hR W W
  have hq := dual_integrable (Lp.memLp p.deriv) (Lp.memLp W)
  have hQ := (hq.const_mul (-2)).sub hRint
  have hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      (∫ t, deriv η t * J (projIcc 0 T hT.le t) (W t) (W t) ∂timeMeasure T) =
        -(∫ t, η t * (-2 * p.deriv t (W t) -
          R (projIcc 0 T hT.le t) (W t) (W t)) ∂timeMeasure T) := by
    apply weak_identity_of_nonneg hF hQ
    intro η hη hηc hηs hηpos
    have hh := weak_negative_identity_nonneg hT J R hJ hR hd N hN0 hsec hcross U W hW
      p hp hη hηc hηs hηpos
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
  exact ⟨E, hEc, hEa, hFTC⟩
end NonlinearAC

private lemma shift_preserving (lo hi : ℝ) :
    MeasurePreserving (fun s : ℝ => lo + s) (timeMeasure (hi - lo))
      (volume.restrict (Icc lo hi)) := by
  have h := (measurePreserving_add_right volume lo).restrict_image_emb
    (Homeomorph.addRight lo).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (hi - lo))
  simpa only [timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel, add_comm lo] using h

private lemma unshift_preserving (lo hi : ℝ) :
    MeasurePreserving (fun s : ℝ => s - lo) (volume.restrict (Icc lo hi))
      (timeMeasure (hi - lo)) := by
  have h := (measurePreserving_add_right volume (-lo)).restrict_image_emb
    (Homeomorph.addRight (-lo)).isClosedEmbedding.measurableEmbedding (Icc lo hi)
  rw [image_add_const_Icc] at h
  simpa only [timeMeasure, add_neg_cancel, sub_eq_add_neg] using h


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

section Shift
variable {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

private lemma shifted_negative_primitive {a b : ℝ} (hab : a < b) (i : X →L[ℝ] L) (hi : DenseRange i)
    (J R : Icc a b → L →L[ℝ] L →L[ℝ] ℝ) (hJ : Continuous J) (hR : Continuous R)
    (hd : ∀ t (ht : t ∈ Icc a b),
      HasDerivWithinAt (fun r => J (projIcc a b hab.le r)) (R ⟨t, ht⟩) (Icc a b) t)
    (N : X → X) (m : L → L) (hNc : Continuous N) (hm : Continuous m)
    (hN0 : N 0 = 0) (hN : ∀ x, ‖N x‖ ≤ ‖x‖) (hcomm : ∀ x, i (N x) = m (i x))
    (hsec : ∀ t x y, -2 * J t x (m y - m x) ≤ J t (m y) (m y) - J t (m x) (m x))
    (hcross : ∀ t x, J t x (m x) = -J t (m x) (m x))
    (hfen : ∀ t x y, -2 * J t x (m y) - J t (m y) (m y) ≤ J t (m x) (m x))
    (V : Lp X 2 (volume.restrict (Icc a b))) (q : ℝ → X →L[ℝ] ℝ)
    (w : timeH1 (X →L[ℝ] ℝ) (b - a))
    (hp : w.toFun =ᵐ[timeMeasure (b - a)]
      fun t => (J (projIcc a b hab.le (a + t)) (i (V (a + t)))).comp i)
    (hq : w.deriv =ᵐ[timeMeasure (b - a)] fun t => q (a + t))
    (f₀ : L) (hw₀ : w.toFun 0 = (J ⟨a, le_rfl, hab.le⟩ f₀).comp i) :
    let pt := projIcc a b hab.le
    let E := fun t => J (pt t) (i (N (V t))) (i (N (V t)))
    let Q := fun t => -2 * q t (N (V t)) - R (pt t) (i (N (V t))) (i (N (V t)))
    E =ᵐ[volume.restrict (Icc a b)]
      fun t => J ⟨a, le_rfl, hab.le⟩ (m f₀) (m f₀)+∫ r in a..t, Q r := by
  dsimp only
  let τ := b - a
  have hτ : 0 < τ := sub_pos.mpr hab
  let pt := projIcc a b hab.le
  let J₀ := fun t : Icc (0 : ℝ) τ => J (pt (a + t))
  let R₀ := fun t : Icc (0 : ℝ) τ => R (pt (a + t))
  let U := ((Lp.memLp V).comp_measurePreserving (shift_preserving a b)).toLp
    (fun t => V (a + t))
  have hU : U =ᵐ[timeMeasure τ] fun t => V (a + t) := MemLp.coeFn_toLp _
  have hJ₀ : Continuous J₀ := hJ.comp (continuous_projIcc.comp
    (continuous_const.add continuous_subtype_val))
  have hR₀ : Continuous R₀ := hR.comp (continuous_projIcc.comp
    (continuous_const.add continuous_subtype_val))
  have hd₀ t (ht : t ∈ Icc (0 : ℝ) τ) :
      HasDerivWithinAt (fun r => J₀ (projIcc 0 τ hτ.le r)) (R₀ ⟨t, ht⟩) (Icc 0 τ) t := by
    have hat : a + t ∈ Icc a b := ⟨by linarith [ht.1], by dsimp [τ] at ht; linarith [ht.2]⟩
    have hmap : MapsTo (fun r => a + r) (Icc (0 : ℝ) τ) (Icc a b) := by
      intro r hr
      exact ⟨by linarith [hr.1], by dsimp [τ] at hr; linarith [hr.2]⟩
    have hh := (hd (a + t) hat).scomp t ((hasDerivAt_id t).const_add a).hasDerivWithinAt hmap
    simp only [one_smul] at hh
    have hh' : HasDerivWithinAt (fun r => J (pt (a + r))) (R₀ ⟨t, ht⟩) (Icc 0 τ) t := by
      simpa only [R₀, pt, projIcc_of_mem hab.le hat, Function.comp_def] using hh
    apply hh'.congr_of_mem
    · intro r hr
      simp only [J₀, projIcc_of_mem hτ.le hr]
    · exact ht
  have hp₀ : w.toFun =ᵐ[timeMeasure τ]
      fun t => (J₀ (projIcc 0 τ hτ.le t) (i (U t))).comp i := by
    filter_upwards [hp, hU, ae_restrict_mem measurableSet_Icc] with t hpt hut ht
    rw [hpt, hut]
    simp only [J₀, projIcc_of_mem hτ.le ht, pt]
  have hMem : MemLp (fun t => N (U t)) 2 (timeMeasure τ) := by
    apply (Lp.memLp U).norm.mono' (hNc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U))
    exact ae_of_all _ fun t => hN _
  let W := hMem.toLp (fun t => N (U t))
  have hW : W =ᵐ[timeMeasure τ] fun t => N (U t) := hMem.coeFn_toLp
  let JX := fun t => pullMass i (J₀ t)
  let RX := fun t => pullMass i (R₀ t)
  have hdX t (ht : t ∈ Icc (0 : ℝ) τ) :
      HasDerivWithinAt (fun r => JX (projIcc 0 τ hτ.le r)) (RX ⟨t, ht⟩) (Icc 0 τ) t :=
    (pullMass i).hasFDerivAt.comp_hasDerivWithinAt t (hd₀ t ht)
  have hsX t x y : -2 * JX t x (N y - N x) ≤ JX t (N y) (N y) - JX t (N x) (N x) := by
    simpa only [JX, pullMass_apply, map_sub, hcomm] using hsec (pt (a + t)) (i x) (i y)
  have hcX t x : JX t x (N x) = -JX t (N x) (N x) := by
    simpa only [JX, J₀, pullMass_apply, hcomm] using hcross (pt (a + t)) (i x)
  obtain ⟨E, hEc, hE, hftc⟩ := negative_mass_ac hτ JX RX
    ((pullMass i).continuous.comp hJ₀) ((pullMass i).continuous.comp hR₀) hdX
    N hN0 hsX hcX U W hW w hp₀
  have hEN : E =ᵐ[timeMeasure τ]
      fun t => J₀ (projIcc 0 τ hτ.le t) (i (N (U t))) (i (N (U t))) := by
    filter_upwards [hE, hW] with t het hwt
    rw [het, hwt]
    rfl
  let Q := fun t => -2 * q t (N (V t)) - R (pt t) (i (N (V t))) (i (N (V t)))
  have hRate : (fun t => -2 * w.deriv t (W t) - R₀ (projIcc 0 τ hτ.le t) (i (W t)) (i (W t)))
      =ᵐ[timeMeasure τ] fun t => Q (a + t) := by
    filter_upwards [hq, hU, hW, ae_restrict_mem measurableSet_Icc] with t hqt hut hwt ht
    rw [hwt, hqt, hut]
    simp only [Q, R₀, projIcc_of_mem hτ.le ht]
  have hE' : E =ᵐ[timeMeasure τ]
      fun t => J (pt (a + t)) (i (N (V (a + t)))) (i (N (V (a + t)))) := by
    filter_upwards [hEN, hU, ae_restrict_mem measurableSet_Icc] with t het hut ht
    rw [het, hut]
    simp only [J₀, projIcc_of_mem hτ.le ht, pt]
  have hw₀' : w.toFun 0 = (J₀ ⟨0,le_rfl,hτ.le⟩ f₀).comp i := by
    simpa only [J₀, pt, add_zero, projIcc_left] using hw₀
  have hInitial := negative_mass_initial hτ i hi J₀ R₀ hJ₀ hR₀ hd₀
    N m hm hcomm hN (fun t x => hcross _ x) (fun t x y => hfen _ x y)
    U w hp₀ f₀ hw₀' E hEc hEN
  have he0 : E 0 = J ⟨a, le_rfl, hab.le⟩ (m f₀) (m f₀) := by
    simpa only [J₀, pt, add_zero, projIcc_left] using hInitial
  have hh := (unshift_preserving a b).quasiMeasurePreserving.ae_eq_comp hE'
  filter_upwards [hh, ae_restrict_mem measurableSet_Icc] with t het ht
  have ht' : t - a ∈ Icc (0 : ℝ) τ := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  have he := hftc 0 ⟨le_rfl, hτ.le⟩ (t - a) ht'
  have hint : (∫ r in (0 : ℝ)..(t - a),
      -2 * w.deriv r (W r) - R₀ (projIcc 0 τ hτ.le r) (i (W r)) (i (W r))) = ∫ r in a..t, Q r := by
    calc
      _ = ∫ r in (0 : ℝ)..(t - a), Q (a + r) := by
        apply intervalIntegral.integral_congr_ae_restrict
        exact ae_mono (Measure.restrict_mono
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hτ.le⟩ ht')) le_rfl) hRate
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left]
        simp only [add_zero, add_sub_cancel]
  change E (t - a) - E 0 = (∫ r in (0 : ℝ)..(t - a),
    -2 * w.deriv r (W r) - R₀ (projIcc 0 τ hτ.le r) (i (W r)) (i (W r))) at he
  rw [hint] at he
  dsimp only [Function.comp_def] at het
  simp only [add_sub_cancel] at het
  rw [← het]
  change E (t - a) = J ⟨a, le_rfl, hab.le⟩ (m f₀) (m f₀)+∫ r in a..t, Q r
  linarith
end Shift

section ScalarMass
variable {Y : Type*} [MeasurableSpace Y] {μ₀ μ : Measure Y}

private lemma mass_negative_cross (χ : Y → ℝ) (hμ : μ ≪ μ₀)
    (B : Lp ℝ 2 μ₀ →L[ℝ] Lp ℝ 2 μ₀ →L[ℝ] ℝ)
    (hB : ∀ f g, B f g = ∫ x, χ x * f x * g x ∂μ) (f : Lp ℝ 2 μ₀) :
    B f (Lp.negPart f) = -B (Lp.negPart f) (Lp.negPart f) := by
  rw [hB, hB, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hμ.ae_eq (Lp.coeFn_negPart_eq_max f)] with x hx
  rw [hx]
  have he := negative_product (f x)
  calc
    _ = χ x * (f x * max (-f x) 0) := by ring
    _ = _ := by rw [he]; ring

private lemma mass_negative_secant (χ : Y → ℝ) (hχ : ∀ x, 0 ≤ χ x) (hμ : μ ≪ μ₀)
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

private lemma mass_negative_fenchel (χ : Y → ℝ) (hχ : ∀ x, 0 ≤ χ x) (hμ : μ ≪ μ₀)
    (B : Lp ℝ 2 μ₀ →L[ℝ] Lp ℝ 2 μ₀ →L[ℝ] ℝ)
    (hB : ∀ f g, B f g = ∫ x, χ x * f x * g x ∂μ)
    (hi : ∀ f g : Lp ℝ 2 μ₀, Integrable (fun x => χ x * f x * g x) μ)
    (f g : Lp ℝ 2 μ₀) :
    -2 * B f (Lp.negPart g) - B (Lp.negPart g) (Lp.negPart g) ≤
      B (Lp.negPart f) (Lp.negPart f) := by
  have hle : (∫ x, -2 * (χ x * f x * Lp.negPart g x) -
      χ x * Lp.negPart g x * Lp.negPart g x ∂μ) ≤
      ∫ x, χ x * Lp.negPart f x * Lp.negPart f x ∂μ := by
    apply integral_mono_ae (((hi f _).const_mul (-2)).sub (hi _ _)) (hi _ _)
    filter_upwards [hμ.ae_eq (Lp.coeFn_negPart_eq_max f),
      hμ.ae_eq (Lp.coeFn_negPart_eq_max g)] with x hf hg
    simp only [Pi.sub_apply]
    rw [hf, hg]
    have hh := mul_le_mul_of_nonneg_left (negative_fenchel (f x) (g x)) (hχ x)
    nlinarith
  rw [integral_sub ((hi f _).const_mul (-2)) (hi _ _), integral_const_mul] at hle
  simpa only [hB] using hle
end ScalarMass

private lemma primitive_regular {a b : ℝ} (hab : a < b) {Q : ℝ → ℝ}
    (hQ : Integrable Q (volume.restrict (Icc a b))) (c : ℝ) :
    let F := fun t => c+∫ r in a..t, Q r
    AbsolutelyContinuousOnInterval F a b ∧ ContinuousOn F (Icc a b) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (Q t) t) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, F t - F s = ∫ r in s..t, Q r) ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
      Integrable (fun r => deriv η r * F r + η r * Q r) (volume.restrict (Icc a b)) ∧
      (∫ r in Icc a b, deriv η r * F r + η r * Q r) = η b * F b - η a * F a) := by
  dsimp only
  let F := fun t => c+∫ r in a..t, Q r
  have hint : IntervalIntegrable Q volume a b := by
    rw [intervalIntegrable_iff', uIcc_of_le hab.le]
    exact hQ
  have ha : a ∈ uIcc a b := by simp
  have hac : AbsolutelyContinuousOnInterval F a b :=
    ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hint.absolutelyContinuousOnInterval_intervalIntegral ha)
  have hFc : ContinuousOn F (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hac.continuousOn
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (Q t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht htK
    exact (ht (by simpa only [uIcc_of_le hab.le] using htK) a ha).const_add c
  refine ⟨hac, hFc, hd, ?_, ?_⟩
  · intro s hs t ht
    have hsint : IntervalIntegrable Q volume a s :=
      (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hQ (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ hs))
    have htint : IntervalIntegrable Q volume s t :=
      (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hQ (uIcc_subset_Icc hs ht))
    have h := intervalIntegral.integral_add_adjacent_intervals hsint htint
    linarith
  · intro η hη
    refine ⟨(IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn
      hFc.integrableOn_Icc isCompact_Icc).add
      (IntegrableOn.continuousOn_mul hη.continuous.continuousOn hQ isCompact_Icc), ?_⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    calc
      _ = ∫ r in a..b, deriv η r * F r + η r * deriv F r := by
        apply intervalIntegral.integral_congr_ae_restrict
        have hs : uIoc a b ⊆ Icc a b := by
          rw [uIoc_of_le hab.le]
          exact Ioc_subset_Icc_self
        filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hd] with r hr
        rw [hr.deriv]
      _ = _ := hη.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hac

private lemma time_bilinear_integrable {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a b : ℝ} (hab : a ≤ b) (B : Icc a b → Y →L[ℝ] Z →L[ℝ] ℝ)
    (hc : ∀ y z, Continuous (fun t => B t y z)) {N : ℝ} (hb : ∀ t, ‖B t‖ ≤ N)
    {f : ℝ → Y} (hf : MemLp f 2 (volume.restrict (Icc a b)))
    {v : ℝ → Z} (hv : MemLp v 2 (volume.restrict (Icc a b))) :
    Integrable (fun r => B (projIcc a b hab r) (f r) (v r))
      (volume.restrict (Icc a b)) := by
  apply integrable_bilinear_of_apply_aestronglyMeasurable _ _ (ae_of_all _ fun r => hb _) hf hv
  intro y z
  exact ((hc y z).comp continuous_projIcc).aestronglyMeasurable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

private lemma negative_inner (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    ⟪a, scalarH1NegPart g a⟫_ℝ = -‖scalarH1NegPart g a‖ ^ 2 := by
  calc
    _ = ⟪scalarH1PosPart g a - scalarH1NegPart g a, scalarH1NegPart g a⟫_ℝ :=
      congrArg (fun b => ⟪b, scalarH1NegPart g a⟫_ℝ) (scalarH1Parts_sub g a)
    _ = _ := by rw [inner_sub_left, scalarH1Parts_inner, real_inner_self_eq_norm_sq]; ring

private lemma negative_scalar_bound (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    ‖scalarH1ToL2 g (scalarH1NegPart g a) - scalarH1ToL2 g (scalarH1NegPart g b)‖ ≤
      ‖scalarH1ToL2 g a - scalarH1ToL2 g b‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (scalarH1ToL2 g (scalarH1NegPart g a))
      (scalarH1ToL2 g (scalarH1NegPart g b)),
    Lp.coeFn_sub (scalarH1ToL2 g a) (scalarH1ToL2 g b),
    scalarH1NegPart_scalar g a, scalarH1NegPart_scalar g b] with x hN hJ ha hb
  rw [hN, hJ]
  simp only [Pi.sub_apply]
  rw [ha, hb, Real.norm_eq_abs, Real.norm_eq_abs]
  simpa only [neg_sub_neg, abs_sub_comm] using
    abs_max_sub_max_le_abs (-scalarH1ToL2 g a x) (-scalarH1ToL2 g b x) 0

private lemma negative_tendsto (g : SmoothRiemannianMetric I M)
    (s : ℕ → TensorH1Compl g 0 0) (a : TensorH1Compl g 0 0)
    (h : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun n => scalarH1NegPart g (s n)) atTop (𝓝 (scalarH1NegPart g a)) := by
  let N := scalarH1NegPart g
  let j := scalarH1ToL2 g
  have hj : Tendsto (fun n => j (s n) - j a) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (j.continuous.continuousAt.tendsto.comp h).sub_const (j a)
  have hNj : Tendsto (fun n => j (N (s n)) - j (N a)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => negative_scalar_bound g (s n) a)
      (by simpa using hj.norm)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto s h).exists_norm_le
  have hCpos : 0 ≤ C := (norm_nonneg (s 0)).trans (hC _ (mem_range_self 0))
  have hN n : ‖N (s n)‖ ≤ C := (scalarH1Parts_norm_le g (s n)).2.trans
    (hC _ (mem_range_self n))
  have hz n : ‖N (s n) - N a‖ ≤ C + ‖N a‖ :=
    (norm_sub_le _ _).trans (add_le_add (hN n) le_rfl)
  have hw (b : TensorH1Compl g 0 0) :
      Tendsto (fun n => ⟪N (s n) - N a, b⟫_ℝ) atTop (𝓝 0) := by
    apply bounded_inner_tendsto_zero j (scalarH1ToL2_injective g)
      (fun n => N (s n) - N a) (C + ‖N a‖) (add_nonneg hCpos (norm_nonneg _)) hz
    simpa only [map_sub] using hNj
  have herr : Tendsto (fun n => ⟪s n - a, N (s n)⟫_ℝ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun n => abs_nonneg _) (fun n =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hN n) (norm_nonneg _)))
    simpa only [sub_self, norm_zero, zero_mul] using ((h.sub_const a).norm.mul_const C)
  have hsq : Tendsto (fun n => ‖N (s n) - N a‖ ^ 2) atTop (𝓝 0) := by
    have he n : ‖N (s n) - N a‖ ^ 2 =
        -⟪s n - a, N (s n)⟫_ℝ - ⟪N (s n) - N a, a⟫_ℝ -
          2 * ⟪N (s n) - N a, N a⟫_ℝ := by
      rw [norm_sub_sq_real]
      simp only [inner_sub_left, real_inner_self_eq_norm_sq]
      have h1 := negative_inner g (s n)
      have h2 := negative_inner g a
      change ⟪s n, N (s n)⟫_ℝ = -‖N (s n)‖ ^ 2 at h1
      change ⟪a, N a⟫_ℝ = -‖N a‖ ^ 2 at h2
      nlinarith [real_inner_comm a (N (s n)), real_inner_comm a (N a)]
    simp_rw [he]
    simpa only [neg_zero, sub_zero, mul_zero] using
      (herr.neg.sub (hw a)).sub ((hw (N a)).const_mul 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt

private lemma negative_continuous (g : SmoothRiemannianMetric I M) :
    Continuous (scalarH1NegPart g) := by
  rw [continuous_iff_seqContinuous]
  intro s a h
  exact negative_tendsto g s a h

private lemma negative_memLp (g : SmoothRiemannianMetric I M) {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {V : α → TensorH1Compl g 0 0}
    (hV : MemLp V 2 μ) : MemLp (fun t => scalarH1NegPart g (V t)) 2 μ := by
  apply hV.norm.mono' ((negative_continuous g).comp_aestronglyMeasurable hV.aestronglyMeasurable)
  exact ae_of_all _ fun t => (scalarH1Parts_norm_le g (V t)).2

private lemma energy_bound (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {a b C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (t : Icc a b) :
    ‖scalarMetricFamilyEnergy g₀ g hb t‖ ≤ |Real.sqrt (C ^ Module.finrank ℝ E) * C| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  intro v
  exact ((scalarMetricFamilyForms_bound g₀ g hb t u v).2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      (norm_nonneg _))


/-- The negative part of the original moving-metric weak solution has a localized
absolutely continuous energy with its original-data lower endpoint. -/
theorem scalarWeakBoundaryNegativePartEnergy
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let e := scalarMetricFamilyEnergy g₀ g hb
  let χ := fun x => ρ x ^ 2
  ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ ha : ∀ x, |χ x| ≤ A,
    ∃ hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ χ x) (gradFun g₀ χ x)) ≤ B,
    let Lχ := scalarH1Mul g₀ χ (hρ.pow 2) A B hA hB ha hgrad
    ∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν),
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
            -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)) →
      let N := fun r => scalarH1NegPart g₀ (V r)
      let Energy := fun r => ∫ x, χ x * (max (-scalarH1ToL2 g₀ (V r) x) 0)^2 ∂μ r
      let Load := fun r => ∫ x, F r x * χ x * max (-scalarH1ToL2 g₀ (V r) x) 0 ∂μ r
      let Grad := fun r => e (pt r) (V r) (Lχ (N r))
      let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * χ x *
        (max (-scalarH1ToL2 g₀ (V r) x) 0)^2 ∂μ r
      let Rate := fun r => -2 * Load r + 2 * Grad r - Curv r
      let Initial := ∫ x, χ x * (max (-f₀ x) 0)^2 ∂riemannianVolumeMeasure I M (g lo)
      MemLp N 2 ν ∧
      (∀ r : ℝ,
        (fun x => scalarH1ToL2 g₀ (N r) x) =ᵐ[μ₀]
          (fun x => max (-scalarH1ToL2 g₀ (V r) x) 0) ∧
        (fun x => scalarH1ToL2 g₀ (N r) x) =ᵐ[μ r]
          (fun x => max (-scalarH1ToL2 g₀ (V r) x) 0) ∧
        ‖N r‖ ≤ ‖V r‖) ∧
      Integrable (fun x => χ x * (max (-f₀ x) 0)^2)
        (riemannianVolumeMeasure I M (g lo)) ∧
      (∀ r : ℝ,
        Integrable (fun x => χ x * (max (-scalarH1ToL2 g₀ (V r) x) 0)^2) (μ r) ∧
        Integrable (fun x => F r x * χ x * max (-scalarH1ToL2 g₀ (V r) x) 0) (μ r) ∧
        Integrable (fun x => metricScalarAt (g (pt r)) x * χ x *
          (max (-scalarH1ToL2 g₀ (V r) x) 0)^2) (μ r) ∧
        Integrable (fun x => (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
          (scalarGlobalGradient (g (pt r)) (T (pt r) (Lχ (N r))) x)) (μ r) ∧
        Grad r = ∫ x, (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
          (scalarGlobalGradient (g (pt r)) (T (pt r) (Lχ (N r))) x) ∂μ r) ∧
      Integrable Energy ν ∧ Integrable Load ν ∧ Integrable Grad ν ∧
      Integrable Curv ν ∧ Integrable Rate ν ∧
      ∃ Z : ℝ → ℝ, AbsolutelyContinuousOnInterval Z lo hi ∧
        ContinuousOn Z K ∧ Z =ᵐ[ν] Energy ∧ Z lo = Initial ∧
        (∀ t ∈ K, 0 ≤ Z t) ∧
        (∀ᵐ r ∂ν, HasDerivAt Z (Rate r) r) ∧
        (∀ s ∈ K, ∀ t ∈ K, Z t - Z s = ∫ r in s..t, Rate r) ∧
        (∀ t ∈ K, Z t - 2 * (∫ r in lo..t, Grad r) =
          Initial - 2 * (∫ r in lo..t, Load r) - ∫ r in lo..t, Curv r) ∧
        (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
          Integrable (fun r => deriv η r * Energy r + η r * Rate r) ν ∧
          (∫ r, deriv η r * Energy r + η r * Rate r ∂ν) =
            η hi * Z hi - η lo * Initial) ∧
        (∀ z : ℝ → ℝ, ContinuousOn z K → z =ᵐ[ν] Energy → EqOn z Z K)
 := by
  dsimp only
  let χ := fun x => ρ x ^ 2
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := hρ.pow 2
  have hχc : HasCompactSupport χ := by
    have he : χ = ρ * ρ := by funext x; exact pow_two _
    rw [he]
    exact hρc.mul_right
  let K := Icc lo hi
  let ν := volume.restrict K
  let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
  let X := TensorH1Compl g₀ 0 0
  let pt := projIcc lo hi hlt.le
  let j := scalarH1ToL2 g₀
  let e := scalarMetricFamilyEnergy g₀ g hb
  let N := scalarH1NegPart g₀
  have hNnorm a : ‖N a‖ ≤ ‖a‖ := (scalarH1Parts_norm_le g₀ a).2
  have hNzero : N 0 = 0 := norm_eq_zero.mp (le_antisymm
    (by simpa only [norm_zero] using hNnorm 0) (norm_nonneg _))
  have hcomm a : j (N a) = Lp.negPart (j a) := by
    apply Lp.ext
    filter_upwards [scalarH1NegPart_scalar g₀ a, Lp.coeFn_negPart_eq_max (j a)] with x hx hy
    exact hx.trans hy.symm
  obtain ⟨A, B, hA, hB, ha, hgrad, NC, hNC, hdual⟩ :=
    scalarWeakBoundaryLocalDual g₀ hg hlt hKD hb hpde χ hχ hχc
  refine ⟨A, B, hA, hB, ha, hgrad, ?_⟩
  let Lχ := scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
  obtain ⟨NJ, J, R, hNJ, hJR, hJRB, hJ, hR, hd, _, _, _, _⟩ :=
    scalarMetricCompactMassDerivative g₀ hg hlt hKD hb hpde χ hχ hχc
  have jp (t : K) (f b : L) := (hJR t f b).2.2.1
  have rp (t : K) (f b : L) := (hJR t f b).2.2.2.1
  have hJc (f b : L) : Continuous (fun t => J t f b) :=
    (hJ.clm_apply continuous_const).clm_apply continuous_const
  have hRc (f b : L) : Continuous (fun t => R t f b) :=
    (hR.clm_apply continuous_const).clm_apply continuous_const
  have hμ (t : K) : riemannianVolumeMeasure I M (g t) ≪ riemannianVolumeMeasure I M g₀ := by
    apply Measure.absolutelyContinuous_of_le_smul
    exact volumeMeasure_le g₀ (g t) (lt_of_lt_of_le zero_lt_one (hb t t.property).1)
      (fun x v => ((hb t t.property).2 x (mem_univ x) v).2)
  have hnμ (t : K) (a : X) :
      (fun x => j (N a) x) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => max (-j a x) 0) := (hμ t).ae_eq (scalarH1NegPart_scalar g₀ a)
  have hml (t : K) (f : L) := (hμ t).ae_eq (Lp.coeFn_negPart_eq_max f)
  have hsec t := mass_negative_secant χ (fun x => sq_nonneg (ρ x)) (hμ t) (J t) (jp t)
    (fun f b => (hJR t f b).1)
  have hcross t := mass_negative_cross χ (hμ t) (J t) (jp t)
  have hfen t := mass_negative_fenchel χ (fun x => sq_nonneg (ρ x)) (hμ t) (J t) (jp t)
    (fun f b => (hJR t f b).1)
  intro f₀ F V hw
  obtain ⟨p, q, p₀, hpPhys, hp0Phys, _, _, hqPhys, _, hpMem, hqMem, _, _, w, hwp, hwq, hw0, _⟩ :=
    hdual f₀ F V hw
  have hNMem : MemLp (fun r => N (V r)) 2 ν := negative_memLp g₀ (Lp.memLp V)
  let Energy := fun r => ∫ x, χ x * (max (-j (V r) x) 0)^2
    ∂riemannianVolumeMeasure I M (g (pt r))
  let Load := fun r => ∫ x, F r x * χ x * max (-j (V r) x) 0
    ∂riemannianVolumeMeasure I M (g (pt r))
  let Grad := fun r => e (pt r) (V r) (Lχ (N (V r)))
  let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * χ x * (max (-j (V r) x) 0)^2
    ∂riemannianVolumeMeasure I M (g (pt r))
  let Rate := fun r => -2 * Load r + 2 * Grad r - Curv r
  have hj (r : ℝ) : J (pt r) (j (N (V r))) (j (N (V r))) = Energy r := by
    rw [jp]
    apply integral_congr_ae
    filter_upwards [hnμ (pt r) (V r)] with x hx
    rw [hx]
    ring
  have hjload (r : ℝ) : J (pt r) (F r) (j (N (V r))) = Load r := by
    rw [jp]
    apply integral_congr_ae
    filter_upwards [hnμ (pt r) (V r)] with x hx
    rw [hx]
    ring
  have hrcurv (r : ℝ) : R (pt r) (j (N (V r))) (j (N (V r))) = -Curv r := by
    rw [rp]
    congr 1
    apply integral_congr_ae
    filter_upwards [hnμ (pt r) (V r)] with x hx
    rw [hx]
    ring
  have hqval (r : ℝ) : q r (N (V r)) = Load r - Grad r + Curv r := by
    rw [(hqPhys r (N (V r))).2.2.2.2]
    have hl : (∫ x, F r x * χ x * j (N (V r)) x
        ∂riemannianVolumeMeasure I M (g (pt r))) = Load r := by
      apply integral_congr_ae
      filter_upwards [hnμ (pt r) (V r)] with x hx
      rw [hx]
    have hc : (∫ x, metricScalarAt (g (pt r)) x * j (V r) x * χ x * j (N (V r)) x
        ∂riemannianVolumeMeasure I M (g (pt r))) = -Curv r := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hnμ (pt r) (V r)] with x hx
      rw [hx]
      have he := negative_product (j (V r) x)
      calc
        _ = (metricScalarAt (g (pt r)) x * χ x) *
            (j (V r) x * max (-j (V r) x) 0) := by ring
        _ = _ := by rw [he]; ring
    change _ - Grad r - _ = _
    rw [hl, hc]
    ring
  have hRate (r : ℝ) : -2 * q r (N (V r)) -
      R (pt r) (j (N (V r))) (j (N (V r))) = Rate r := by
    rw [hqval, hrcurv]
    dsimp only [Rate]
    ring
  have hjMem : MemLp (fun r => j (N (V r))) 2 ν := j.comp_memLp' hNMem
  have hEnergy : Integrable Energy ν :=
    (time_bilinear_integrable hlt.le J hJc (fun t => (hJRB t).1) hjMem hjMem).congr
      (ae_of_all _ hj)
  have hLoad : Integrable Load ν :=
    (time_bilinear_integrable hlt.le J hJc (fun t => (hJRB t).1) (Lp.memLp F) hjMem).congr
      (ae_of_all _ hjload)
  have hCurv : Integrable Curv ν :=
    (time_bilinear_integrable hlt.le R hRc (fun t => (hJRB t).2) hjMem hjMem).neg.congr
      (ae_of_all _ fun r => by
        change -(R (pt r) (j (N (V r))) (j (N (V r)))) = Curv r
        rw [hrcurv, neg_neg])
  have hec (a b : X) : Continuous (fun t : K => e t a b) :=
    Continuous.comp (f := fun t : K => (t, (a, b)))
      (scalarMetricFamilyForms_continuous g₀ hg hKD hb).2
      (continuous_id.prodMk continuous_const)
  have hGrad : Integrable Grad ν := time_bilinear_integrable hlt.le e hec
    (energy_bound g₀ g hb) (Lp.memLp V) (Lχ.comp_memLp' hNMem)
  have hRateInt : Integrable Rate ν := ((hLoad.const_mul (-2)).add (hGrad.const_mul 2)).sub hCurv
  have hpw : w.toFun =ᵐ[timeMeasure (hi - lo)]
      fun t => (J (pt (lo + t)) (j (V (lo + t)))).comp j := by
    filter_upwards [hwp.symm] with t ht
    rw [ht]
    ext b
    change p (lo + t) b = J (pt (lo + t)) (j (V (lo + t))) (j b)
    rw [(hpPhys (lo + t) b).2, jp]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [j]; ring
  have hpw0 : w.toFun 0 = (J ⟨lo, le_rfl, hlt.le⟩ f₀).comp j := by
    rw [hw0]
    ext b
    rw [(hp0Phys b).2]
    change _ = J ⟨lo, le_rfl, hlt.le⟩ f₀ (j b)
    rw [jp]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [j]; ring
  have hc := shifted_negative_primitive hlt j (scalarH1ToL2_denseRange g₀)
    J R hJ hR hd N Lp.negPart (negative_continuous g₀) Lp.continuous_negPart
    hNzero hNnorm hcomm hsec hcross hfen V q w hpw hwq f₀ hpw0
  let c := J ⟨lo, le_rfl, hlt.le⟩ (Lp.negPart f₀) (Lp.negPart f₀)
  let Z := fun t => c + ∫ r in lo..t, Rate r
  have hZ : Z =ᵐ[ν] Energy := by
    filter_upwards [hc] with t ht
    rw [← hj, ht]
    change (c + ∫ r in lo..t, Rate r) = c + ∫ r in lo..t,
      -2 * q r (N (V r)) - R (pt r) (j (N (V r))) (j (N (V r)))
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    exact (hRate r).symm
  obtain ⟨hAC, hCont, hDer, hFTC, hIBP⟩ := primitive_regular hlt hRateInt c
  have hInitial : Z lo = ∫ x, χ x * (max (-f₀ x) 0)^2
      ∂riemannianVolumeMeasure I M (g lo) := by
    simp only [Z, intervalIntegral.integral_same, add_zero, c, jp]
    apply integral_congr_ae
    filter_upwards [hml ⟨lo, le_rfl, hlt.le⟩ f₀] with x hx
    rw [hx]
    ring
  have hInitialInt : Integrable (fun x => χ x * (max (-f₀ x) 0)^2)
      (riemannianVolumeMeasure I M (g lo)) := by
    apply (hJR ⟨lo, le_rfl, hlt.le⟩ (Lp.negPart f₀) (Lp.negPart f₀)).1.congr
    filter_upwards [hml ⟨lo, le_rfl, hlt.le⟩ f₀] with x hx
    rw [hx]
    ring
  have hnonneg : ∀ t ∈ K, 0 ≤ Z t := by
    have ha : Z =ᵐ[ν] fun t => max 0 (Z t) := by
      filter_upwards [hZ] with t ht
      have h : 0 ≤ Z t := by
        rw [ht]
        exact integral_nonneg (fun x => mul_nonneg (sq_nonneg (ρ x)) (sq_nonneg _))
      exact (max_eq_right h).symm
    have he := Measure.eqOn_Icc_of_ae_eq volume hlt.ne ha hCont (by fun_prop)
    intro t ht
    rw [he ht]
    exact le_max_left _ _
  refine ⟨hNMem, ?_, hInitialInt, ?_, hEnergy, hLoad, hGrad, hCurv, hRateInt,
    Z, hAC, hCont, hZ, hInitial, hnonneg, hDer, hFTC, ?_, ?_, ?_⟩
  · intro r
    exact ⟨scalarH1NegPart_scalar g₀ (V r), hnμ (pt r) (V r), hNnorm (V r)⟩
  · intro r
    have hE := (hJR (pt r) (j (N (V r))) (j (N (V r)))).1
    have hC := (hJR (pt r) (j (N (V r))) (j (N (V r)))).2.1
    refine ⟨?_, ?_, ?_, (hqPhys r (N (V r))).2.2.1, (hqPhys r (N (V r))).2.2.2.1⟩
    · apply hE.congr
      filter_upwards [hnμ (pt r) (V r)] with x hx
      rw [hx]
      ring
    · apply (hqPhys r (N (V r))).1.congr
      filter_upwards [hnμ (pt r) (V r)] with x hx
      rw [hx]
    · apply hC.congr
      filter_upwards [hnμ (pt r) (V r)] with x hx
      rw [hx]
      ring
  · intro t ht
    have hf := hFTC lo ⟨le_rfl, hlt.le⟩ t ht
    have hh {f : ℝ → ℝ} (hf : Integrable f ν) : IntervalIntegrable f volume lo t :=
      (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hf
        (uIcc_subset_Icc ⟨le_rfl, hlt.le⟩ ht))
    have he : (∫ r in lo..t, Rate r) =
        -2 * (∫ r in lo..t, Load r) + 2 * (∫ r in lo..t, Grad r) -
          (∫ r in lo..t, Curv r) := by
      change (∫ r in lo..t, -2 * Load r + 2 * Grad r - Curv r) = _
      rw [intervalIntegral.integral_sub ((hh hLoad).const_mul (-2) |>.add ((hh hGrad).const_mul 2))
        (hh hCurv), intervalIntegral.integral_add ((hh hLoad).const_mul (-2))
        ((hh hGrad).const_mul 2), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    change Z t - Z lo = _ at hf
    rw [he, hInitial] at hf
    linarith
  · intro η hη
    obtain ⟨hint, he⟩ := hIBP η hη
    have ha : (fun r => deriv η r * Z r + η r * Rate r) =ᵐ[ν]
        fun r => deriv η r * Energy r + η r * Rate r := by
      filter_upwards [hZ] with r hr
      rw [hr]
    refine ⟨hint.congr ha, ?_⟩
    rw [← integral_congr_ae ha, he]
    change η hi * Z hi - η lo * Z lo = _
    rw [hInitial]
  · intro z hz hzE
    exact Measure.eqOn_Icc_of_ae_eq volume hlt.ne (hzE.trans hZ.symm) hz hCont

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
