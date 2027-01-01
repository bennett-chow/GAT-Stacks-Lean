/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Analysis.KernelL2Operator
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! A fixed, genuine unit-mass dilation acting on the original L2 classes. -/
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Metric
open scoped ENNReal NNReal Topology Convolution Pointwise ContDiff
namespace Smoothability.L2ApproximateIdentity
open FirstOrderKernelMoment FirstOrderCancellationL2 SignedKernelL2 KernelL2Operator
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [IsAddHaarMeasure μ] [IsNegInvariant μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_dilateKernel {ρ : E → ℝ} (hρ : Continuous ρ) (ε : ℝ) :
    Continuous (dilateKernel ρ ε) :=
  continuous_const.mul (hρ.comp (continuous_const.smul continuous_id))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_dilateKernel {ρ : E → ℝ} {n : ℕ∞} (hρ : ContDiff ℝ n ρ) (ε : ℝ) :
    ContDiff ℝ n (dilateKernel ρ ε) :=
  contDiff_const.mul (hρ.comp (contDiff_const.smul contDiff_id))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_dilateKernel {ρ : E → ℝ} (hc : HasCompactSupport ρ)
    {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (dilateKernel ρ ε) := by
  exact (hc.comp_homeomorph
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hε.ne')).unit)).mul_left

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dilateKernel_nonneg {ρ : E → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    {ε : ℝ} (hε : 0 < ε) (x : E) : 0 ≤ dilateKernel ρ ε x :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _) (hρ _)

/-- The actual nonnegative scalar kernel has both Haar row and column mass one.
Schur supplies genuine AE row integrability, membership, and a contraction bound. -/
theorem scalar_kernel_bound {ρ : E → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x ∂μ = 1)
    {ε : ℝ} (hε : 0 < ε) (u : E → F) (hu : MemLp u 2 μ) :
    (∀ᵐ x ∂μ, Integrable (fun y => dilateKernel ρ ε (x - y) • u y) μ) ∧
    MemLp (fun x => ∫ y, dilateKernel ρ ε (x - y) • u y ∂μ) 2 μ ∧
    eLpNorm (fun x => ∫ y, dilateKernel ρ ε (x - y) • u y ∂μ) 2 μ ^ 2 ≤
      eLpNorm u 2 μ ^ 2 := by
  let k : E × E → ℝ≥0∞ := fun z => ‖dilateKernel ρ ε (z.1-z.2)‖ₑ
  have hk : Measurable k :=
    ((continuous_dilateKernel hρ ε).comp (continuous_fst.sub continuous_snd)).measurable.enorm
  have hmass : (∫⁻ x, ‖dilateKernel ρ ε x‖ₑ ∂μ) = 1 := by
    rw [(lintegral_dilate_moments μ hρ hc hε).1]
    simp_rw [Real.norm_of_nonneg (hn _)]
    rw [hm, ENNReal.ofReal_one]
  have hr (x : E) : (∫⁻ y, k (x, y) ∂μ) ≤ (1 : ℝ≥0) := by
    change (∫⁻ y, (fun z => ‖dilateKernel ρ ε z‖ₑ) (x - y) ∂μ) ≤ 1
    rw [lintegral_sub_left_eq_self (fun z => ‖dilateKernel ρ ε z‖ₑ) x, hmass]
  have hcol (y : E) : (∫⁻ x, k (x, y) ∂μ) ≤ (1 : ℝ≥0) := by
    change (∫⁻ x, (fun z => ‖dilateKernel ρ ε z‖ₑ) (x - y) ∂μ) ≤ 1
    rw [lintegral_sub_right_eq_self (fun z => ‖dilateKernel ρ ε z‖ₑ) y, hmass]
  have hF : AEStronglyMeasurable
      (fun z : E × E => dilateKernel ρ ε (z.1-z.2) • u z.2) (μ.prod μ) :=
    (((continuous_dilateKernel hρ ε).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable).smul
      hu.aestronglyMeasurable.comp_snd
  have hd (x y : E) : ‖dilateKernel ρ ε (x - y) • u y‖ₑ ≤ k (x, y) * ‖u y‖ₑ := by
    simp only [k, enorm_smul, le_refl]
  obtain ⟨hmem, hb⟩ := schur_memLp_and_sq_bound hF hk hu 1 1 hr hcol hd
  exact ⟨schur_ae_integrable hF hk hu 1 1 hr hcol hd, hmem, by simpa using hb⟩

/-- A genuine contraction on L2 equivalence classes with its literal AE integral law. -/
theorem exists_mollifierCLM {ρ : E → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x ∂μ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Lp F 2 μ →L[ℝ] Lp F 2 μ, ‖J‖ ≤ 1 ∧
      ∀ u : E → F, ∀ hu : MemLp u 2 μ,
        ⇑(J (hu.toLp u)) =ᵐ[μ] (fun x => ∫ y, dilateKernel ρ ε (x - y) • u y ∂μ) := by
  apply exists_integralKernelCLM μ μ
    (fun z => dilateKernel ρ ε (z.1-z.2) • ContinuousLinearMap.id ℝ F) 1
  intro u hu
  simpa only [_root_.smul_apply, ContinuousLinearMap.id_apply,
    ENNReal.coe_one, one_pow, one_mul] using scalar_kernel_bound μ hρ hc hn hm hε u hu

/-- The pointwise representative of the same fixed-kernel convolution. -/
@[expose] def mollify (ρ : E → ℝ) (ε : ℝ) (u : E → F) : E → F :=
  fun x => ∫ y, dilateKernel ρ ε (x - y) • u y ∂μ

omit [FiniteDimensional ℝ E] in
theorem mollify_eq_convolution (ρ : E → ℝ) (ε : ℝ) (u : E → F) :
    mollify μ ρ ε u = dilateKernel ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u := by
  funext x
  exact (convolution_lsmul_swap (μ := μ)).symm

/-- Smoothness of the actual convolution representative follows from local
integrability of the L2 input; no weak derivative is requested. -/
theorem contDiff_mollify {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) {ε : ℝ} (hε : 0 < ε)
    {u : E → F} (hu : MemLp u 2 μ) : ContDiff ℝ ∞ (mollify μ ρ ε u) := by
  rw [mollify_eq_convolution]
  exact (hasCompactSupport_dilateKernel hc hε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_dilateKernel hρ ε)
    (hu.locallyIntegrable (by norm_num))


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The support dilates by the actual positive radius. -/
theorem support_dilateKernel_subset_ball {ρ : E → ℝ} {R : ℝ}
    (hR : Function.support ρ ⊆ ball 0 R) {ε : ℝ} (hε : 0 < ε) :
    Function.support (dilateKernel ρ ε) ⊆ ball 0 (ε*R) := by
  intro x hx
  have hρx : ρ (ε⁻¹ • x) ≠ 0 := (mul_ne_zero_iff.mp hx).2
  have hb := hR hρx
  rw [mem_ball, dist_zero_right] at hb ⊢
  have he : x = ε • (ε⁻¹ • x) := by
    simp only [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  rw [he, norm_smul, Real.norm_of_nonneg hε.le]
  exact mul_lt_mul_of_pos_left hb hε

omit [FiniteDimensional ℝ E] in
/-- Compact support is controlled in the original Euclidean coordinates. -/
theorem support_mollify_subset_ball {ρ : E → ℝ} {u : E → F} {R S : ℝ}
    (hR : Function.support ρ ⊆ ball 0 R) (hS : Function.support u ⊆ ball 0 S)
    {ε : ℝ} (hε : 0 < ε) :
    Function.support (mollify μ ρ ε u) ⊆ ball 0 (ε*R+S) := by
  rw [mollify_eq_convolution]
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset
    (L := ContinuousLinearMap.lsmul ℝ ℝ) hx
  have ha' := support_dilateKernel_subset_ball hR hε ha
  have hb' := hS hb
  rw [mem_ball, dist_zero_right] at ha' hb' ⊢
  exact (norm_add_le a b).trans_lt (add_lt_add ha' hb')

omit [FiniteDimensional ℝ E] in
/-- The corresponding compact support conclusion needs actual support of the input. -/
theorem hasCompactSupport_mollify {ρ : E → ℝ} {u : E → F}
    (hc : HasCompactSupport ρ) (hu : HasCompactSupport u)
    {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (mollify μ ρ ε u) := by
  rw [mollify_eq_convolution]
  exact (hasCompactSupport_dilateKernel hc hε).convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) hu


omit [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure μ] [IsNegInvariant μ] in
/-- The pointwise convolution is independent of the chosen AE representative. -/
theorem mollify_congr_ae {ρ : E → ℝ} {ε : ℝ} {u v : E → F} (h : u =ᵐ[μ] v) :
    mollify μ ρ ε u = mollify μ ρ ε v := by
  funext x
  apply integral_congr_ae
  exact h.mono fun y hy => by
    change dilateKernel ρ ε (x - y) • u y = dilateKernel ρ ε (x - y) • v y
    rw [hy]

/-- Compact kernel and local integrability give actual integrability on EVERY
row, strengthening the AE row output of Schur. -/
theorem integrable_mollify_row {ρ : E → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) {ε : ℝ} (hε : 0 < ε)
    {u : E → F} (hu : MemLp u 2 μ) (x : E) :
    Integrable (fun y => dilateKernel ρ ε (x - y) • u y) μ := by
  exact convolutionExistsAt_iff_integrable_swap.mp
    ((hasCompactSupport_dilateKernel hc hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (continuous_dilateKernel hρ ε)
      (hu.locallyIntegrable (by norm_num)) x)

/-- AE-supported input gives pointwise compact support of its actual smooth
convolution representative. The exact coordinate neighborhood is retained. -/
theorem tsupport_mollify_subset_of_ae_support {ρ : E → ℝ} {R : ℝ}
    (hR : Function.support ρ ⊆ ball 0 R) {K : Set E} (hK : IsCompact K)
    {u : E → F} (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollify μ ρ ε u) ⊆ closedBall 0 (ε*R) + K := by
  classical
  have he : u =ᵐ[μ] K.indicator u := by
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · simp only [indicator_of_mem hxK]
    · simp only [indicator_of_notMem hxK, hx hxK]
  rw [mollify_congr_ae μ he, mollify_eq_convolution]
  apply closure_minimal _ ((isCompact_closedBall (0:E) (ε*R)).add hK).isClosed
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset
    (L := ContinuousLinearMap.lsmul ℝ ℝ) hx
  refine ⟨a, ball_subset_closedBall (support_dilateKernel_subset_ball hR hε ha),
    b, ?_, rfl⟩
  by_contra hbK
  exact hb (indicator_of_notMem hbK u)

variable [CompleteSpace F]
/-- A genuine quantitative pointwise estimate, with the fixed kernel support
radius and the input Lipschitz constant chosen before epsilon. -/
theorem norm_mollify_sub_le {ρ : E → ℝ} (hn : ∀ x, 0 ≤ ρ x)
    (hm : ∫ x, ρ x ∂μ = 1) {R : ℝ} (hR : 0 ≤ R)
    (hs : Function.support ρ ⊆ ball 0 R) {u : E → F} {C : ℝ≥0}
    (hu : LipschitzWith C u) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖mollify μ ρ ε u x - u x‖ ≤ C * (ε*R) := by
  rw [← dist_eq_norm, mollify_eq_convolution]
  apply dist_convolution_le (by positivity)
    (support_dilateKernel_subset_ball hs hε) (dilateKernel_nonneg hn hε)
    ((integral_dilateKernel μ ρ hε).trans hm) hu.continuous.aestronglyMeasurable
  intro y hy
  exact (hu.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left hy.le C.coe_nonneg)


/-- Compactly supported smooth inputs converge for the exact fixed dilation,
using the actual uniform error bound and a common compact support. -/
theorem tendsto_mollify_sub_eLpNorm_of_smooth {ρ : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x ∂μ = 1)
    {u : E → F} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    Tendsto (fun ε : ℝ => eLpNorm (mollify μ ρ ε u - u) 2 μ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, hR, hRb⟩ := hc.isCompact.isBounded.exists_pos_norm_lt
  obtain ⟨S, hS, hSb⟩ := huc.isCompact.isBounded.exists_pos_norm_lt
  have hRs : Function.support ρ ⊆ ball 0 R := fun x hx => by
    simpa only [mem_ball, dist_zero_right] using hRb x (subset_closure hx)
  have hSs : Function.support u ⊆ ball 0 S := fun x hx => by
    simpa only [mem_ball, dist_zero_right] using hSb x (subset_closure hx)
  obtain ⟨C, hC⟩ := hu.lipschitzWith_of_hasCompactSupport huc (by simp)
  let K : Set E := closedBall 0 (R+S)
  have hK : IsCompact K := isCompact_closedBall 0 (R+S)
  have huLp : MemLp u 2 μ := hu.continuous.memLp_of_hasCompactSupport huc
  have hbound (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
      eLpNorm (mollify μ ρ ε u - u) 2 μ ≤
        (μ K) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal ((C : ℝ) * (ε*R)) := by
    have hs : Function.support (mollify μ ρ ε u - u) ⊆ K := by
      intro x hx
      by_contra hnx
      have hconv0 : mollify μ ρ ε u x = 0 := by
        by_contra hc0
        have hb := support_mollify_subset_ball μ hRs hSs hε hc0
        apply hnx
        change dist x 0 ≤ R+S
        rw [dist_zero_right]
        have hb' : ‖x‖ < ε*R+S := by simpa only [mem_ball, dist_zero_right] using hb
        have hmR : ε*R ≤ R := mul_le_of_le_one_left hR.le hε1
        linarith
      have hu0 : u x = 0 := by
        by_contra hu0
        apply hnx
        change dist x 0 ≤ R+S
        rw [dist_zero_right]
        have hb' : ‖x‖ < S := by simpa only [mem_ball, dist_zero_right] using hSs hu0
        linarith
      exact hx (by simp only [Pi.sub_apply, hconv0, hu0, sub_self])
    have hmeas : AEStronglyMeasurable (mollify μ ρ ε u - u) μ :=
      ((contDiff_mollify μ hρ hc hε huLp).continuous.sub hu.continuous).aestronglyMeasurable
    rw [← eLpNorm_restrict_eq_of_support_subset hmeas hs]
    have hb := eLpNorm_le_of_ae_bound (μ := μ.restrict K) (p := (2 : ℝ≥0∞)) hmeas.restrict
      (Eventually.of_forall fun x => norm_mollify_sub_le μ hn hm hR.le hRs hC hε x)
    simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] using hb
  have hzero : Tendsto (fun ε : ℝ => ENNReal.ofReal ((C : ℝ) * (ε*R)))
      (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun ε : ℝ => (C : ℝ) * (ε*R)) (𝓝[>] 0) (𝓝 0) := by
      have heps : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_mul, mul_zero] using (heps.mul_const R).const_mul (C : ℝ)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hh
  have hfin : (μ K) ^ (2 : ℝ)⁻¹ ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.measure_lt_top.ne).ne
  have hlim := ENNReal.Tendsto.const_mul hzero (Or.inr hfin)
  simp only [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun ε => zero_le)
  filter_upwards [eventually_mem_nhdsWithin,
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with ε hε hε1
  exact hbound ε hε hε1.le


/-- A single actual contraction family for the SAME fixed kernel, converging
strongly to identity on every original L2 class. No coefficient or weak derivative
occurs in this contract. Nonpositive radii are harmlessly set to zero. -/
theorem exists_mollifier_family_tendsto {ρ : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x ∂μ = 1) :
    ∃ J : ℝ → Lp F 2 μ →L[ℝ] Lp F 2 μ,
      (∀ ε, ‖J ε‖ ≤ 1) ∧
      (∀ ε, 0 < ε → ∀ u : E → F, ∀ hu : MemLp u 2 μ,
        ⇑(J ε (hu.toLp u)) =ᵐ[μ] mollify μ ρ ε u) ∧
      ∀ u : Lp F 2 μ, Tendsto (fun ε => J ε u) (𝓝[>] 0) (𝓝 u) := by
  classical
  have hex (ε : ℝ) : ∃ T : Lp F 2 μ →L[ℝ] Lp F 2 μ,
      ‖T‖ ≤ 1 ∧ (0 < ε → ∀ u : E → F, ∀ hu : MemLp u 2 μ,
        ⇑(T (hu.toLp u)) =ᵐ[μ] mollify μ ρ ε u) := by
    by_cases hε : 0 < ε
    · obtain ⟨T, hT, he⟩ := exists_mollifierCLM (F := F) μ hρ.continuous hc hn hm hε
      exact ⟨T, hT, fun _ => he⟩
    · exact ⟨0, by simp, fun h => (hε h).elim⟩
  choose J hJ he using hex
  refine ⟨J, hJ, he, ?_⟩
  intro u
  have hbound (ε : ℝ) : ‖J ε - ContinuousLinearMap.id ℝ (Lp F 2 μ)‖ ≤ (2 : ℝ) := by
    have hid : ‖ContinuousLinearMap.id ℝ (Lp F 2 μ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (norm_sub_le _ _).trans (by linarith [hJ ε])
  have hz : Tendsto (fun ε => (J ε - ContinuousLinearMap.id ℝ (Lp F 2 μ)) u)
      (𝓝[>] 0) (𝓝 0) := by
    apply FirstOrderCancellation.tendsto_zero_of_uniform_bound_of_smooth μ _ hbound
    intro g hgc hgs hg
    apply tendsto_zero_iff_enorm_tendsto_zero.mpr
    have hh := tendsto_mollify_sub_eLpNorm_of_smooth μ hρ hc hn hm hgs hgc
    apply hh.congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    rw [_root_.sub_apply, ContinuousLinearMap.id_apply, Lp.enorm_def]
    apply (eLpNorm_congr_ae ?_).symm
    exact (Lp.coeFn_sub _ _).trans ((he ε hε g hg).sub hg.coeFn_toLp)
  have ht := hz.add_const u
  simpa only [_root_.sub_apply, ContinuousLinearMap.id_apply,
    sub_add_cancel, zero_add] using ht

/-- Literal arbitrary-input L2 convergence of the actual fixed-kernel integral. -/
theorem tendsto_mollify_sub_eLpNorm {ρ : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x ∂μ = 1)
    (u : E → F) (hu : MemLp u 2 μ) :
    Tendsto (fun ε : ℝ => eLpNorm (mollify μ ρ ε u - u) 2 μ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨J, _, he, hlim⟩ := exists_mollifier_family_tendsto (F := F) μ hρ hc hn hm
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun ε => J ε (hu.toLp u)) u hu).mp
    (hlim (hu.toLp u))
  apply ht.congr'
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  exact eLpNorm_congr_ae ((he ε hε u hu).sub EventuallyEq.rfl)

end Smoothability.L2ApproximateIdentity
