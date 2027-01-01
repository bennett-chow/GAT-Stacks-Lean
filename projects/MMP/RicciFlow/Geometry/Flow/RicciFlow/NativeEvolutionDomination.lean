/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEvolutionExcessIdentity
import RicciFlow.Analysis.Sobolev.MovingVectorL2Excess

/-! # Domination for the actual moving vector and scalar evolutions -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2.VectorPhysicalNorm
open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
open Function
open DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison

private lemma map_evolution_result {V U Cv Cs W P : Type*}
    {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ : V → U → Cv → Cs → Prop}
    {b₁ : V → U → W → Prop} {b₂ : W → Prop}
    {c₁ c₂ : W → P → Prop} {c₃ : P → Prop} {c₄ : Cv → Cs → P → Prop}
    {q : W → P → Prop} {r : Cv → Cs → Prop}
    (h : ∃ v u cv cs,
      a₁ v u cv cs ∧ a₂ v u cv cs ∧ a₃ v u cv cs ∧ a₄ v u cv cs ∧
      a₅ v u cv cs ∧ a₆ v u cv cs ∧ a₇ v u cv cs ∧ a₈ v u cv cs ∧
      a₉ v u cv cs ∧ a₁₀ v u cv cs ∧ a₁₁ v u cv cs ∧ a₁₂ v u cv cs ∧
      ∃ w, b₁ v u w ∧ b₂ w ∧ ∃ p, c₁ w p ∧ c₂ w p ∧ c₃ p ∧ c₄ cv cs p ∧ q w p)
    (hq : ∀ v u cv cs, a₃ v u cv cs → a₄ v u cv cs → a₅ v u cv cs → a₆ v u cv cs →
      ∀ w, b₁ v u w → b₂ w → ∀ p, c₂ w p → q w p → r cv cs) :
    ∃ v u cv cs,
      a₁ v u cv cs ∧ a₂ v u cv cs ∧ a₃ v u cv cs ∧ a₄ v u cv cs ∧
      a₅ v u cv cs ∧ a₆ v u cv cs ∧ a₇ v u cv cs ∧ a₈ v u cv cs ∧
      a₉ v u cv cs ∧ a₁₀ v u cv cs ∧ a₁₁ v u cv cs ∧ a₁₂ v u cv cs ∧
      ∃ w, b₁ v u w ∧ b₂ w ∧ ∃ p, c₁ w p ∧ c₂ w p ∧ c₃ p ∧ c₄ cv cs p ∧ r cv cs := by
  obtain ⟨v, u, cv, cs, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂,
    w, hb₁, hb₂, p, hc₁, hc₂, hc₃, hc₄, hq₀⟩ := h
  exact ⟨v, u, cv, cs, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂,
    w, hb₁, hb₂, p, hc₁, hc₂, hc₃, hc₄, hq v u cv cs h₃ h₄ h₅ h₆ w hb₁ hb₂ p hc₂ hq₀⟩

private lemma compact_norm_bound {Y : Type*} [NormedAddCommGroup Y]
    {f : ℝ → Y} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t, ‖f t‖ ≤ N := by
  obtain ⟨N, hN⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 N, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport f
  · exact (hN t ht).trans (le_max_right _ _)
  · simp only [image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact le_max_left _ _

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

private lemma zero_excess_of_signed_identity {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (E : Icc (0 : ℝ) T → ℝ) (EE f R : ℝ → ℝ)
    (hE : Continuous E) (h0 : E ⟨0, le_rfl, hT.le⟩ = 0) (hpos : ∀ t, 0 ≤ E t)
    (hEq : (fun t => E (projIcc 0 T hT.le t)) =ᵐ[timeMeasure T] EE)
    (hEE : Integrable EE (timeMeasure T)) (hf : Integrable f (timeMeasure T))
    (hR : Integrable R (timeMeasure T))
    (hrate : ∀ᵐ t ∂timeMeasure T, 2 * f t - R t ≤ K * EE t)
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T → (∀ t, 0 ≤ η t) →
      (∫ t, deriv η t * EE t ∂timeMeasure T) +
        2 * (∫ t, η t * f t ∂timeMeasure T) - (∫ t, η t * R t ∂timeMeasure T) = 0) :
    ∀ t, E t = 0 := by
  let Q := fun t => 2 * f t - R t
  have hQ : Integrable Q (timeMeasure T) := (hf.const_mul 2).sub hR
  have hweak : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      (∫ t, deriv η t * EE t ∂timeMeasure T) = -(∫ t, η t * Q t ∂timeMeasure T) := by
    apply weak_identity_of_nonneg hEE hQ
    intro η hη hηc hηs hηpos
    have hiF : Integrable (fun t => η t * f t) (timeMeasure T) :=
      IntegrableOn.continuousOn_mul hη.continuous.continuousOn hf isCompact_Icc
    have hiR : Integrable (fun t => η t * R t) (timeMeasure T) :=
      IntegrableOn.continuousOn_mul hη.continuous.continuousOn hR isCompact_Icc
    have he : (fun t => η t * Q t) = (fun t => 2 * (η t * f t) - η t * R t) := by
      funext t
      dsimp only [Q]
      ring
    rw [he, integral_sub (hiF.const_mul 2) hiR, integral_const_mul]
    linarith only [hw η hη hηc hηs hηpos]
  obtain ⟨G, _hAC, _hc, _ha, _hd, hFTC, _hip, heq⟩ := scalar_ac_of_weak hT hEE hQ hweak
  let F := fun t => E (projIcc 0 T hT.le t)
  have hFc : ContinuousOn F (Icc (0 : ℝ) T) :=
    (hE.comp continuous_projIcc).continuousOn
  have hFG := heq F hFc hEq
  have hF0 : F 0 = 0 := by simpa only [F, projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩] using h0
  have hFpos : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ F t := fun t _ => hpos _
  have hFrate : ∀ᵐ t ∂timeMeasure T, Q t ≤ K * F t := by
    filter_upwards [hrate, hEq] with t ht he
    exact ht.trans_eq (congrArg (K * ·) he.symm)
  have hFtc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      F t - F s = ∫ r in s..t, Q r := by
    intro s hs t ht
    rw [hFG hs, hFG ht]
    exact hFTC s hs t ht
  have hz := zero_of_energy_rate hT hK F Q hFc hQ hF0 hFpos hFrate hFtc
  intro t
  simpa only [F, projIcc_of_mem hT.le t.property] using hz t t.property

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private local instance completeModel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

private local instance manifoldOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

private local instance manifoldTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

section Native

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]



omit [I.Boundaryless] in
private lemma physical_norm_unique (g : SmoothRiemannianMetric I M)
    (N N' : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N) (hN' : LipschitzWith 1 N')
    (hc : ∀ S : SmoothCcTensor g 1 0, N (S : TensorL2 1 0 g) = N' S) : N = N' := by
  apply SmoothCcTensor.denseRange_toL2.equalizer hN.continuous hN'.continuous
  funext S
  exact hc S

omit [I.Boundaryless] in
private lemma physical_norm_properties (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) :
    ∀ u, ‖N u‖ = ‖u‖ ∧ ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ N u x := by
  obtain ⟨N', hn, _hu⟩ := exists_unique_physical_vector_norm g
  have he : N = N' := physical_norm_unique g N N' hN hn.1
    (fun S => Lp.ext ((hc S).trans (hn.2.1 S).symm))
  rw [he]
  exact hn.2.2.1

omit [I.Boundaryless] in
private lemma volume_ac (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) :
    (riemannianVolumeMeasure I M r).AbsolutelyContinuous (riemannianVolumeMeasure I M q) :=
  Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q r
    (zero_lt_one.trans_le hb.1) (fun x v => (hb.2 x (mem_univ x) v).2))

private lemma native_excess_rate_bound
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B KR : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KR)
    (t : K) (a z : TensorH1Compl q 1 0) (k b : TensorH1Compl q 0 0)
    (N : TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
    (hN : ∀ u, ‖N u‖ = ‖u‖)
    (hz : N (TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) z)) =
      scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) b))
    (he : scalarMetricFamilyEnergy q g hb t b b ≤
      vectorMetricFamilyEnergy q g hb hA t a z - scalarMetricFamilyEnergy q g hb t k b) :
    let V := fun x => TensorH1ComplToTensorL2 (g t) 1 0
      (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) x)
    2 * (vectorMetricFamilyFlux q g hb hA hR t a z +
        scalarMetricFamilyEnergy q g hb t k b) -
      (2 * vectorL2RicciForm (g t) (hR t t.property) (V a) (V z) +
        vectorL2ScalarForm (g t) (hSc t t.property) (V z) (V z)) +
      2 * scalarMetricFamilyEnergy q g hb t b b ≤
        KR * scalarMetricFamilyMass q g hb t b b := by
  intro V
  have hm : ‖V z‖ ^ 2 = scalarMetricFamilyMass q g hb t b b := by
    rw [← hN (V z), hz]
    exact (real_inner_self_eq_norm_sq _).symm
  have hs := (abs_le.mp (vectorL2ScalarForm_bound (g t) (hSc t t.property) (V z) (V z))).1
  have hflux : vectorMetricFamilyFlux q g hb hA hR t a z =
      vectorL2RicciForm (g t) (hR t t.property) (V a) (V z) -
        vectorMetricFamilyEnergy q g hb hA t a z := rfl
  have hmass : KR * ‖V z‖ * ‖V z‖ = KR * scalarMetricFamilyMass q g hb t b b := by
    rw [← hm]
    ring
  rw [hmass] at hs
  rw [hflux]
  linarith only [he, hs]

private lemma scalar_mass_h1 (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a b : TensorH1Compl q 0 0) :
    scalarL2MetricFamilyMass q g hb t (scalarH1ToL2 q a) (scalarH1ToL2 q b) =
      scalarMetricFamilyMass q g hb t a b := by
  rw [(scalarL2MetricFamilyMass_pair q g hb t _ _).2]
  change _ = ⟪scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) a),
    scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) b)⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalarH1MetricEquiv_ae q (g t) (hb t t.property) a).2,
    (scalarH1MetricEquiv_ae q (g t) (hb t t.property) b).2] with x ha hb
  simp only [Real.inner_apply, ha, hb]

private lemma scalar_pos_l2 (q : SmoothRiemannianMetric I M) (a : TensorH1Compl q 0 0) :
    scalarH1ToL2 q (scalarH1PosPart q a) = Lp.posPart (scalarH1ToL2 q a) :=
  Lp.ext ((scalarH1PosPart_scalar q a).trans (Lp.coeFn_posPart _).symm)

private lemma physical_h1_length
    (q r : SmoothRiemannianMetric I M) {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) (hA : VectorConnectionBound q r B)
    (N : TensorL2 1 0 r → Lp ℝ 2 (riemannianVolumeMeasure I M r))
    (L : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hL : ∀ u, L u =ᵐ[riemannianVolumeMeasure I M q] N (vectorL2MetricEquiv q r hb u))
    (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0)
    (hbN : scalarH1ToL2 r (scalarH1MetricEquiv q r hb b) =
      N (TensorH1ComplToTensorL2 r 1 0 (vectorH1MetricEquiv q r hb hA a))) :
    L (TensorH1ComplToTensorL2 q 1 0 a) = scalarH1ToL2 q b := by
  have hv := congrArg (fun F => F a) (vectorH1MetricEquiv_toL2 q r hb hA)
  change TensorH1ComplToTensorL2 r 1 0 (vectorH1MetricEquiv q r hb hA a) =
    vectorL2MetricEquiv q r hb (TensorH1ComplToTensorL2 q 1 0 a) at hv
  rw [hv] at hbN
  apply Lp.ext
  have hp := hL (TensorH1ComplToTensorL2 q 1 0 a)
  rw [← hbN] at hp
  exact hp.trans (scalarH1MetricEquiv_ae q r hb b).1

private lemma continuous_excess_data
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {D : RealTimeInterval} {K : Set ℝ} {C B : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
    (hN : ∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x))))
    (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hL : ∀ (t : K) (a : TensorH1Compl q 1 0),
      scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) :
    ∃ LL : K × TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q),
      (∀ (t : K) (a : TensorH1Compl q 1 0),
        LL (t, TensorH1ComplToTensorL2 q 1 0 a) = scalarH1ToL2 q (L (t, a))) ∧
      (∀ (t : K) (u : TensorL2 1 0 q),
        LL (t, u) =ᵐ[riemannianVolumeMeasure I M q]
          N t (vectorL2MetricEquiv q (g t) (hb t t.property) u)) ∧
      Continuous (fun p : K × (TensorL2 1 0 q × Lp ℝ 2 (riemannianVolumeMeasure I M q)) =>
        let b := Lp.posPart (LL (p.1, p.2.1) - p.2.2)
        scalarL2MetricFamilyMass q g hb p.1 b b) ∧
      ∀ (t : K) (u : TensorL2 1 0 q) (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
        let b := Lp.posPart (LL (t, u) - k)
        let v := vectorL2MetricEquiv q (g t) (hb t t.property) u
        Integrable (fun x => (max (N t v x - k x) 0) ^ 2)
          (riemannianVolumeMeasure I M (g t)) ∧
        scalarL2MetricFamilyMass q g hb t b b =
          ∫ x, (max (N t v x - k x) 0) ^ 2 ∂riemannianVolumeMeasure I M (g t) := by
  obtain ⟨_A, N', LL, hN', _hLL, _hbound, hpair, hcont, hint⟩ :=
    exists_moving_vector_l2_excess q g hg hKD hb
  have he : N = N' := by
    funext t
    exact physical_norm_unique (g t) (N t) (N' t) (hN t).1 (hN' t).1
      (fun S => Lp.ext (((hN t).2 S).trans ((hN' t).2.1 S).symm))
  subst N'
  refine ⟨LL, ?_, (fun t u => (hpair t u).1), hcont, hint⟩
  intro t a
  exact physical_h1_length q (g t) (hb t t.property) (hA t t.property) (N t)
    (fun u => LL (t, u)) (fun u => (hpair t u).1) a (L (t, a)) (hL t a)

private lemma continuous_energy_identification
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} {c T C B : ℝ}
    (hT : 0 < T) (hg : MetricFamilySmoothOn D g) (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M) (g c) (g t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (g c) (g t) B) :
    let q := g c
    let K := Icc (c - T) c
    let pt := projIcc 0 T hT.le
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∀ (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
      (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
        N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
          (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
            (reconstructVectorField (g t) S x)))) →
      (∀ (t : K) (a : TensorH1Compl q 1 0),
        scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
          N t (TensorH1ComplToTensorL2 (g t) 1 0
            (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) →
      ∀ (cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
        (cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
        (W : ℝ → TensorH1Compl q 1 0 × TensorH1Compl q 0 0),
        ((fun r => cv (pt r)) =ᵐ[timeMeasure T]
          (fun r => TensorH1ComplToTensorL2 q 1 0 (W r).1)) →
        ((fun r => cs (pt r)) =ᵐ[timeMeasure T] (fun r => scalarH1ToL2 q (W r).2)) →
        (∀ᵐ x ∂riemannianVolumeMeasure I M q,
          N tc (cv ⟨0, le_rfl, hT.le⟩) x ≤ cs ⟨0, le_rfl, hT.le⟩ x) →
        ∃ EE : Icc (0 : ℝ) T → ℝ,
          Continuous EE ∧ EE ⟨0, le_rfl, hT.le⟩ = 0 ∧ (∀ t, 0 ≤ EE t) ∧
          ((fun r => EE (pt r)) =ᵐ[timeMeasure T] (fun r =>
            let b := scalarH1PosPart q (L (σ (pt r), (W r).1) - (W r).2)
            scalarMetricFamilyMass q g hb (σ (pt r)) b b)) ∧
          ∀ t : Icc (0 : ℝ) T, EE t = 0 →
            (∀ᵐ x ∂riemannianVolumeMeasure I M q,
              N (σ t) (vectorL2MetricEquiv q (g (σ t)) (hb (σ t) (σ t).property) (cv t)) x ≤
                cs t x) ∧
            ∀ᵐ x ∂riemannianVolumeMeasure I M (g (σ t)),
              N (σ t) (vectorL2MetricEquiv q (g (σ t)) (hb (σ t) (σ t).property) (cv t)) x ≤
                cs t x := by
  intro q K pt σ tc N L hN hL cv cs W hcv hcs hinit
  obtain ⟨LL, hLL, hp, hc, hi⟩ := continuous_excess_data q g hg hKD hb hA N hN L hL
  let EE := fun t : Icc (0 : ℝ) T =>
    let b := Lp.posPart (LL (σ t, cv t) - cs t)
    scalarL2MetricFamilyMass q g hb (σ t) b b
  have hσ : Continuous σ := (continuous_const.sub continuous_subtype_val).subtype_mk _
  have hmap : Continuous (fun t : Icc (0 : ℝ) T => (σ t, (cv t, cs t))) :=
    hσ.prodMk (cv.continuous.prodMk cs.continuous)
  have hcomp := hc.comp hmap
  have hEc : Continuous EE := by assumption
  have hE0 : EE ⟨0, le_rfl, hT.le⟩ = 0 := by
    have hσ0 : σ ⟨0, le_rfl, hT.le⟩ = tc := Subtype.ext (sub_zero c)
    have hpair := hp tc (cv ⟨0, le_rfl, hT.le⟩)
    have hself : vectorL2MetricEquiv q q (hb tc tc.property) =
        ContinuousLinearEquiv.refl ℝ (TensorL2 1 0 q) := vectorL2MetricEquiv_self q _
    rw [hself, ContinuousLinearEquiv.refl_apply] at hpair
    have hz : Lp.posPart (LL (tc, cv ⟨0, le_rfl, hT.le⟩) - cs ⟨0, le_rfl, hT.le⟩) = 0 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_posPart (LL (tc, cv ⟨0, le_rfl, hT.le⟩) -
        cs ⟨0, le_rfl, hT.le⟩), Lp.coeFn_sub (LL (tc, cv ⟨0, le_rfl, hT.le⟩))
        (cs ⟨0, le_rfl, hT.le⟩), hpair, hinit,
        Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M q)] with x hx hs hn hd hz
      rw [hx, hs, Pi.sub_apply, hn, max_eq_right (sub_nonpos.mpr hd), hz]
      rfl
    dsimp only [EE]
    simp only [hσ0, hz, map_zero]
  refine ⟨EE, hEc, hE0, ?_, ?_, ?_⟩
  · intro t
    dsimp only [EE]
    rw [(hi (σ t) (cv t) (cs t)).2]
    exact integral_nonneg (fun x => sq_nonneg _)
  · filter_upwards [hcv, hcs] with r hv hs
    dsimp only [EE]
    rw [hv, hs, hLL, ← map_sub, ← scalar_pos_l2, scalar_mass_h1]
  · intro t ht
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ (fun x => sq_nonneg (max
        (N (σ t) (vectorL2MetricEquiv q (g (σ t)) (hb (σ t) (σ t).property) (cv t)) x -
          cs t x) 0))) (hi (σ t) (cv t) (cs t)).1).mp
        (((hi (σ t) (cv t) (cs t)).2).symm.trans ht)
    have hd : ∀ᵐ x ∂riemannianVolumeMeasure I M (g (σ t)),
        N (σ t) (vectorL2MetricEquiv q (g (σ t)) (hb (σ t) (σ t).property) (cv t)) x ≤
          cs t x := by
      filter_upwards [hz] with x hx
      have hx0 : max
          (N (σ t) (vectorL2MetricEquiv q (g (σ t)) (hb (σ t) (σ t).property) (cv t)) x -
            cs t x) 0 = 0 := (sq_eq_zero_iff).mp hx
      exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx0)
    exact ⟨hd.filter_mono (volume_ac (g (σ t)) q
      (metricUniformEquivalentOn_symm (hb (σ t) (σ t).property))).ae_le, hd⟩

private lemma domination_of_native_excess {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) (hKR : 0 ≤ KR)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR) :
    let q := S.family.metric c
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let gf := S.family.metric
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let jv := TensorH1ComplToTensorL2 q 1 0
    let js := scalarH1ToL2 q
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let es := scalarMetricFamilyEnergy q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let F : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∀ (N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)))
      (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
      (Z : K × X → TensorH1Compl q 1 0),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (gf t) 1 0,
        N t (S : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) S x)
            (reconstructVectorField (gf t) S x)))) →
      (∀ (t : K) (a : TensorH1Compl q 1 0),
        scalarH1ToL2 (gf t) (scalarH1MetricEquiv q (gf t) (hb t t.property) (L (t, a))) =
          N t (TensorH1ComplToTensorL2 (gf t) 1 0
            (vectorH1MetricEquiv q (gf t) (hb t t.property) (hA t t.property) a))) →
      (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
        (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js k x) →
        let b := scalarH1PosPart q (L (t, a) - k)
        L (t, Z (t, (a, k))) = b ∧
        scalarMetricFamilyEnergy q gf hb t b b ≤
          vectorMetricFamilyEnergy q gf hb hA t a (Z (t, (a, k))) -
            scalarMetricFamilyEnergy q gf hb t k b) →
      ∀ (cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
        (cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
        (W : Lp X 2 (volume : Measure ℝ)) (p : timeH1 (X →L[ℝ] ℝ) T),
        ((fun r => cv (pt r)) =ᵐ[ν] (fun r => jv (W r).1)) →
        ((fun r => cs (pt r)) =ᵐ[ν] (fun r => js (W r).2)) →
        (∀ᵐ x ∂riemannianVolumeMeasure I M q,
          N tc (cv ⟨0, le_rfl, hT.le⟩) x ≤ cs ⟨0, le_rfl, hT.le⟩ x) →
        (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (W t).2 x) →
        (p.deriv =ᵐ[ν] (fun t => F (pt t) (W t))) →
        let τ := fun r => σ (pt r)
        let Zs : ℝ → X := fun r =>
          (Z (τ r, W r), -scalarH1PosPart q (L (τ r, (W r).1) - (W r).2))
        let EE := fun r =>
          let b := scalarH1PosPart q (L (τ r, (W r).1) - (W r).2)
          scalarMetricFamilyMass q gf hb (τ r) b b
        let Vt := fun (t : K) (a : TensorH1Compl q 1 0) =>
          TensorH1ComplToTensorL2 (gf t) 1 0
            (vectorH1MetricEquiv q (gf t) (hb t t.property) (hA t t.property) a)
        let Rcorr := fun r =>
          -(-2 * vectorL2RicciForm (gf (τ r)) (hR (τ r) (τ r).property)
              (Vt (τ r) (W r).1) (Vt (τ r) (Z (τ r, W r))) -
            vectorL2ScalarForm (gf (τ r)) (hSc (τ r) (τ r).property)
              (Vt (τ r) (Z (τ r, W r))) (Vt (τ r) (Z (τ r, W r))))
        MemLp Zs 2 volume → Integrable EE volume → Integrable Rcorr volume →
        (∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
          tsupport η ⊆ Ioo (0 : ℝ) T → (∀ r, 0 ≤ η r) →
          (∫ r, deriv η r * EE r ∂ν) +
            2 * (∫ r, η r * F (pt r) (W r) (Zs r) ∂ν) -
              (∫ r, η r * Rcorr r ∂ν) = 0) →
        (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
          N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
        ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
          N (σ t) (Ft t (cv t)) x ≤ cs t x := by
  intro q hf hbRev hARev hRRev gf K g ν pt X iv is jv js fv es Ft F σ tc
    N L Z hN hL hZ cv cs W p hcv hcs hinit hpos hd τ Zs EE Vt Rcorr hmem hEE hRint hw
  obtain ⟨Ec, hEc, hEc0, hEcpos, hEcae, hRecover⟩ :=
    continuous_energy_identification gf hT hS.smoothMetric hKD hb hA N L hN hL cv cs W
      hcv hcs hinit
  have hFm : MemLp (fun r => F (pt r) (W r)) 2 ν := (Lp.memLp p.deriv).ae_eq hd
  have hZm : MemLp Zs 2 ν := hmem.mono_measure Measure.restrict_le_self
  have hFi : Integrable (fun r => F (pt r) (W r) (Zs r)) ν :=
    integrable_bilinear_of_apply_aestronglyMeasurable
      (fun _ => ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ))
      (fun _ _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => le_rfl) hFm hZm
  have hrate : ∀ᵐ r ∂ν, 2 * F (pt r) (W r) (Zs r) - Rcorr r ≤ KR * EE r := by
    filter_upwards [hpos] with r hr
    let t := τ r
    let a := (W r).1
    let k := (W r).2
    let z := Z (t, W r)
    let b := scalarH1PosPart q (L (t, a) - k)
    obtain ⟨hz, he⟩ := hZ t a k hr
    have hnorm := physical_norm_properties (gf t) (N t) (hN t).1 (hN t).2
    have hNz : N t (Vt t z) =
        scalarH1ToL2 (gf t) (scalarH1MetricEquiv q (gf t) (hb t t.property) b) := by
      rw [← hL t z]
      exact congrArg (fun v => scalarH1ToL2 (gf t)
        (scalarH1MetricEquiv q (gf t) (hb t t.property) v)) hz
    have hh := native_excess_rate_bound q gf hb hA hR hSc t a z k b (N t)
      (fun v => (hnorm v).1) hNz he
    have hfval : F (pt r) (W r) (Zs r) =
        vectorMetricFamilyFlux q gf hb hA hR t a z + scalarMetricFamilyEnergy q gf hb t k b := by
      change vectorMetricFamilyFlux q g hbRev hARev hRRev (pt r) a z -
        scalarMetricFamilyEnergy q g hbRev (pt r) k (-b) = _
      rw [map_neg, sub_neg_eq_add]
      rfl
    have hRval : Rcorr r =
        2 * vectorL2RicciForm (gf t) (hR t t.property) (Vt t a) (Vt t z) +
          vectorL2ScalarForm (gf t) (hSc t t.property) (Vt t z) (Vt t z) := by
      dsimp only [Rcorr]
      ring
    have hnonneg : 0 ≤ scalarMetricFamilyEnergy q gf hb t b b :=
      scalarMinimalEnergy_nonneg (gf t) (scalarH1MetricEquiv q (gf t) (hb t t.property) b)
    rw [hfval, hRval]
    change _ ≤ KR * scalarMetricFamilyMass q gf hb t b b
    linarith only [hh, hnonneg]
  have hz := zero_excess_of_signed_identity hT hKR Ec EE
    (fun r => F (pt r) (W r) (Zs r)) Rcorr hEc hEc0 hEcpos hEcae
    hEE.restrict hFi hRint.restrict hrate hw
  exact ⟨fun t => (hRecover t (hz t)).1, fun t => (hRecover t (hz t)).2⟩

private def nativeConclusion {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (_hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR) : Prop :=
    let q := S.family.metric c
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let gf := S.family.metric
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let jv := TensorH1ComplToTensorL2 q 1 0
    let js := scalarH1ToL2 q
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let ms := scalarMetricFamilyMass q g hbRev
    let ev := vectorMetricFamilyEnergy q g hbRev hARev
    let es := scalarMetricFamilyEnergy q g hbRev
    let Jv := vectorL2FamilyMass q g hbRev
    let Js := scalarL2MetricFamilyMass q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let F : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∃ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (gf t) 1 0,
        N t (S : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) S x)
            (reconstructVectorField (gf t) S x)))) ∧
      (∀ (t : K) (u : TensorL2 1 0 (gf t)), ‖N t u‖ = ‖u‖ ∧
        ∀ᵐ x ∂riemannianVolumeMeasure I M (gf t), 0 ≤ N t u x) ∧
      ∃ A : ℝ, 1 ≤ A ∧ ∀ (u : TensorL2 1 0 q)
        (v : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
        (∀ᵐ x ∂riemannianVolumeMeasure I M q, N tc u x ≤ v x) →
        ∃ V : timeL2 (TensorH1Compl q 1 0) T,
        ∃ U : timeL2 (TensorH1Compl q 0 0) T,
        ∃ cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q),
        ∃ cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
          ‖V‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧ ‖U‖ ^ 2 ≤ A * ‖v‖ ^ 2 ∧
          (fun t => cv (pt t)) =ᵐ[ν] (fun t => jv (V t)) ∧
          (fun t => cs (pt t)) =ᵐ[ν] (fun t => js (U t)) ∧
          cv ⟨0, le_rfl, hT.le⟩ = u ∧ cs ⟨0, le_rfl, hT.le⟩ = v ∧
          (∀ t, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ cs t x) ∧
          (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (U t) x) ∧
          Integrable (fun t => ev (pt t) (V t) (V t)) ν ∧
          Integrable (fun t => es (pt t) (U t) (U t)) ν ∧
          (∀ t : Icc (0 : ℝ) T,
            ‖Ft t (cv t)‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..(t : ℝ), ev (pt r) (V r) (V r)) ≤
              ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ))) ∧
          (∀ t : Icc (0 : ℝ) T,
            Js t (cs t) (cs t) + 2 * (∫ r in (0 : ℝ)..(t : ℝ), es (pt r) (U r) (U r)) ≤
              ‖v‖ ^ 2 * Real.exp (KR * (t : ℝ))) ∧
          ∃ W : Lp X 2 (volume : Measure ℝ),
            W =ᵐ[volume] (Icc (0 : ℝ) T).indicator (fun t => (V t, U t)) ∧
            (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (W t).2 x) ∧
            ∃ p : timeH1 (X →L[ℝ] ℝ) T,
              p.toFun =ᵐ[ν] (fun t => J (pt t) (W t)) ∧
              p.deriv =ᵐ[ν] (fun t => F (pt t) (W t)) ∧
              p.initial = ((innerSL ℝ u).comp jv).comp iv +
                ((innerSL ℝ v).comp js).comp is ∧
              (∀ (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0),
                p.toFun t (a, b) = Jv t (cv t) (jv a) + Js t (cs t) (js b)) ∧
              (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
              ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
                N (σ t) (Ft t (cv t)) x ≤ cs t x

private lemma finish_evolution {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) (hKR : 0 ≤ KR)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR) :
    let q := S.family.metric c
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let gf := S.family.metric
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let jv := TensorH1ComplToTensorL2 q 1 0
    let js := scalarH1ToL2 q
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let ms := scalarMetricFamilyMass q g hbRev
    let ev := vectorMetricFamilyEnergy q g hbRev hARev
    let es := scalarMetricFamilyEnergy q g hbRev
    let Jv := vectorL2FamilyMass q g hbRev
    let Js := scalarL2MetricFamilyMass q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let F : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    let τ := fun r => σ (pt r)
    ∀ (N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)))
      (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
      (Z : K × X → TensorH1Compl q 1 0),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (gf t) 1 0,
        N t (S : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) S x)
            (reconstructVectorField (gf t) S x)))) →
      (∀ (t : K) (a : TensorH1Compl q 1 0),
        scalarH1ToL2 (gf t) (scalarH1MetricEquiv q (gf t) (hb t t.property) (L (t, a))) =
          N t (TensorH1ComplToTensorL2 (gf t) 1 0
            (vectorH1MetricEquiv q (gf t) (hb t t.property) (hA t t.property) a))) →
      (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
        (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js k x) →
        let b := scalarH1PosPart q (L (t, a) - k)
        L (t, Z (t, (a, k))) = b ∧
        scalarMetricFamilyEnergy q gf hb t b b ≤
          vectorMetricFamilyEnergy q gf hb hA t a (Z (t, (a, k))) -
            scalarMetricFamilyEnergy q gf hb t k b) →
      ∀ (A : ℝ) (u : TensorL2 1 0 q)
        (v : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
        (∀ᵐ x ∂riemannianVolumeMeasure I M q, N tc u x ≤ v x) →
        (∃ V : timeL2 (TensorH1Compl q 1 0) T,
          ∃ U : timeL2 (TensorH1Compl q 0 0) T,
          ∃ cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q),
          ∃ cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
            ‖V‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧ ‖U‖ ^ 2 ≤ A * ‖v‖ ^ 2 ∧
            (fun t => cv (pt t)) =ᵐ[ν] (fun t => jv (V t)) ∧
            (fun t => cs (pt t)) =ᵐ[ν] (fun t => js (U t)) ∧
            cv ⟨0, le_rfl, hT.le⟩ = u ∧ cs ⟨0, le_rfl, hT.le⟩ = v ∧
            (∀ t, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ cs t x) ∧
            (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (U t) x) ∧
            Integrable (fun t => ev (pt t) (V t) (V t)) ν ∧
            Integrable (fun t => es (pt t) (U t) (U t)) ν ∧
            (∀ t : Icc (0 : ℝ) T,
              ‖Ft t (cv t)‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..(t : ℝ), ev (pt r) (V r) (V r)) ≤
                ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ))) ∧
            (∀ t : Icc (0 : ℝ) T,
              Js t (cs t) (cs t) + 2 * (∫ r in (0 : ℝ)..(t : ℝ), es (pt r) (U r) (U r)) ≤
                ‖v‖ ^ 2 * Real.exp (KR * (t : ℝ))) ∧
            ∃ W : Lp X 2 (volume : Measure ℝ),
              W =ᵐ[volume] (Icc (0 : ℝ) T).indicator (fun t => (V t, U t)) ∧
              (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (W t).2 x) ∧
              ∃ p : timeH1 (X →L[ℝ] ℝ) T,
                p.toFun =ᵐ[ν] (fun t => J (pt t) (W t)) ∧
                p.deriv =ᵐ[ν] (fun t => F (pt t) (W t)) ∧
                p.initial = ((innerSL ℝ u).comp jv).comp iv +
                  ((innerSL ℝ v).comp js).comp is ∧
                (∀ (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0),
                  p.toFun t (a, b) = Jv t (cv t) (jv a) + Js t (cs t) (js b)) ∧
                let Zs : ℝ → X := fun r =>
                  (Z (τ r, W r), -scalarH1PosPart q (L (τ r, (W r).1) - (W r).2))
                let EE := fun r =>
                  let b := scalarH1PosPart q (L (τ r, (W r).1) - (W r).2)
                  scalarMetricFamilyMass q gf hb (τ r) b b
                let Vt := fun (t : K) (a : TensorH1Compl q 1 0) =>
                  TensorH1ComplToTensorL2 (gf t) 1 0
                    (vectorH1MetricEquiv q (gf t) (hb t t.property) (hA t t.property) a)
                let Rcorr := fun r =>
                  -(-2 * vectorL2RicciForm (gf (τ r)) (hR (τ r) (τ r).property)
                      (Vt (τ r) (W r).1) (Vt (τ r) (Z (τ r, W r))) -
                    vectorL2ScalarForm (gf (τ r)) (hSc (τ r) (τ r).property)
                      (Vt (τ r) (Z (τ r, W r))) (Vt (τ r) (Z (τ r, W r))))
                MemLp Zs 2 volume ∧ Integrable EE volume ∧ Integrable Rcorr volume ∧
                ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
                  tsupport η ⊆ Ioo (0 : ℝ) T → (∀ r, 0 ≤ η r) →
                  Integrable (fun r => deriv η r * EE r) ν ∧
                  Integrable (fun r => η r * F (pt r) (W r) (Zs r)) ν ∧
                  (∫ r, deriv η r * EE r ∂ν) +
                    2 * (∫ r, η r * F (pt r) (W r) (Zs r) ∂ν) -
                      (∫ r, η r * Rcorr r ∂ν) = 0) →
        ∃ V : timeL2 (TensorH1Compl q 1 0) T,
        ∃ U : timeL2 (TensorH1Compl q 0 0) T,
        ∃ cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q),
        ∃ cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
          ‖V‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧ ‖U‖ ^ 2 ≤ A * ‖v‖ ^ 2 ∧
          (fun t => cv (pt t)) =ᵐ[ν] (fun t => jv (V t)) ∧
          (fun t => cs (pt t)) =ᵐ[ν] (fun t => js (U t)) ∧
          cv ⟨0, le_rfl, hT.le⟩ = u ∧ cs ⟨0, le_rfl, hT.le⟩ = v ∧
          (∀ t, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ cs t x) ∧
          (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (U t) x) ∧
          Integrable (fun t => ev (pt t) (V t) (V t)) ν ∧
          Integrable (fun t => es (pt t) (U t) (U t)) ν ∧
          (∀ t : Icc (0 : ℝ) T,
            ‖Ft t (cv t)‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..(t : ℝ), ev (pt r) (V r) (V r)) ≤
              ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ))) ∧
          (∀ t : Icc (0 : ℝ) T,
            Js t (cs t) (cs t) + 2 * (∫ r in (0 : ℝ)..(t : ℝ), es (pt r) (U r) (U r)) ≤
              ‖v‖ ^ 2 * Real.exp (KR * (t : ℝ))) ∧
          ∃ W : Lp X 2 (volume : Measure ℝ),
            W =ᵐ[volume] (Icc (0 : ℝ) T).indicator (fun t => (V t, U t)) ∧
            (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (W t).2 x) ∧
            ∃ p : timeH1 (X →L[ℝ] ℝ) T,
              p.toFun =ᵐ[ν] (fun t => J (pt t) (W t)) ∧
              p.deriv =ᵐ[ν] (fun t => F (pt t) (W t)) ∧
              p.initial = ((innerSL ℝ u).comp jv).comp iv +
                ((innerSL ℝ v).comp js).comp is ∧
              (∀ (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0),
                p.toFun t (a, b) = Jv t (cv t) (jv a) + Js t (cs t) (js b)) ∧
              (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
              ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
                N (σ t) (Ft t (cv t)) x ≤ cs t x := by
  dsimp only
  intro N L Z hN hL hZ A u v huv hdata
  apply map_evolution_result hdata
  intro V U cv cs hcv hcs hcv0 hcs0 W hW hWp p hd hraw
  obtain ⟨hmem, hEE, hRint, hw⟩ := hraw
  have hslab : W =ᵐ[timeMeasure T] (fun t => (V t, U t)) := by
    filter_upwards [ae_restrict_of_ae hW, ae_restrict_mem measurableSet_Icc] with t ht htm
    rw [ht, indicator_of_mem htm]
  have hvphys : (fun r => cv (projIcc 0 T hT.le r)) =ᵐ[timeMeasure T]
      (fun r => TensorH1ComplToTensorL2 (S.family.metric c) 1 0 (W r).1) := by
    filter_upwards [hcv, hslab] with r hr hw
    rw [hw]
    exact hr
  have hsphys : (fun r => cs (projIcc 0 T hT.le r)) =ᵐ[timeMeasure T]
      (fun r => scalarH1ToL2 (S.family.metric c) (W r).2) := by
    filter_upwards [hcs, hslab] with r hr hw
    rw [hw]
    exact hr
  have hdom := domination_of_native_excess S hS hT hKD hKR hb hA hR hSc
  dsimp only at hdom
  have hh := hdom N L Z hN hL hZ cv cs W p hvphys hsphys
    (by simpa only [hcv0, hcs0] using huv) hWp hd hmem hEE hRint
    (fun η hη hηc hηs hηpos => (hw η hη hηc hηs hηpos).2.2)
  assumption

private lemma get_native_conclusion {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) (hKR : 0 ≤ KR)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR) :
    nativeConclusion S hT hb hA hR hSc := by
  dsimp only [nativeConclusion]
  have hraw := exists_native_evolution_excess_identity S hS hT hKR hKD hb hA hR hSc
  dsimp only at hraw
  obtain ⟨_Aex, _hAex, N, L, Z, hN, _hLc, _hLm, _hZm, hL, _hZbound, hZ,
    A, hA1, hevol⟩ := hraw
  have hNp := fun t : Icc (c - T) c =>
    physical_norm_properties (S.family.metric t) (N t) (hN t).1 (hN t).2
  refine ⟨N, hN, hNp, A, hA1, ?_⟩
  intro u v huv
  have hvpos : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c), 0 ≤ v x := by
    filter_upwards [(hNp ⟨c, sub_le_self c hT.le, le_rfl⟩ u).2, huv] with x hn hv
    exact hn.trans hv
  have hfinish := finish_evolution S hS hT hKD hKR hb hA hR hSc
  dsimp only at hfinish
  have hdata := hevol u v hvpos
  specialize hfinish N L Z hN hL (fun t a k hk =>
    ⟨(hZ t a k hk).1, (hZ t a k hk).2.2.1⟩) A u v huv
  apply hfinish
  assumption


end Native
/-- Initial domination persists for the actual moving vector and scalar evolutions. -/
theorem exists_native_dominated_vector_scalar_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR) :
    let q := S.family.metric c
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let gf := S.family.metric
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let jv := TensorH1ComplToTensorL2 q 1 0
    let js := scalarH1ToL2 q
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let ms := scalarMetricFamilyMass q g hbRev
    let ev := vectorMetricFamilyEnergy q g hbRev hARev
    let es := scalarMetricFamilyEnergy q g hbRev
    let Jv := vectorL2FamilyMass q g hbRev
    let Js := scalarL2MetricFamilyMass q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let F : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∃ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (gf t) 1 0,
        N t (S : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) S x)
            (reconstructVectorField (gf t) S x)))) ∧
      (∀ (t : K) (u : TensorL2 1 0 (gf t)), ‖N t u‖ = ‖u‖ ∧
        ∀ᵐ x ∂riemannianVolumeMeasure I M (gf t), 0 ≤ N t u x) ∧
      ∃ A : ℝ, 1 ≤ A ∧ ∀ (u : TensorL2 1 0 q)
        (v : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
        (∀ᵐ x ∂riemannianVolumeMeasure I M q, N tc u x ≤ v x) →
        ∃ V : timeL2 (TensorH1Compl q 1 0) T,
        ∃ U : timeL2 (TensorH1Compl q 0 0) T,
        ∃ cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q),
        ∃ cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
          ‖V‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧ ‖U‖ ^ 2 ≤ A * ‖v‖ ^ 2 ∧
          (fun t => cv (pt t)) =ᵐ[ν] (fun t => jv (V t)) ∧
          (fun t => cs (pt t)) =ᵐ[ν] (fun t => js (U t)) ∧
          cv ⟨0, le_rfl, hT.le⟩ = u ∧ cs ⟨0, le_rfl, hT.le⟩ = v ∧
          (∀ t, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ cs t x) ∧
          (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (U t) x) ∧
          Integrable (fun t => ev (pt t) (V t) (V t)) ν ∧
          Integrable (fun t => es (pt t) (U t) (U t)) ν ∧
          (∀ t : Icc (0 : ℝ) T,
            ‖Ft t (cv t)‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..(t : ℝ), ev (pt r) (V r) (V r)) ≤
              ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ))) ∧
          (∀ t : Icc (0 : ℝ) T,
            Js t (cs t) (cs t) + 2 * (∫ r in (0 : ℝ)..(t : ℝ), es (pt r) (U r) (U r)) ≤
              ‖v‖ ^ 2 * Real.exp (KR * (t : ℝ))) ∧
          ∃ W : Lp X 2 (volume : Measure ℝ),
            W =ᵐ[volume] (Icc (0 : ℝ) T).indicator (fun t => (V t, U t)) ∧
            (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (W t).2 x) ∧
            ∃ p : timeH1 (X →L[ℝ] ℝ) T,
              p.toFun =ᵐ[ν] (fun t => J (pt t) (W t)) ∧
              p.deriv =ᵐ[ν] (fun t => F (pt t) (W t)) ∧
              p.initial = ((innerSL ℝ u).comp jv).comp iv +
                ((innerSL ℝ v).comp js).comp is ∧
              (∀ (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0),
                p.toFun t (a, b) = Jv t (cv t) (jv a) + Js t (cs t) (js b)) ∧
              (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
              ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
                N (σ t) (Ft t (cv t)) x ≤ cs t x := by
  have h := get_native_conclusion S hS hT hKD hKR hb hA hR hSc
  dsimp only [nativeConclusion] at h
  dsimp only
  exact h

end DifferentialGeometry.PDE.RicciFlow
