/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeExcessTimeInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedChainRule
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceDomination
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassUniqueness
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarUniqueness
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport

/-! # Comparison for native relative vector differences -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open Function
open DifferentialGeometry.Integral.L2.VectorPhysicalNorm
open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
private local instance : CompleteSpace E := inferInstance
private local instance : IsManifold I 1 M := inferInstance
private local instance : IsManifold I 2 M := inferInstance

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

private def signedEnergyIdentity (T : ℝ) (EE F R : ℝ → ℝ) : Prop :=
  ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
    tsupport η ⊆ Ioo (0 : ℝ) T → (∀ r, 0 ≤ η r) →
    (∫ r, deriv η r * EE r ∂timeMeasure T) +
      2 * (∫ r, η r * F r ∂timeMeasure T) -
        (∫ r, η r * R r ∂timeMeasure T) = 0

private lemma domination_of_relative_excess {D : RealTimeInterval}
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
        (W : Lp X 2 (volume : Measure ℝ)),
        ((fun r => cv (pt r)) =ᵐ[ν] (fun r => jv (W r).1)) →
        ((fun r => cs (pt r)) =ᵐ[ν] (fun r => js (W r).2)) →
        (∀ᵐ x ∂riemannianVolumeMeasure I M q,
          N tc (cv ⟨0, le_rfl, hT.le⟩) x ≤ cs ⟨0, le_rfl, hT.le⟩ x) →
        (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (W t).2 x) →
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
        Integrable (fun r => F (pt r) (W r) (Zs r)) ν →
        Integrable EE volume → Integrable Rcorr volume →
        signedEnergyIdentity T EE (fun r => F (pt r) (W r) (Zs r)) Rcorr →
        (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
          N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
        ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
          N (σ t) (Ft t (cv t)) x ≤ cs t x := by
  intro q hf hbRev hARev hRRev gf K g ν pt X iv is jv js fv es Ft F σ tc
    N L Z hN hL hZ cv cs W hcv hcs hinit hpos τ Zs EE Vt Rcorr hFi hEE hRint hw
  obtain ⟨Ec, hEc, hEc0, hEcpos, hEcae, hRecover⟩ :=
    continuous_energy_identification gf hT hS.smoothMetric hKD hb hA N L hN hL cv cs W
      hcv hcs hinit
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

private lemma relative_pair_chain
    {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : ℝ} (hT : 0 < T) (Jv : V →ₗᵢ[ℝ] X) (Js : W →ₗᵢ[ℝ] Y)
    (m f : ℝ → (X × Y) →L[ℝ] (X × Y) →L[ℝ] ℝ) (u : ℝ → X × Y)
    (p : timeH1 ((X × Y) →L[ℝ] ℝ) T)
    (hp : ∀ᵐ t ∂timeMeasure T, ∀ a b, p.toFun t (Jv a, Js b) = m t (u t) (Jv a, Js b))
    (hd : ∀ᵐ t ∂timeMeasure T, ∀ a b, p.deriv t (Jv a, Js b) = f t (u t) (Jv a, Js b))
    (Z : ℝ → X × Y) (hZ : MemLp Z 2 volume)
    (hrel : ∀ᵐ t ∂volume, ∃ a b, (Jv a, Js b) = Z t)
    (e : ℝ → ℝ) (he : Integrable e volume)
    (hc : (fun t => m t (u t) (Z t)) =ᵐ[timeMeasure T] e)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) (hηn : ∀ t, 0 ≤ η t)
    (C : ℝ → ℝ → ℝ) (ell : ℝ)
    (hCi : ∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun t => η t * C h t) volume)
    (hClim : Tendsto (fun h : ℝ => ∫ t, η t * C h t) (𝓝[≠] 0) (𝓝 ell))
    (hsec : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tsupport η →
      2 * m t (u t) ((Icc (0 : ℝ) T).indicator Z (t + h) -
        (Icc (0 : ℝ) T).indicator Z t) ≤ e (t + h) - e t + h * C h t) :
    Integrable (fun t => _root_.deriv η t * e t) (timeMeasure T) ∧
    Integrable (fun t => η t * f t (u t) (Z t)) (timeMeasure T) ∧
    (∫ t, _root_.deriv η t * e t ∂timeMeasure T) +
      2 * (∫ t, η t * f t (u t) (Z t) ∂timeMeasure T) + ell = 0 := by
  let R := (Jv.toContinuousLinearMap.prodMap Js.toContinuousLinearMap).range
  have hpR : ∀ᵐ t ∂timeMeasure T, ∀ z ∈ R, p.toFun t z = m t (u t) z := by
    filter_upwards [hp] with t ht
    rintro z ⟨⟨a, b⟩, rfl⟩
    exact ht a b
  have hdR : ∀ᵐ t ∂timeMeasure T, ∀ z ∈ R, p.deriv t z = f t (u t) z := by
    filter_upwards [hd] with t ht
    rintro z ⟨⟨a, b⟩, rfl⟩
    exact ht a b
  have hZR : ∀ᵐ t ∂volume, Z t ∈ R := by
    filter_upwards [hrel] with t ht
    obtain ⟨a, b, hab⟩ := ht
    exact ⟨(a, b), hab⟩
  exact p.chain_identity_of_relative_secant hT R m f u hpR hdR Z hZ hZR e he hc
    η hη hηc hηs hηn C ell hCi hClim hsec


private lemma relative_signed_energy_identity
    {X Y V Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : ℝ} (hT : 0 < T) (Jv : V →ₗᵢ[ℝ] X) (Js : Z →ₗᵢ[ℝ] Y)
    (mass flux : ℝ → (X × Y) →L[ℝ] (X × Y) →L[ℝ] ℝ) (u : ℝ → X × Y)
    (p : timeH1 ((X × Y) →L[ℝ] ℝ) T)
    (hp : ∀ᵐ r ∂timeMeasure T, ∀ v s, p.toFun r (Jv v, Js s) = mass r (u r) (Jv v, Js s))
    (hd : ∀ᵐ r ∂timeMeasure T, ∀ v s, p.deriv r (Jv v, Js s) = flux r (u r) (Jv v, Js s))
    (W : ℝ → X × Y) (hW : MemLp W 2 volume)
    (hrel : ∀ᵐ r ∂volume, ∃ v s, (Jv v, Js s) = W r)
    (EE : ℝ → ℝ) (hEi : Integrable EE volume) (R : ℝ → ℝ) (C : ℝ → ℝ → ℝ)
    (hc : (fun r => mass r (u r) (W r)) =ᵐ[timeMeasure T] EE)
    (hinputs : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      Integrable (fun r => η r * R r) volume ∧
      (∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun r => η r * C h r) volume) ∧
      Tendsto (fun h : ℝ => ∫ r, η r * C h r) (𝓝[≠] 0) (𝓝 (-(∫ r, η r * R r))) ∧
      (∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ r ∂(volume : Measure ℝ), r ∈ tsupport η →
        2 * mass r (u r) ((Icc (0 : ℝ) T).indicator W (r + h) -
          (Icc (0 : ℝ) T).indicator W r) ≤ EE (r + h) - EE r + h * C h r)) :
    Integrable (fun r => flux r (u r) (W r)) (timeMeasure T) ∧
      signedEnergyIdentity T EE (fun r => flux r (u r) (W r)) R := by
  have hder : (fun r => p.deriv r (W r)) =ᵐ[timeMeasure T] fun r => flux r (u r) (W r) := by
    filter_upwards [hd, ae_restrict_of_ae hrel] with r hr hw
    obtain ⟨v, s, he⟩ := hw
    rw [← he]
    exact hr v s
  have hFi : Integrable (fun r => flux r (u r) (W r)) (timeMeasure T) := by
    have hi := integrable_bilinear_of_apply_aestronglyMeasurable
      (fun _ => ContinuousLinearMap.id ℝ ((X × Y) →L[ℝ] ℝ))
      (fun _ _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => le_rfl)
      (Lp.memLp p.deriv) (hW.mono_measure Measure.restrict_le_self)
    exact hi.congr hder
  refine ⟨hFi, ?_⟩
  intro η hη hηc hηs hηn
  obtain ⟨_hi, hCi, hClim, hSec⟩ := hinputs η hη hηc hηs
  have hid := relative_pair_chain hT Jv Js mass flux u p hp hd W hW hrel EE hEi hc
    η hη hηc hηs hηn C _ hCi hClim hSec
  have heq : (∫ r, η r * R r) = ∫ r, η r * R r ∂timeMeasure T := by
    rw [timeMeasure, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [] with r
    by_cases ht : r ∈ Icc (0 : ℝ) T
    · simp only [indicator_of_mem ht]
    · have hz : η r = 0 := image_eq_zero_of_notMem_tsupport (fun hr =>
        ht (Ioo_subset_Icc_self (hηs hr)))
      simp only [indicator_of_notMem ht, hz, zero_mul]
  have hid' := hid.2.2
  rw [heq] at hid'
  linarith only [hid']

private lemma finish_relative_native_energy {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) (hKR : 0 ≤ KR)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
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
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let jv := TensorH1ComplToTensorL2 q 1 0
    let js := scalarH1ToL2 q
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let ms := scalarMetricFamilyMass q g hbRev
    let mass := fun t => (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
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
        (∀ᵐ r ∂ν, ∀ v s, p.toFun r (Jv v, Js s) = mass (pt r) (W r) (Jv v, Js s)) →
        (∀ᵐ r ∂ν, ∀ v s, p.deriv r (Jv v, Js s) = F (pt r) (W r) (Jv v, Js s)) →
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
        (∀ᵐ r ∂volume, ∃ v s, (Jv v, Js s) = Zs r) →
        ((fun r => mass (pt r) (W r) (Zs r)) =ᵐ[ν] EE) →
        ∀ Cₑ : ℝ → ℝ → ℝ,
          (∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
            tsupport η ⊆ Ioo (0 : ℝ) T →
            Integrable (fun r => η r * Rcorr r) volume ∧
            (∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun r => η r * Cₑ h r) volume) ∧
            Tendsto (fun h : ℝ => ∫ r, η r * Cₑ h r)
              (𝓝[≠] 0) (𝓝 (-(∫ r, η r * Rcorr r))) ∧
            (∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ r ∂(volume : Measure ℝ), r ∈ tsupport η →
              2 * mass (pt r) (W r) ((Icc (0 : ℝ) T).indicator Zs (r + h) -
                (Icc (0 : ℝ) T).indicator Zs r) ≤ EE (r + h) - EE r + h * Cₑ h r)) →
        (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
          N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
        ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
          N (σ t) (Ft t (cv t)) x ≤ cs t x := by
  intro _σU q hf hbRev hARev hRRev gf K g ν pt X Jv Js iv is jv js mv ms mass fv es Ft F σ tc
    N L Z hN hL hZ cv cs W p hcv hcs hinit hpos hp hd τ Zs EE Vt Rcorr
    hWmem hEi hRi hWrel hcross Cₑ htime
  obtain ⟨hFi, hweak⟩ := relative_signed_energy_identity hT Jv Js
    (fun r => mass (pt r)) (fun r => F (pt r)) W p hp hd Zs hWmem hWrel
    EE hEi Rcorr Cₑ hcross htime
  exact domination_of_relative_excess (E := E) (I := I) (M := M) (D := D)
    S hS hT hKD hKR hb hA hR hSc N L Z hN hL hZ cv cs W hcv hcs hinit hpos
    hFi hEi hRi hweak

private lemma memLp_pair
    {Ω V W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : Ω → V} {b : Ω → W} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    MemLp (fun t => (a t, b t)) 2 μ := by
  have hh := ((ContinuousLinearMap.inl ℝ V W).comp_memLp' ha).add
    ((ContinuousLinearMap.inr ℝ V W).comp_memLp' hb)
  convert hh using 1
  funext t
  simp

private lemma physical_scalar_difference_nonneg
    (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (k h : TensorH1Compl q 0 0)
    (hh : ∀ᵐ x ∂riemannianVolumeMeasure I M r,
      scalarH1ToL2 r (scalarH1MetricEquiv q r hb h) x ≤
        scalarH1ToL2 r (scalarH1MetricEquiv q r hb k) x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q (k - h) x := by
  have hp : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      scalarH1ToL2 r (scalarH1MetricEquiv q r hb h) x ≤
        scalarH1ToL2 r (scalarH1MetricEquiv q r hb k) x :=
    (volume_ac r q (metricUniformEquivalentOn_symm hb)).ae_le hh
  rw [map_sub]
  filter_upwards [hp, (scalarH1MetricEquiv_ae q r hb h).1,
    (scalarH1MetricEquiv_ae q r hb k).1,
    Lp.coeFn_sub (scalarH1ToL2 q k) (scalarH1ToL2 q h)] with x hx hh hk hs
  rw [hh, hk] at hx
  simpa only [hs, Pi.sub_apply] using sub_nonneg.mpr hx


private def nativeComparisonProfile
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
      (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
        Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
      (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
        TensorH1Compl (S.family.metric c) 0 0)
      (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
        TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let K := Icc (c - T) c
    (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x)))) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0),
      scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let b := scalarH1PosPart q (L (t, a) - k)
      L (t, Z (t, (a, k))) = b ∧
      scalarMetricFamilyEnergy q g hb t b b ≤
        vectorMetricFamilyEnergy q g hb hA t a (Z (t, (a, k))) -
          scalarMetricFamilyEnergy q g hb t k b) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K),
      Measurable τ → ∀ (U : TopologicalSpace.Opens M)
        (a d : Ω → TensorH1Compl q 1 0) (k h : Ω → TensorH1Compl q 0 0),
      MemLp a 2 μ → MemLp d 2 μ → MemLp k 2 μ → MemLp h 2 μ →
      (∀ᵐ r ∂μ, d r ∈ vectorRelativeFormDomain q (U : Set M) ∧
        h r ∈ scalarRelativeFormDomain q (U : Set M)) →
      (∀ᵐ r ∂μ, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (τ r)),
        0 ≤ scalarH1ToL2 (g (τ r))
          (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ∧
        scalarH1ToL2 (g (τ r))
          (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ≤
          scalarH1ToL2 (g (τ r))
            (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x ∧
        N (τ r) (TensorH1ComplToTensorL2 (g (τ r)) 1 0
          (vectorH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property)
            (hA (τ r) (τ r).property) (a r))) x ≤
          scalarH1ToL2 (g (τ r))
            (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x) →
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      let β := fun r => scalarH1PosPart q (L (τ r, a r - d r) - (k r - h r))
      let W := fun r => (Z (τ r, (a r - d r, k r - h r)), -β r)
      MemLp W 2 μ ∧
        ∀ᵐ r ∂μ, ∃ v s,
          (vectorOpenH1Isometry q U v, scalarOpenH1Isometry q U s) = W r) ∧
    let pt := projIcc 0 T hT.le
    let τ : ℝ → K := fun r =>
      ⟨c - pt r, sub_le_sub_left (pt r).property.2 c, sub_le_self c (pt r).property.1⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let J : ℝ → X →L[ℝ] X →L[ℝ] ℝ := fun r =>
      (vectorMetricFamilyMass q g hb hA (τ r)).bilinearComp iv iv +
        (scalarMetricFamilyMass q g hb (τ r)).bilinearComp is is
    let V : ∀ t : K, TensorH1Compl q 1 0 → TensorL2 1 0 (g t) := fun t a =>
      TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
    ∀ u : Lp X 2 (volume : Measure ℝ),
      (∀ᵐ r ∂(volume : Measure ℝ), ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q (u r).2 x) →
      let W : ℝ → X := fun r =>
        (Z (τ r, u r), -scalarH1PosPart q (L (τ r, (u r).1) - (u r).2))
      let G : ℝ × X → ℝ := fun p =>
        let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
        scalarMetricFamilyMass q g hb (τ p.1) b b
      let Eₑ : ℝ → ℝ := fun r => G (r, u r)
      let F : ℝ → ℝ := fun r =>
        -(-2 * vectorL2RicciForm (g (τ r)) (hR (τ r) (τ r).property)
            (V (τ r) (u r).1) (V (τ r) (Z (τ r, u r))) -
          vectorL2ScalarForm (g (τ r)) (hSc (τ r) (τ r).property)
            (V (τ r) (Z (τ r, u r))) (V (τ r) (Z (τ r, u r))))
      let Cₑ : ℝ → ℝ → ℝ := fun h r =>
        (G (r + h, u r) - G (r, u r)) / h -
          2 * ((J (r + h) - J r) (u r) (W (r + h)) / h)
      MemLp W 2 volume ∧ Integrable Eₑ volume ∧ Integrable F volume ∧
        ((fun r => J r (u r) (W r)) =ᵐ[volume] Eₑ) ∧
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
          tsupport η ⊆ Ioo (0 : ℝ) T →
          Integrable (fun r => η r * F r) volume ∧
          (∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun r => η r * Cₑ h r) volume) ∧
          Tendsto (fun h : ℝ => ∫ r, η r * Cₑ h r)
            (𝓝[≠] 0) (𝓝 (-(∫ r, η r * F r))) ∧
          (∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ r ∂(volume : Measure ℝ),
            r ∈ tsupport η →
              2 * J r (u r) ((Icc (0 : ℝ) T).indicator W (r + h) -
                (Icc (0 : ℝ) T).indicator W r) ≤
                  Eₑ (r + h) - Eₑ r + h * Cₑ h r)

private def nativeFullComparisonProfile
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
      (A : ℝ) (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
        Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
      (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
        TensorH1Compl (S.family.metric c) 0 0)
      (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
        TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let K := Icc (c - T) c
    (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x)))) ∧
    Continuous (fun p => scalarH1ToL2 q (L p)) ∧
    @Measurable _ _ (borel _) (borel _) L ∧
    @Measurable _ _ (borel _) (borel _) Z ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0),
      scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      let b := scalarH1PosPart q (L (t, a) - k)
      ‖b‖ ^ 2 + ‖Z (t, (a, k))‖ ^ 2 ≤ A * (‖a‖ ^ 2 + ‖k‖ ^ 2)) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let b := scalarH1PosPart q (L (t, a) - k)
      L (t, Z (t, (a, k))) = b ∧
      vectorMetricFamilyMass q g hb hA t a (Z (t, (a, k))) -
        scalarMetricFamilyMass q g hb t k b = scalarMetricFamilyMass q g hb t b b ∧
      scalarMetricFamilyEnergy q g hb t b b ≤
        vectorMetricFamilyEnergy q g hb hA t a (Z (t, (a, k))) -
          scalarMetricFamilyEnergy q g hb t k b ∧
      ∀ (a' : TensorH1Compl q 1 0) (k' : TensorH1Compl q 0 0),
        let b' := scalarH1PosPart q (L (t, a') - k')
        2 * (vectorMetricFamilyMass q g hb hA t (a' - a) (Z (t, (a, k))) -
          scalarMetricFamilyMass q g hb t (k' - k) b) ≤
            scalarMetricFamilyMass q g hb t b' b' - scalarMetricFamilyMass q g hb t b b) ∧
    (∀ (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let β : K → TensorH1Compl q 0 0 := fun r =>
        scalarH1PosPart q (L (r, a) - k)
      let v : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
        TensorH1ComplToTensorL2 (g r) 1 0
          (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property) a)
      let w : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
        TensorH1ComplToTensorL2 (g r) 1 0
          (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property)
            (Z (r, (a, k))))
      let Q : K → ℝ := fun r =>
        -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
          vectorL2ScalarForm (g r) (hSc r r.property) (w r) (w r)
      (∀ (s t : K),
        IntervalIntegrable (fun r => Q (projIcc (c - T) c (sub_lt_self c hT).le r))
          volume (s : ℝ) (t : ℝ) ∧
        scalarMetricFamilyMass q g hb t (β t) (β t) -
          scalarMetricFamilyMass q g hb s (β s) (β s) =
            ∫ r in (s : ℝ)..(t : ℝ), Q (projIcc (c - T) c (sub_lt_self c hT).le r)) ∧
      ∀ r : K,
        let κ := scalarH1ToL2 (g r) (scalarH1MetricEquiv q (g r) (hb r r.property) k)
        let b := scalarH1ToL2 (g r)
          (scalarH1MetricEquiv q (g r) (hb r r.property) (β r))
        Integrable (fun x => metricScalarAt (g r) x * (κ x * b x))
          (riemannianVolumeMeasure I M (g r)) ∧
        Q r = -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
          vectorL2ScalarForm (g r) (hSc r r.property) (v r) (w r) +
          ∫ x, metricScalarAt (g r) x * (κ x * b x)
            ∂riemannianVolumeMeasure I M (g r)) ∧
    (∀ (s t : K) (a a' : TensorH1Compl q 1 0) (k k' : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k' x) →
      let b := scalarH1PosPart q (L (s, a) - k)
      let b' := scalarH1PosPart q (L (t, a') - k')
      let b₀ := scalarH1PosPart q (L (t, a) - k)
      let z := Z (s, (a, k))
      let z' := Z (t, (a', k'))
      let mv := vectorMetricFamilyMass q g hb hA
      let ms := scalarMetricFamilyMass q g hb
      2 * (mv s a (z' - z) - ms s k (b' - b)) ≤
        (ms t b' b' - ms s b b) + (ms t b₀ b₀ - ms s b b) +
          2 * ((mv s a z' - mv t a z') - (ms s k b' - ms t k b'))) ∧
    (∀ (U : TopologicalSpace.Opens M) (t : K)
      (a d : TensorH1Compl q 1 0) (k h : TensorH1Compl q 0 0),
      d ∈ vectorRelativeFormDomain q (U : Set M) →
      h ∈ scalarRelativeFormDomain q (U : Set M) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        0 ≤ scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ∧
        scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ≤
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x ∧
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)) x ≤
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x) →
      let b := scalarH1PosPart q (L (t, a - d) - (k - h))
      b ∈ scalarRelativeFormDomain q (U : Set M) ∧
        Z (t, (a - d, k - h)) ∈ vectorRelativeFormDomain q (U : Set M)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K),
      Measurable τ → ∀ (U : TopologicalSpace.Opens M)
        (a d : Ω → TensorH1Compl q 1 0) (k h : Ω → TensorH1Compl q 0 0),
      MemLp a 2 μ → MemLp d 2 μ → MemLp k 2 μ → MemLp h 2 μ →
      (∀ᵐ r ∂μ, d r ∈ vectorRelativeFormDomain q (U : Set M) ∧
        h r ∈ scalarRelativeFormDomain q (U : Set M)) →
      (∀ᵐ r ∂μ, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (τ r)),
        0 ≤ scalarH1ToL2 (g (τ r))
          (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ∧
        scalarH1ToL2 (g (τ r))
          (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ≤
          scalarH1ToL2 (g (τ r))
            (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x ∧
        N (τ r) (TensorH1ComplToTensorL2 (g (τ r)) 1 0
          (vectorH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property)
            (hA (τ r) (τ r).property) (a r))) x ≤
          scalarH1ToL2 (g (τ r))
            (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x) →
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      let β := fun r => scalarH1PosPart q (L (τ r, a r - d r) - (k r - h r))
      let W := fun r => (Z (τ r, (a r - d r, k r - h r)), -β r)
      MemLp W 2 μ ∧
        ∀ᵐ r ∂μ, ∃ v s,
          (vectorOpenH1Isometry q U v, scalarOpenH1Isometry q U s) = W r) ∧
    let pt := projIcc 0 T hT.le
    let τ : ℝ → K := fun r =>
      ⟨c - pt r, sub_le_sub_left (pt r).property.2 c, sub_le_self c (pt r).property.1⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let J : ℝ → X →L[ℝ] X →L[ℝ] ℝ := fun r =>
      (vectorMetricFamilyMass q g hb hA (τ r)).bilinearComp iv iv +
        (scalarMetricFamilyMass q g hb (τ r)).bilinearComp is is
    let V : ∀ t : K, TensorH1Compl q 1 0 → TensorL2 1 0 (g t) := fun t a =>
      TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
    ∀ u : Lp X 2 (volume : Measure ℝ),
      (∀ᵐ r ∂(volume : Measure ℝ), ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q (u r).2 x) →
      let W : ℝ → X := fun r =>
        (Z (τ r, u r), -scalarH1PosPart q (L (τ r, (u r).1) - (u r).2))
      let G : ℝ × X → ℝ := fun p =>
        let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
        scalarMetricFamilyMass q g hb (τ p.1) b b
      let Eₑ : ℝ → ℝ := fun r => G (r, u r)
      let F : ℝ → ℝ := fun r =>
        -(-2 * vectorL2RicciForm (g (τ r)) (hR (τ r) (τ r).property)
            (V (τ r) (u r).1) (V (τ r) (Z (τ r, u r))) -
          vectorL2ScalarForm (g (τ r)) (hSc (τ r) (τ r).property)
            (V (τ r) (Z (τ r, u r))) (V (τ r) (Z (τ r, u r))))
      let Cₑ : ℝ → ℝ → ℝ := fun h r =>
        (G (r + h, u r) - G (r, u r)) / h -
          2 * ((J (r + h) - J r) (u r) (W (r + h)) / h)
      MemLp W 2 volume ∧ Integrable Eₑ volume ∧ Integrable F volume ∧
        ((fun r => J r (u r) (W r)) =ᵐ[volume] Eₑ) ∧
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
          tsupport η ⊆ Ioo (0 : ℝ) T →
          Integrable (fun r => η r * F r) volume ∧
          (∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun r => η r * Cₑ h r) volume) ∧
          Tendsto (fun h : ℝ => ∫ r, η r * Cₑ h r)
            (𝓝[≠] 0) (𝓝 (-(∫ r, η r * F r))) ∧
          (∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ r ∂(volume : Measure ℝ),
            r ∈ tsupport η →
              2 * J r (u r) ((Icc (0 : ℝ) T).indicator W (r + h) -
                (Icc (0 : ℝ) T).indicator W r) ≤
                  Eₑ (r + h) - Eₑ r + h * Cₑ h r)

private lemma trim_native_comparison_profile
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
      (A : ℝ) (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
        Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
      (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
        TensorH1Compl (S.family.metric c) 0 0)
      (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
        TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hp : nativeFullComparisonProfile S hT hb hA hR hSc A N L Z) :
    nativeComparisonProfile S hT hb hA hR hSc N L Z := by
  obtain ⟨hN, _hLc, _hLm, _hZm, hL, _hZn, hZ,
    _hvariation, _hsecant, _hrelative, hrelativeLp, htime⟩ := hp
  refine ⟨hN, hL, ?_, hrelativeLp, htime⟩
  intro t a k hk
  exact ⟨(hZ t a k hk).1, (hZ t a k hk).2.2.1⟩

private lemma get_native_comparison_profile
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
 :
    ∃ (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
        Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
      (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
        TensorH1Compl (S.family.metric c) 0 0)
      (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
        TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0),
      nativeComparisonProfile S hT hb hA hR hSc N L Z := by
  have hfull : ∃ A : ℝ, 1 ≤ A ∧ ∃ N L Z,
      nativeFullComparisonProfile S hT hb hA hR hSc A N L Z := by
    apply exists_native_relative_excess_time_inputs.{_, _, _, 0}
      (E := E) (I := I) (M := M) (D := D) (c := c) (T := T) (C := C) (B := B) (R := KR)
      S hS hT hKD hb hA hKR hR hSc
  obtain ⟨A, _hA1, N, L, Z, hp⟩ := hfull
  exact ⟨N, L, Z, trim_native_comparison_profile S hT hb hA hR hSc A N L Z hp⟩


private lemma relative_comparison_for_volume_fields
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let K := Icc (c - T) c
    let gf := S.family.metric
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let jv := TensorH1ComplToTensorL2 q 1 0
    let js := scalarH1ToL2 q
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let ms := scalarMetricFamilyMass q g hbRev
    let es := scalarMetricFamilyEnergy q g hbRev
    let mass := fun t => (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let flux := fun t => (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∀ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) →
    ∀ (a d : ℝ → TensorH1Compl q 1 0)
      (k h : ℝ → TensorH1Compl q 0 0)
      (_ : MemLp a 2 volume) (_ : MemLp d 2 volume)
      (_ : MemLp k 2 volume) (_ : MemLp h 2 volume)
      (p : timeH1 (X →L[ℝ] ℝ) T)
      (cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
      (∀ᵐ r ∂volume, d r ∈ vectorRelativeFormDomain q (U : Set M) ∧
        h r ∈ scalarRelativeFormDomain q (U : Set M)) →
      (∀ᵐ r ∂volume, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        0 ≤ scalarH1ToL2 (g (pt r))
          (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (h r)) x ∧
        scalarH1ToL2 (g (pt r))
          (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (h r)) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (k r)) x ∧
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (a r))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (k r)) x) →
      (∀ᵐ r ∂ν, ∀ v s,
        p.toFun r (Jv v, Js s) = mass (pt r) (a r - d r, k r - h r) (Jv v, Js s)) →
      (∀ᵐ r ∂ν, ∀ v s,
        p.deriv r (Jv v, Js s) = flux (pt r) (a r - d r, k r - h r) (Jv v, Js s)) →
      ((fun r => cv (pt r)) =ᵐ[ν] fun r => jv (a r - d r)) →
      ((fun r => cs (pt r)) =ᵐ[ν] fun r => js (k r - h r)) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N tc (cv ⟨0, le_rfl, hT.le⟩) x ≤ cs ⟨0, le_rfl, hT.le⟩ x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (a r - d r))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (k r - h r)) x)
 := by
  obtain ⟨N₀, L, Z, hN₀, hL, hZ, hrelativeLp, htime⟩ :=
    get_native_comparison_profile S hS hT hKR hKD hb hA hR hSc
  intro _σU q K gf g hf hbRev hARev hRRev ν pt X iv is jv js Jv Js mv fv ms es
    mass flux Ft σ tc N hN a d k h ha hdmem hk hhmem p cv cs hrel hbound hp hd hcv hcs hinit
  have hNN : N = N₀ := by
    funext t
    exact physical_norm_unique (gf t) (N t) (N₀ t) (hN t).1 (hN₀ t).1
      (fun v => Lp.ext (((hN t).2 v).trans ((hN₀ t).2 v).symm))
  rw [← hNN] at hL hrelativeLp
  let τ : ℝ → K := fun r => σ (pt r)
  have hτ : Measurable τ :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)).subtype_mk
      _).measurable
  have hpair := memLp_pair (ha.sub hdmem) (hk.sub hhmem)
  let u : Lp X 2 (volume : Measure ℝ) := hpair.toLp _
  have hu : u =ᵐ[volume] fun r => (a r - d r, k r - h r) := MemLp.coeFn_toLp _
  have hut : u =ᵐ[ν] fun r => (a r - d r, k r - h r) := ae_restrict_of_ae hu
  have hupos : ∀ᵐ r ∂volume, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ js (u r).2 x := by
    filter_upwards [hu, hbound] with r hr hb'
    rw [hr]
    exact physical_scalar_difference_nonneg q (gf (τ r)) (hb (τ r) (τ r).property)
      (k r) (h r) (hb'.mono fun _ hx => hx.2.1)
  let β := fun r => scalarH1PosPart q (L (τ r, (u r).1) - (u r).2)
  let W : ℝ → X := fun r => (Z (τ r, u r), -β r)
  obtain ⟨_hwraw, hwrraw⟩ := hrelativeLp (volume : Measure ℝ) τ hτ U a d k h
    ha hdmem hk hhmem hrel hbound
  have hWrel : ∀ᵐ r ∂volume, ∃ v s, (Jv v, Js s) = W r := by
    filter_upwards [hu, hwrraw] with r hr hw
    simpa only [W, β, hr] using hw
  obtain ⟨hWmem, hEi, hRi, hcross, htimeinputs⟩ := htime u hupos
  let EE := fun r => scalarMetricFamilyMass q gf hb (τ r) (β r) (β r)
  let Vt := fun (t : K) (z : TensorH1Compl q 1 0) =>
    TensorH1ComplToTensorL2 (gf t) 1 0
      (vectorH1MetricEquiv q (gf t) (hb t t.property) (hA t t.property) z)
  let Rcorr := fun r =>
    -(-2 * vectorL2RicciForm (gf (τ r)) (hR (τ r) (τ r).property)
        (Vt (τ r) (u r).1) (Vt (τ r) (Z (τ r, u r))) -
      vectorL2ScalarForm (gf (τ r)) (hSc (τ r) (τ r).property)
        (Vt (τ r) (Z (τ r, u r))) (Vt (τ r) (Z (τ r, u r))))
  have hpu : ∀ᵐ r ∂ν, ∀ v s, p.toFun r (Jv v, Js s) = mass (pt r) (u r) (Jv v, Js s) := by
    filter_upwards [hp, hut] with r hr hu'
    simpa only [hu'] using hr
  have hdu : ∀ᵐ r ∂ν, ∀ v s, p.deriv r (Jv v, Js s) = flux (pt r) (u r) (Jv v, Js s) := by
    filter_upwards [hd, hut] with r hr hu'
    simpa only [hu'] using hr
  have hcvU : (fun r => cv (pt r)) =ᵐ[ν] fun r => jv (u r).1 := by
    filter_upwards [hcv, hut] with r hr hu'
    simpa only [hu'] using hr
  have hcsU : (fun r => cs (pt r)) =ᵐ[ν] fun r => js (u r).2 := by
    filter_upwards [hcs, hut] with r hr hu'
    simpa only [hu'] using hr
  have hdomb :
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
      ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        N (σ t) (Ft t (cv t)) x ≤ cs t x := by
    apply finish_relative_native_energy (E := E) (I := I) (M := M) (D := D)
      S hS hT hKD hKR hb hA hR hSc U N L Z hN hL _
      cv cs u p hcvU hcsU hinit (ae_restrict_of_ae hupos) hpu hdu
      hWmem hEi hRi hWrel (ae_restrict_of_ae hcross) _ htimeinputs
    intro t z b hb'
    exact hZ t z b hb'
  refine ⟨hdomb.1, hdomb.2, ?_⟩
  filter_upwards [hcv, hcs] with r hvr hsr
  have hd' := hdomb.2 (pt r)
  rw [hvr, hsr] at hd'
  have htrans : TensorH1ComplToTensorL2 (g (pt r)) 1 0
      (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
        (hARev (pt r) (pt r).property) (a r - d r)) = Ft (pt r) (jv (a r - d r)) :=
    congrArg (fun F => F (a r - d r))
      (vectorH1MetricEquiv_toL2 q (g (pt r)) (hbRev (pt r) (pt r).property)
        (hARev (pt r) (pt r).property))
  filter_upwards [hd', (scalarH1MetricEquiv_ae q (g (pt r))
    (hbRev (pt r) (pt r).property) (k r - h r)).2] with x hx hs
  simpa only [htrans, hs] using hx

/-- The native relative equations propagate comparison for actual vector differences. -/
theorem native_nested_vector_comparison_of_weak_data
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let K := Icc (c - T) c
    let gf := S.family.metric
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let jv := TensorH1ComplToTensorL2 q 1 0
    let js := scalarH1ToL2 q
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let ms := scalarMetricFamilyMass q g hbRev
    let es := scalarMetricFamilyEnergy q g hbRev
    let mass := fun t => (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let flux := fun t => (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∀ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) →
    ∀ (a d : timeL2 (TensorH1Compl q 1 0) T)
      (k h : timeL2 (TensorH1Compl q 0 0) T)
      (p : timeH1 (X →L[ℝ] ℝ) T)
      (cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
      (∀ᵐ r ∂ν, d r ∈ vectorRelativeFormDomain q (U : Set M) ∧
        h r ∈ scalarRelativeFormDomain q (U : Set M)) →
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        0 ≤ scalarH1ToL2 (g (pt r))
          (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (h r)) x ∧
        scalarH1ToL2 (g (pt r))
          (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (h r)) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (k r)) x ∧
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (a r))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (k r)) x) →
      (∀ᵐ r ∂ν, ∀ v s,
        p.toFun r (Jv v, Js s) = mass (pt r) (a r - d r, k r - h r) (Jv v, Js s)) →
      (∀ᵐ r ∂ν, ∀ v s,
        p.deriv r (Jv v, Js s) = flux (pt r) (a r - d r, k r - h r) (Jv v, Js s)) →
      ((fun r => cv (pt r)) =ᵐ[ν] fun r => jv (a r - d r)) →
      ((fun r => cs (pt r)) =ᵐ[ν] fun r => js (k r - h r)) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N tc (cv ⟨0, le_rfl, hT.le⟩) x ≤ cs ⟨0, le_rfl, hT.le⟩ x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (a r - d r))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (k r - h r)) x)
 := by
  intro _σU q K gf g hf hbRev hARev hRRev ν pt X iv is jv js Jv Js mv fv ms es
    mass flux Ft σ tc N hN a d k h p cv cs hrel hbound hp hd hcv hcs hinit
  let aa : ℝ → TensorH1Compl q 1 0 := (Icc (0 : ℝ) T).indicator a
  let dd : ℝ → TensorH1Compl q 1 0 := (Icc (0 : ℝ) T).indicator d
  let kk : ℝ → TensorH1Compl q 0 0 := (Icc (0 : ℝ) T).indicator k
  let hh : ℝ → TensorH1Compl q 0 0 := (Icc (0 : ℝ) T).indicator h
  have haa : MemLp aa 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp a)
  have hdd : MemLp dd 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp d)
  have hkk : MemLp kk 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp k)
  have hhh : MemLp hh 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp h)
  let τ : ℝ → K := fun r => σ (pt r)
  have hrel₀ : ∀ᵐ r ∂volume, dd r ∈ vectorRelativeFormDomain q (U : Set M) ∧
      hh r ∈ scalarRelativeFormDomain q (U : Set M) := by
    have hr := (ae_restrict_iff' measurableSet_Icc).mp hrel
    filter_upwards [hr] with r hr
    by_cases ht : r ∈ Icc (0 : ℝ) T
    · simpa only [dd, hh, indicator_of_mem ht] using hr ht
    · simp only [dd, hh, indicator_of_notMem ht, Submodule.zero_mem, and_self]
  have hb₀ : ∀ᵐ r ∂volume, ∀ᵐ x ∂riemannianVolumeMeasure I M (gf (τ r)),
      0 ≤ scalarH1ToL2 (gf (τ r))
        (scalarH1MetricEquiv q (gf (τ r)) (hb (τ r) (τ r).property) (hh r)) x ∧
      scalarH1ToL2 (gf (τ r))
        (scalarH1MetricEquiv q (gf (τ r)) (hb (τ r) (τ r).property) (hh r)) x ≤
        scalarH1ToL2 (gf (τ r))
          (scalarH1MetricEquiv q (gf (τ r)) (hb (τ r) (τ r).property) (kk r)) x ∧
      N (τ r) (TensorH1ComplToTensorL2 (gf (τ r)) 1 0
        (vectorH1MetricEquiv q (gf (τ r)) (hb (τ r) (τ r).property)
          (hA (τ r) (τ r).property) (aa r))) x ≤
        scalarH1ToL2 (gf (τ r))
          (scalarH1MetricEquiv q (gf (τ r)) (hb (τ r) (τ r).property) (kk r)) x := by
    have hbb := (ae_restrict_iff' measurableSet_Icc).mp hbound
    filter_upwards [hbb] with r hr
    by_cases ht : r ∈ Icc (0 : ℝ) T
    · simpa only [aa, hh, kk, indicator_of_mem ht] using hr ht
    · have hNz : N (τ r) 0 = 0 := norm_eq_zero.mp
        (((physical_norm_properties (gf (τ r)) (N (τ r)) (hN (τ r)).1
          (hN (τ r)).2) 0).1.trans (norm_zero))
      simp only [aa, hh, kk, indicator_of_notMem ht, map_zero, hNz]
      filter_upwards [Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M (gf (τ r)))] with x hx
      simp only [hx, Pi.zero_apply, le_refl, and_self]
  have haeq : aa =ᵐ[ν] a := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact indicator_of_mem hr _
  have hdeq : dd =ᵐ[ν] d := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact indicator_of_mem hr _
  have hkeq : kk =ᵐ[ν] k := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact indicator_of_mem hr _
  have hheq : hh =ᵐ[ν] h := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact indicator_of_mem hr _
  have hp₀ : ∀ᵐ r ∂ν, ∀ v s,
      p.toFun r (Jv v, Js s) = mass (pt r) (aa r - dd r, kk r - hh r) (Jv v, Js s) := by
    filter_upwards [hp, haeq, hdeq, hkeq, hheq] with r hr ha' hd' hk' hh'
    simpa only [ha', hd', hk', hh'] using hr
  have hd₀ : ∀ᵐ r ∂ν, ∀ v s,
      p.deriv r (Jv v, Js s) = flux (pt r) (aa r - dd r, kk r - hh r) (Jv v, Js s) := by
    filter_upwards [hd, haeq, hdeq, hkeq, hheq] with r hr ha' hd' hk' hh'
    simpa only [ha', hd', hk', hh'] using hr
  have hcv₀ : (fun r => cv (pt r)) =ᵐ[ν] fun r => jv (aa r - dd r) := by
    filter_upwards [hcv, haeq, hdeq] with r hr ha' hd'
    simpa only [ha', hd'] using hr
  have hcs₀ : (fun r => cs (pt r)) =ᵐ[ν] fun r => js (kk r - hh r) := by
    filter_upwards [hcs, hkeq, hheq] with r hr hk' hh'
    simpa only [hk', hh'] using hr
  obtain ⟨hq, hg, ht⟩ := relative_comparison_for_volume_fields S hS hT hKR hKD hb hA hR hSc U
    N hN aa dd kk hh haa hdd hkk hhh p cv cs hrel₀ hb₀ hp₀ hd₀ hcv₀ hcs₀ hinit
  refine ⟨hq, hg, ?_⟩
  filter_upwards [ht, haeq, hdeq, hkeq, hheq] with r hr ha' hd' hk' hh'
  simpa only [ha', hd', hk', hh'] using hr

end DifferentialGeometry.PDE.RicciFlow
