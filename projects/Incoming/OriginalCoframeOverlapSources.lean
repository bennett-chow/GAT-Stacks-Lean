/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalCompletedCoframeSources
import RicciFlow.Analysis.Sobolev.CoframeRepresentativeOverlap
import RicciFlow.Analysis.Sobolev.CompletedCoframeContraction
import RicciFlow.Geometry.Manifold.NativeChartVectorReconstruction
import RicciFlow.Analysis.Sobolev.NativeCoupledSmooth
import RicciFlow.Analysis.Sobolev.NativeCoupledInteriorJets
import RicciFlow.Analysis.Sobolev.NativeCoupledJetStep
import RicciFlow.Analysis.Sobolev.NormalizedSpatialSourceJets
import RicciFlow.Analysis.Sobolev.FirstOrderSourceJets
import RicciFlow.Analysis.Sobolev.NativeNormalizedCoupling
import RicciFlow.Analysis.Sobolev.NativeMetricJetEstimate
import RicciFlow.Analysis.Sobolev.SecondWeakJetAssembly
import RicciFlow.Analysis.Sobolev.WeightedSecondTimeDerivative
import RicciFlow.Analysis.Sobolev.NativeScalarTemporalDerivative
import RicciFlow.Analysis.Sobolev.NativeMetricWeightedTemporalBootstrap
import RicciFlow.Analysis.Sobolev.FiniteSourceTimeDerivative
import RicciFlow.Analysis.Sobolev.WeightedThirdDerivativeTransport
import RicciFlow.Analysis.Sobolev.NativeScalarThirdDerivative
import RicciFlow.Analysis.Sobolev.FirstOrderSpatialSource
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedSpatialHessian
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalFirstOrderSystem
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalLocalizedJets
import RicciFlow.Analysis.Sobolev.CoordinateH1Localization
import RicciFlow.Analysis.Sobolev.ReferenceChartForcing
import RicciFlow.Analysis.Sobolev.ScalarChartDirectional
import RicciFlow.Analysis.Sobolev.CoordinateH1MetricTransport
import RicciFlow.Analysis.Sobolev.MovingFrameForcingCoefficients
import RicciFlow.Analysis.Sobolev.CompletedFrameForcing
import RicciFlow.Analysis.Sobolev.ScalarH1Directional
import RicciFlow.Analysis.Sobolev.LocalFrameForcing
import RicciFlow.Analysis.Sobolev.CompactFrameForcing
import RicciFlow.Geometry.Manifold.CompactChartFrame
import RicciFlow.Analysis.Sobolev.CompactVectorForcingLeibniz
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateFirstJet
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateInterior
import RicciFlow.Analysis.Sobolev.NativeCompactCoordinateCoframe
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarInteriorRegularity
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization
import RicciFlow.Analysis.Sobolev.NativeScalarChartSpacetime
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalScalarSpacetime
import RicciFlow.Analysis.Sobolev.NativeScalarChartGreen
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorSpacetimeEquation

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace MovingForcingConsumers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open private canonicalContractionApplication from OriginalInverseMassContractionSources
open private canonicalGeneratorForcingApplication from OriginalGeneratorForcingSources

open private canonicalChartGreenApplication from OriginalChartGreenSources

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open private canonicalScalarChartSpacetimeApplication from OriginalScalarChartSources

open private canonicalScalarNormalizedChartApplication from OriginalNormalizedChartSources

open private canonicalScalarInteriorApplication from OriginalScalarInteriorSources

open private originalCarrierCoframes from OriginalCoordinateCoframeSources

open private originalCarrierForcingLeibniz from OriginalForcingLeibnizSources

open private originalCarrierCompactFrames from OriginalCompactCoordinateFrameSources

open private originalCarrierFrameForcing from OriginalFrameForcingSources

open private originalCarrierLocalForcing from OriginalLocalFrameForcingSources

open private originalCarrierScalarDirectional from OriginalScalarDirectionalSources

open private originalCarrierCompletedForcing from OriginalCompletedFrameForcingSources

open private originalCarrierMovingCoefficients from OriginalMovingFrameCoefficientSources

open private canonicalCoordinateTransport from OriginalCoordinateMetricTransportSources

open private originalCarrierChartDirectional from OriginalChartDirectionalSources

open private originalCarrierReferenceForcing from OriginalReferenceChartForcingSources

open private originalCarrierCoordinateLocalization from OriginalCoordinateLocalizationSources

open private canonicalSpatialHessianApplication from OriginalCanonicalSpatialHessianSources

open private canonicalFirstOrderSpatialSourceApplication from OriginalFirstOrderSpatialSourceSources
open private reversedInterval reversed_metric_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

open private originalCarrierWeightedInterior from OriginalWeightedMetricInteriorSources

open private originalCarrierWeightedSpatialBootstrap from OriginalWeightedSpatialBootstrapSources
open private canonicalNativeScalarThirdApplication from OriginalNativeScalarThirdSources
open private canonicalWeightedThirdApplication from OriginalWeightedThirdTransportSources
open private canonicalSourceTimeApplication from OriginalCoupledSourceTimeSources

open private originalCarrierWeightedTemporalBootstrap from OriginalWeightedTemporalBootstrapSources
open private canonical_slab_nonempty from OriginalCanonicalSpatialHessianSources
open private smallerLp smallerLp_coeFn smallerLp_norm inner_product_measure
  product_weak_derivative_restrict product_weak_derivative_congr productJetNormSq_nonneg from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

open private canonicalNativeScalarTemporalApplication from OriginalNativeScalarTemporalSources
open private canonicalWeightedSecondTimeApplication from OriginalWeightedSecondTimeSources
open private canonicalSecondJetApplication from OriginalCanonicalSecondJetSources

open private originalCarrierMetricJets from OriginalNativeMetricJetsSources
open private same_chart_weighted_jet from OriginalWeightedThirdTransportSources
open private reversed_chart_coefficient chart_source_identification from
  OriginalFirstOrderSpatialSourceSources
open private native_chart_coefficients coefficient_jet_smooth coefficient_jet_bounded_on_cylinder
  product_measure_ae_interior product_weak_derivative_of_slice scalarLpMultiplier
  scalarLpMultiplier_coeFn weighted_chart_equation_restrict from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private density_chart_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateFirstJet
open private physical_weighted_equation restrict_weak_lp from
  RicciFlow.Analysis.Sobolev.NativeScalarThirdDerivative

open private canonicalNativeCouplingApplication from OriginalNativeNormalizedCouplingSources

open private originalCarrierSourceJets from OriginalFirstOrderSourceJetsSources

open private originalCarrierNormalizedSpatialJets from OriginalNormalizedSpatialSourceJetsSources

open private originalCarrierCoupledJetStep from OriginalNativeCoupledJetStepSources

open private originalCarrierCoupledInteriorJets from OriginalNativeCoupledInteriorJetsSources
open private restricted_native_chart from OriginalNativeNormalizedCouplingSources
open private native_chart_coefficients coefficient_jet_bounded_on_cylinder
  normalized_chart_equation_restrict NormalizedChartEquation from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

open private canonicalNativeSmoothApplication from OriginalNativeCoupledSmoothSources

open private canonicalChartVectorApplication from OriginalNativeChartVectorSources

open private originalCarrierCoframeContractions canonicalCoframeContractionApplication from
  OriginalCompletedCoframeSources
open private ae_on_chart_of_ae_inverse from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryInteriorRegularity

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma chart_frame_spans (q : SmoothRiemannianMetric I M) (α : M) (O O₀ : Set Eucl)
    (hcf : nativeCompactCoordinateCoframeContract q α O O₀)
    (hf : Geometry.compactChartFrameContract (I := I) α hcf.choose) :
    let ξ := fun i : Fin (Module.finrank ℝ E) =>
      Chart.chartPullback I α (fun y : Eucl => hcf.choose y * y i)
    ∀ x ∈ (extChartAt I α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O₀,
      ∀ v : TangentSpace I x, v = ∑ j, mvfderiv I (ξ j) x v • (hf.choose j).val x := by
  intro ξ x hx
  let y := toEuclidean (extChartAt I α x)
  let κ := fun z : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm z)
  have hy : y ∈ O₀ := hx.2
  have hyt : y ∈ Chart.chartTargetEuclid (I := I) α :=
    ⟨extChartAt I α x, (extChartAt I α).map_source hx.1, rfl⟩
  have hκ : κ y = x := by
    change (extChartAt I α).symm ((toEuclidean (E := E)).symm
      (toEuclidean (extChartAt I α x))) = x
    rw [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I α).left_inv hx.1]
  have hη : hcf.choose y = 1 :=
    (show hcf.choose =ᶠ[𝓝 y] (fun _ => 1) from
      hcf.choose_spec.2.2.2.1 y (subset_closure hy)).eq_of_nhds
  have hframe (j) : (hf.choose j).val (κ y) = chartBasisVecFiber (I := I) α j (κ y) := by
    have hh := hf.choose_spec.2.2.1 y hyt j
    change (hf.choose j).val (κ y) = hcf.choose y • chartBasisVecFiber (I := I) α j (κ y) at hh
    exact hh.trans (by rw [hη, one_smul])
  have hs : ∀ v : TangentSpace I (κ y),
      v = ∑ j, mvfderiv I (ξ j) (κ y) v • (hf.choose j).val (κ y) := by
    intro v
    have hh := hcf.choose_spec.2.2.2.2.2.2.2 y hy v
    simp only [inner_gradFun] at hh
    change v = ∑ j, mvfderiv I (ξ j) (κ y) v • chartBasisVecFiber (I := I) α j (κ y) at hh
    simpa only [hframe] using hh
  exact hκ ▸ hs

private def canonicalChartOverlapApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  ∀ V : O,
    let qV := q.restrictOpen V.val
    ∀ (α : V.val) (Ω : Set Eucl) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
      (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α),
    ∀ (a b : ℝ), 0 < a → a < b → b < T →
    ∀ (Ω₀ : Set Eucl), IsOpen Ω₀ → ∀ hΩ₀Ω : closure Ω₀ ⊆ Ω,
    let hcf := native_compact_coordinate_coframe qV α hΩ hΩc hΩs hΩ₀Ω
    let η := hcf.choose
    let ξ := fun i : Fin (Module.finrank ℝ E) =>
      Chart.chartPullback I α (fun y : Eucl => η y * y i)
    let hξ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (ξ i) := fun i => (hcf.choose_spec.2.2.2.2.1 i).1
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    ∀ (s t : ℝ), a < s → s < t → t < b →
    ∀ (Ω₁ Ω₂ : Set Eucl), IsOpen Ω₁ → closure Ω₁ ⊆ Ω₀ →
      IsOpen Ω₂ → closure Ω₂ ⊆ Ω₁ →
    ∀ (u w : ℝ), s < u → u < w → w < t →
    ∀ (Ω₃ : Set Eucl), IsOpen Ω₃ → closure Ω₃ ⊆ Ω₂ →
    let W₃ := (extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' Ω₃
    ∃ (B : Fin (Module.finrank ℝ E) → ℝ) (hB : ∀ i, 0 ≤ B i)
      (hb : ∀ i x,
        Real.sqrt (qV.inner x (gradFun qV (ξ i) x) (gradFun qV (ξ i) x)) ≤ B i),
      ∀ Z : Test, ∃ Y : ℝ → ∀ x : V.val, TangentSpace I x,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
          (fun p : ℝ × V.val => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I V.val)) (Ioo u w ×ˢ W₃) ∧
        (∀ i, ∀ᵐ r ∂volume.restrict (Icc u w),
          (fun y => qV.inner (κ y) (gradFun qV (ξ i) (κ y)) (Y r (κ y)))
            =ᵐ[volume.restrict Ω₃] fun y =>
              vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
                (hc.choose V Z (pt r)) (κ y)) ∧
        (∀ᵐ r ∂volume.restrict (Ioo u w),
          ∀ᵐ x ∂(riemannianVolumeMeasure I V.val qV).restrict W₃,
            ∀ i, qV.inner x (gradFun qV (ξ i) x) (Y r x) =
              vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
                (hc.choose V Z (pt r)) x) ∧
        ∀ (m : ℕ)
          (F : Fin m → compactlySupportedSmoothTangentSections (I := I) (M := V.val))
          (ψ : Fin m → C^∞⟮I, V.val; ℝ⟯) (W' : Set V.val), IsOpen W' →
          (∀ x ∈ W', ∀ v : TangentSpace I x,
            v = ∑ j, mvfderiv I (ψ j) x v • (F j).val x) →
          ∀ (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
            (hbC : ∀ i x,
              Real.sqrt (qV.inner x (gradFun qV (ψ i) x) (gradFun qV (ψ i) x)) ≤ C i)
            (A' : Set ℝ), IsOpen A' →
            ∀ Y' : ℝ → ∀ x : V.val, TangentSpace I x,
              ContinuousOn (fun p : ℝ × V.val =>
                (⟨p.2, Y' p.1 p.2⟩ : TangentBundle I V.val)) (A' ×ˢ W') →
              (∀ᵐ r ∂volume.restrict A',
                ∀ᵐ x ∂(riemannianVolumeMeasure I V.val qV).restrict W',
                  ∀ i, qV.inner x (gradFun qV (ψ i) x) (Y' r x) =
                    vectorL2GradientContraction qV (ψ i) (ψ i).contMDiff (C i) (hC i) (hbC i)
                      (hc.choose V Z (pt r)) x) →
              ∀ r ∈ Ioo u w ∩ A', ∀ x ∈ W₃ ∩ W', Y r x = Y' r x

set_option maxHeartbeats 400000 in
-- Retained completed default-limit failure in consumer-v01.
private theorem canonical_chart_overlap {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hsource : canonicalChartVectorApplication S k hT ht) :
    canonicalChartOverlapApplication S k hT ht := by
  classical
  unfold canonicalChartOverlapApplication
  intro q O inst Test hc pt V qV α Ω hΩ hΩc hΩs a b ha hab hb
    Ω₀ hΩ₀ hΩ₀Ω hcf η ξ hξ κ s t has hst htb Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀
    hΩ₂ hΩ₂Ω₁ u w hsu huw hwt Ω₃ hΩ₃ hΩ₃Ω₂ W₃
  have hresult := hsource V α Ω hΩ hΩc hΩs a b ha hab hb Ω₀ hΩ₀ hΩ₀Ω s t has hst htb
      Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ u w hsu huw hwt Ω₃ hΩ₃ hΩ₃Ω₂
  obtain ⟨hf, Γ, A, hΓ, hA, hm, ha₀, hb₀, B, hB, hbound, N, hN, hdata⟩ := hresult
  refine ⟨B, hB, hbound, ?_⟩
  intro Z
  have hz := hdata Z
  obtain ⟨Vsm, hv, hθv, hid, hpde, hjets, Y, hY, hYpair, hYae, hYunique⟩ := hz
  have hW₃ : IsOpen W₃ :=
    isOpen_extChartAt_preimage' α (hΩ₃.preimage (toEuclidean (E := E)).continuous)
  have h30 : Ω₃ ⊆ Ω₀ := subset_closure.trans
    (hΩ₃Ω₂.trans (subset_closure.trans (hΩ₂Ω₁.trans (subset_closure.trans hΩ₁Ω₀))))
  have h3Ω : closure Ω₃ ⊆ Ω := hΩ₃Ω₂.trans
    (subset_closure.trans (hΩ₂Ω₁.trans
      (subset_closure.trans (hΩ₁Ω₀.trans (subset_closure.trans hΩ₀Ω)))))
  have hphys : ∀ᵐ r ∂volume.restrict (Ioo u w),
      ∀ᵐ x ∂(riemannianVolumeMeasure I V.val qV).restrict W₃,
        ∀ i, qV.inner x (gradFun qV (ξ i) x) (Y r x) =
          vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hbound i)
            (hc.choose V Z (pt r)) x := by
    have hall := ae_all_iff.mpr hYae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hall] with r hr
    apply ae_on_chart_of_ae_inverse qV α hΩ₃.measurableSet
      (hΩc.of_isClosed_subset isClosed_closure (h3Ω.trans subset_closure))
      (h3Ω.trans (subset_closure.trans hΩs)) hW₃.measurableSet inter_subset_left
      (fun x hx => hx.2)
    exact ae_all_iff.mpr hr
  refine ⟨Y, hY, hYae, hphys, ?_⟩
  intro m F ψ W' hW' hspan' C hC hbC A' hA' Y' hY' heY'
  let ξs : Fin (Module.finrank ℝ E) → C^∞⟮I, V.val; ℝ⟯ :=
    fun i => ⟨ξ i, hξ i⟩
  have hspan : ∀ x ∈ W₃, ∀ v : TangentSpace I x,
      v = ∑ j, mvfderiv I (ξs j) x v • (hf.choose j).val x := by
    intro x hx
    exact chart_frame_spans qV α Ω Ω₀ hcf hf x ⟨hx.1, h30 hx.2⟩
  have hcompare := coframe_representative_overlap qV (Module.finrank ℝ E) m
    hf.choose F ξs ψ W₃ W' hW₃ hW' hspan hspan'
  exact hcompare B hB hbound C hC hbC (Ioo u w) A' isOpen_Ioo hA'
    (fun r => hc.choose V Z (pt r)) Y Y' hY.continuousOn hY' hphys heY'

theorem original_unit_sources_coframe_overlap {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)) →
    (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1 →
    ∃ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      ∃ hw : nativeCanonicalVectorWeakEquationContract S k hT ht,
        nativeCanonicalVectorSpacetimeEquationContract S k hT ht hw ∧
        canonicalContractionApplication S k hT ht ∧
        canonicalGeneratorForcingApplication S k hT ht ∧
        canonicalChartGreenApplication (c := c) S hT ∧
        nativeCanonicalScalarSpacetimeContract S k hT ht ∧
        canonicalScalarChartSpacetimeApplication S k hT ht ∧
        canonicalScalarNormalizedChartApplication S k hT ht ∧
        canonicalScalarInteriorApplication S k hT ht ∧
        originalCarrierCoframes S c ∧
        nativeCanonicalCoordinateInteriorContract S k hT ht ∧
        nativeCanonicalCoordinateFirstJetContract S k hT ht ∧
        originalCarrierForcingLeibniz S ∧
        originalCarrierCompactFrames S c ∧
        originalCarrierFrameForcing S c ∧
        originalCarrierLocalForcing S c ∧
        originalCarrierScalarDirectional S ∧
        originalCarrierCompletedForcing S c ∧
        originalCarrierMovingCoefficients S c ∧
        canonicalCoordinateTransport S k hT ht hw ∧
        originalCarrierChartDirectional S c ∧
        originalCarrierReferenceForcing S c ∧
        originalCarrierCoordinateLocalization S c ∧
        nativeCanonicalLocalizedJetContract S k hT ht ∧
        nativeCanonicalFirstOrderSystemContract S k hT ht ∧
        canonicalSpatialHessianApplication S k hT ht ∧
        canonicalFirstOrderSpatialSourceApplication S k hT ht ∧
        originalCarrierWeightedInterior S c ∧
        originalCarrierWeightedSpatialBootstrap S c ∧
        canonicalNativeScalarThirdApplication S k hT ht ∧
        canonicalWeightedThirdApplication S k hT ht ∧
        canonicalSourceTimeApplication S k hT ht ∧
        originalCarrierWeightedTemporalBootstrap S c ∧
        canonicalNativeScalarTemporalApplication S k hT ht ∧
        canonicalWeightedSecondTimeApplication S k hT ht ∧
        canonicalSecondJetApplication S k hT ht ∧
        originalCarrierMetricJets S c ∧
        canonicalNativeCouplingApplication S k hT ht ∧
        originalCarrierSourceJets S c ∧
        originalCarrierNormalizedSpatialJets S c ∧
        originalCarrierCoupledJetStep S c ∧
        originalCarrierCoupledInteriorJets S c ∧
        canonicalNativeSmoothApplication S k hT ht ∧
        canonicalChartVectorApplication S k hT ht ∧
        originalCarrierCoframeContractions S c ∧
        canonicalCoframeContractionApplication S k hT ht ∧
        canonicalChartOverlapApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_completed_coframe S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets,
    hcoupledStep, hcoupledInterior, hsmooth, hchartVector, hcoframe, hcanonical⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets, hcoupledStep,
    hcoupledInterior, hsmooth, hchartVector, hcoframe, hcanonical,
    canonical_chart_overlap S k hT ht hchartVector⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_coframe_overlap))
end MovingForcingConsumers
