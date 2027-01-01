/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalCoframeOverlapSources
import RicciFlow.Geometry.Manifold.SmoothTangentGluing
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

open private canonicalChartOverlapApplication chart_frame_spans from OriginalCoframeOverlapSources

private structure SmoothRowPatch (q : SmoothRiemannianMetric I M) (row : ℝ → TensorL2 1 0 q) where
  timeSet : Set ℝ
  spaceSet : Set M
  time_open : IsOpen timeSet
  space_open : IsOpen spaceSet
  field : ℝ → ∀ x : M, TangentSpace I x
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : ℝ × M => (⟨p.2, field p.1 p.2⟩ : TangentBundle I M)) (timeSet ×ˢ spaceSet)
  frame : Fin (Module.finrank ℝ E) → compactlySupportedSmoothTangentSections (I := I) (M := M)
  coframe : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯
  bound : Fin (Module.finrank ℝ E) → ℝ
  bound_nonneg : ∀ i, 0 ≤ bound i
  gradient_le : ∀ i x,
    Real.sqrt (q.inner x (gradFun q (coframe i) x) (gradFun q (coframe i) x)) ≤ bound i
  span : ∀ x ∈ spaceSet, ∀ v : TangentSpace I x,
    v = ∑ i, mvfderiv I (coframe i) x v • (frame i).val x
  represents : ∀ᵐ t ∂volume.restrict timeSet,
    ∀ᵐ x ∂(riemannianVolumeMeasure I M q).restrict spaceSet,
      ∀ i, q.inner x (gradFun q (coframe i) x) (field t x) =
        vectorL2GradientContraction q (coframe i) (coframe i).contMDiff (bound i)
          (bound_nonneg i) (gradient_le i) (row t) x

private def canonicalSmoothInteriorApplication {D : RealTimeInterval}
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
  ∀ (V : O) (Z : Test),
    let row := fun r => hc.choose V Z (pt r)
    let P := SmoothRowPatch (q.restrictOpen V.val) row
    (∀ r ∈ Ioo (0 : ℝ) T, ∀ x : V.val, ∃ p : P, r ∈ p.timeSet ∧ x ∈ p.spaceSet) ∧
    Geometry.smoothTangentGluingContract (Ioo (0 : ℝ) T)
      (fun p : P => p.timeSet) (fun p : P => p.spaceSet) (fun p : P => p.field)

private theorem canonical_smooth_interior {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hsource : canonicalChartOverlapApplication S k hT ht) :
    canonicalSmoothInteriorApplication S k hT ht := by
  classical
  unfold canonicalSmoothInteriorApplication
  intro q O inst Test hc pt V Z row P
  let qV := q.restrictOpen V.val
  have hcover : ∀ r ∈ Ioo (0 : ℝ) T, ∀ x : V.val,
      ∃ p : P, r ∈ p.timeSet ∧ x ∈ p.spaceSet := by
    intro r hr x
    obtain ⟨a, ha, har⟩ := exists_between hr.1
    obtain ⟨b, hrb, hb⟩ := exists_between hr.2
    obtain ⟨s, has, hsr⟩ := exists_between har
    obtain ⟨t, hrt, htb⟩ := exists_between hrb
    obtain ⟨u, hsu, hur⟩ := exists_between hsr
    obtain ⟨w, hrw, hwt⟩ := exists_between hrt
    let y₀ := toEuclidean (extChartAt I x x)
    have hy₀ : y₀ ∈ Chart.chartTargetEuclid (I := I) x :=
      ⟨extChartAt I x x, (extChartAt I x).map_source (mem_extChartAt_source x), rfl⟩
    obtain ⟨Ω, hΩ, hxΩ, hΩs, hΩc⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton : IsCompact {y₀}) (Chart.chartTargetEuclid_isOpen (I := I) x)
      (singleton_subset_iff.mpr hy₀)
    obtain ⟨Ω₀, hΩ₀, hx₀, hΩ₀Ω, _hΩ₀c⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton : IsCompact {y₀}) hΩ hxΩ
    obtain ⟨Ω₁, hΩ₁, hx₁, hΩ₁Ω₀, _hΩ₁c⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton : IsCompact {y₀}) hΩ₀ hx₀
    obtain ⟨Ω₂, hΩ₂, hx₂, hΩ₂Ω₁, _hΩ₂c⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton : IsCompact {y₀}) hΩ₁ hx₁
    obtain ⟨Ω₃, hΩ₃, hx₃, hΩ₃Ω₂, _hΩ₃c⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton : IsCompact {y₀}) hΩ₂ hx₂
    have hresult := hsource V x Ω hΩ hΩc hΩs a b ha (har.trans hrb) hb Ω₀ hΩ₀ hΩ₀Ω
      s t has (hsr.trans hrt) htb Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁
      u w hsu (hur.trans hrw) hwt Ω₃ hΩ₃ hΩ₃Ω₂
    obtain ⟨B, hB, hbB, hdata⟩ := hresult
    have hz := hdata Z
    obtain ⟨Y, hY, _hchart, hphys, _hcompare⟩ := hz
    let hcf := native_compact_coordinate_coframe qV x hΩ hΩc hΩs hΩ₀Ω
    let ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, V.val; ℝ⟯ := fun i =>
      ⟨Chart.chartPullback I x (fun y : Eucl => hcf.choose y * y i),
        (hcf.choose_spec.2.2.2.2.1 i).1⟩
    let hf := Geometry.compact_chart_frame x hcf.choose hcf.choose_spec.1 hcf.choose_spec.2.1
      (hcf.choose_spec.2.2.1.trans (subset_closure.trans hΩs))
    let W₃ := (extChartAt I x).source ∩
      (fun z => toEuclidean (extChartAt I x z)) ⁻¹' Ω₃
    have hW₃ : IsOpen W₃ :=
      isOpen_extChartAt_preimage' x (hΩ₃.preimage (toEuclidean (E := E)).continuous)
    have h30 : Ω₃ ⊆ Ω₀ := subset_closure.trans
      (hΩ₃Ω₂.trans (subset_closure.trans (hΩ₂Ω₁.trans (subset_closure.trans hΩ₁Ω₀))))
    have hspan : ∀ z ∈ W₃, ∀ v : TangentSpace I z,
        v = ∑ j, mvfderiv I (ξ j) z v • (hf.choose j).val z := by
      intro z hz
      exact chart_frame_spans qV x Ω Ω₀ hcf hf z ⟨hz.1, h30 hz.2⟩
    let patch : P :=
      { timeSet := Ioo u w
        spaceSet := W₃
        time_open := isOpen_Ioo
        space_open := hW₃
        field := Y
        smooth := hY
        frame := hf.choose
        coframe := ξ
        bound := B
        bound_nonneg := hB
        gradient_le := hbB
        span := hspan
        represents := hphys }
    exact ⟨patch, ⟨hur, hrw⟩, mem_extChartAt_source x, hx₃ (mem_singleton y₀)⟩
  refine ⟨hcover, ?_⟩
  apply Geometry.smooth_tangent_gluing P (Ioo (0 : ℝ) T)
    (fun p => p.timeSet) (fun p => p.spaceSet) (fun p => p.field)
    (fun p => p.time_open) (fun p => p.space_open) hcover (fun p => p.smooth)
  intro p p' r hr x hx
  have hcomp := coframe_representative_overlap qV (Module.finrank ℝ E) (Module.finrank ℝ E)
    p.frame p'.frame p.coframe p'.coframe p.spaceSet p'.spaceSet p.space_open p'.space_open
    p.span p'.span
  exact hcomp p.bound p.bound_nonneg p.gradient_le p'.bound p'.bound_nonneg p'.gradient_le
    p.timeSet p'.timeSet p.time_open p'.time_open row p.field p'.field
    p.smooth.continuousOn p'.smooth.continuousOn p.represents p'.represents r hr x hx

theorem original_unit_sources_smooth_interior {D : RealTimeInterval}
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
        canonicalChartOverlapApplication S k hT ht ∧
        canonicalSmoothInteriorApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_coframe_overlap S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets,
    hcoupledStep, hcoupledInterior, hsmooth, hchartVector, hcoframe, hcanonical, hoverlap⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets, hcoupledStep,
    hcoupledInterior, hsmooth, hchartVector, hcoframe, hcanonical,
    hoverlap, canonical_smooth_interior S k hT ht hoverlap⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_smooth_interior))
end MovingForcingConsumers
