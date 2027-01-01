/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalIntrinsicChartPDESources
import RicciFlow.Geometry.Manifold.NestedChartCylinders
import RicciFlow.Analysis.Sobolev.NativeChartIntrinsicPDE
import RicciFlow.Geometry.Manifold.NativeSmoothTangentTime
import RicciFlow.Analysis.Sobolev.ChartIntrinsicOperator
import RicciFlow.Analysis.Sobolev.CoframeIntrinsicPDE
import RicciFlow.Analysis.Sobolev.LocalVectorIntrinsicDiffusion
import RicciFlow.Analysis.Sobolev.VectorIntrinsicDiffusion
import RicciFlow.Analysis.Sobolev.ScalarProductJetLocality
import RicciFlow.Analysis.Sobolev.ScalarCompactPairingIdentification
import RicciFlow.Analysis.Sobolev.ScalarCompactPairingLocalization
import RicciFlow.Analysis.Sobolev.CoframeContinuousPairing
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
open DifferentialGeometry.Tensor0SBundle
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

open private SmoothRowPatch canonicalSmoothInteriorApplication from OriginalSmoothInteriorSources
open private SmoothRowPatch.timeSet SmoothRowPatch.spaceSet SmoothRowPatch.field
  SmoothRowPatch.time_open SmoothRowPatch.space_open SmoothRowPatch.smooth
  SmoothRowPatch.frame SmoothRowPatch.coframe SmoothRowPatch.bound SmoothRowPatch.bound_nonneg
  SmoothRowPatch.gradient_le SmoothRowPatch.span SmoothRowPatch.represents from
  OriginalSmoothInteriorSources

open private canonicalPairingContinuityApplication canonicalSmoothPairingApplication from
  OriginalContinuousPairingSources
open private smooth_gradient_pairing from RicciFlow.Analysis.Sobolev.CoframeContinuousPairing

open private canonicalGlobalPairingApplication from OriginalGlobalPairingSources

open private canonicalPhysicalScalarApplication from OriginalPhysicalScalarSources
open private SmoothRowPatch.mk from OriginalSmoothInteriorSources

open private canonicalSmoothChartEquationApplication from OriginalSmoothChartEquationSources

open private originalCarrierIntrinsicDiffusion from OriginalIntrinsicDiffusionSources

open private originalCarrierLocalIntrinsicDiffusion from OriginalLocalIntrinsicSources

open private originalCarrierCoframeIntrinsicPDE from OriginalCoframeIntrinsicSources

open private originalCarrierChartIntrinsicOperator from OriginalChartIntrinsicSources

open private canonicalNativeTimeApplication from OriginalNativeTimeSources
open DifferentialGeometry.Geometry.Connection
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open private canonicalIntrinsicChartApplication from OriginalIntrinsicChartPDESources

private def canonicalGlobalIntrinsicApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hchart : canonicalIntrinsicChartApplication S k hT ht) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∀ (V : O) (Z : Test),
    let g := fun t => (S.family.metric t).restrictOpen V.val
    let Y := (hchart V).choose
    ∀ r ∈ Ioo (0 : ℝ) T, ∀ x : V.val, deriv (fun t => Y Z t x) r =
      rawBundleConnLap (g (c - r)) (LeviCivita (g (c - r))) (Y Z r) x -
        ricciSharp (g (c - r)) x (Y Z r x) -
        metricScalarAt (g (c - r)) x • Y Z r x

private theorem canonical_global_intrinsic {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hchart : canonicalIntrinsicChartApplication S k hT ht) :
    canonicalGlobalIntrinsicApplication S k hT ht hchart := by
  classical
  unfold canonicalGlobalIntrinsicApplication
  intro q O inst Test V Z g Y
  refine Geometry.forall_of_nested_chart_cylinders (I := I) (M := V.val) T
    (fun r x => deriv (fun t => Y Z t x) r =
      rawBundleConnLap (g (c - r)) (LeviCivita (g (c - r))) (Y Z r) x -
        ricciSharp (g (c - r)) x (Y Z r x) -
        metricScalarAt (g (c - r)) x • Y Z r x) ?_
  intro α Ω hΩ hΩc hΩs a b ha hab hb Ω₀ hΩ₀ hΩ₀Ω
    s t has hst htb Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ u w hsu huw hwt Ω₃ hΩ₃ hΩ₃Ω₂
  let hdata := (hchart V).choose_spec.2 α Ω hΩ hΩc hΩs a b ha hab hb Ω₀ hΩ₀ hΩ₀Ω
    s t has hst htb Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ u w hsu huw hwt Ω₃ hΩ₃ hΩ₃Ω₂
  let hΓs := hdata.choose_spec
  let hAs := hΓs.choose_spec
  let hms := hAs.choose_spec.2.2
  let hcoeff := hms.choose_spec
  let hBs := hcoeff.2.2
  let hNs := hBs.choose_spec.choose_spec.choose_spec
  let hz := hNs.choose_spec.2 Z
  have hu := hz.choose_spec.2.2.2.2.2
  exact hu.2.2.2.2

/-- The original sources give the same smooth density equation at every interior point. -/
theorem original_unit_sources_global_intrinsic {D : RealTimeInterval}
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
        canonicalSmoothInteriorApplication S k hT ht ∧
        canonicalPairingContinuityApplication S k hT ht ∧
        canonicalSmoothPairingApplication S k hT ht ∧
        canonicalGlobalPairingApplication S k hT ht ∧
        canonicalPhysicalScalarApplication S k hT ht ∧
        canonicalSmoothChartEquationApplication S k hT ht ∧
        originalCarrierIntrinsicDiffusion S ∧
        originalCarrierLocalIntrinsicDiffusion S ∧
        originalCarrierCoframeIntrinsicPDE S ∧
        originalCarrierChartIntrinsicOperator S ∧
        canonicalNativeTimeApplication S k hT ht ∧
        ∃ hchart : canonicalIntrinsicChartApplication S k hT ht,
          canonicalGlobalIntrinsicApplication S k hT ht hchart := by
  intro hki hkm
  obtain ⟨ht, hw, hp⟩ := original_unit_sources_intrinsic_chart S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  refine ⟨ht, hw, ?_⟩
  revert hp
  repeat apply And.imp_right
  intro hchart
  exact ⟨hchart, canonical_global_intrinsic S k hT ht hchart⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_global_intrinsic))
end MovingForcingConsumers
