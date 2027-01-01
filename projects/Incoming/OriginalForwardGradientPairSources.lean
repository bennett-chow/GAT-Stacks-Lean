/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalForwardContractionSources
import OriginalForwardInitialSources
import OriginalForwardEvolutionSources
import OriginalForwardPathSources
import OriginalForwardBudgetSources
import OriginalForwardLimitSources
import OriginalForwardWeakSources
import OriginalForwardExtensionSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpExtension
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpWeak
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpBudget
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpContraction
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpInitial
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpEvolution
import OriginalForwardVariationalSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpPath
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpVariational
import OriginalForwardSharpSources
import OriginalTransposeLimitSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpDuality
import OriginalTerminalPairingSources
import RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit
import OriginalPhysicalActionSources
import RicciFlow.Analysis.Sobolev.CanonicalTerminalPairing
import OriginalSmoothGradientActionSources
import RicciFlow.Analysis.Sobolev.CanonicalPhysicalAction
import OriginalAmbientAdjointSources
import RicciFlow.Analysis.Sobolev.CanonicalSmoothGradientAction
import OriginalCompactRealizationSources
import RicciFlow.Geometry.Flow.RicciFlow.CanonicalAmbientAdjoint
import OriginalPhysicalLengthSources
import RicciFlow.Analysis.Sobolev.CanonicalCompactRealization
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientGluing
import OriginalWeightedAdjointSources
import RicciFlow.Analysis.Sobolev.CanonicalPhysicalLength
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily
import OriginalGlobalIntrinsicSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedAdjointPDE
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

open private canonicalGlobalIntrinsicApplication from OriginalGlobalIntrinsicSources

open private canonicalWeightedAdjointApplication from OriginalWeightedAdjointSources

open private canonicalPhysicalLengthApplication from OriginalPhysicalLengthSources

open private canonicalCompactRealizationApplication from OriginalCompactRealizationSources

open private canonicalAmbientAdjointApplication from OriginalAmbientAdjointSources

open private canonicalSmoothGradientActionApplication from OriginalSmoothGradientActionSources

open private canonicalPhysicalActionApplication from OriginalPhysicalActionSources
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open private canonicalTerminalPairingApplication from OriginalTerminalPairingSources

open private canonicalTransposeLimitApplication from OriginalTransposeLimitSources

open private canonicalForwardSharpApplication from OriginalForwardSharpSources

open private canonicalForwardVariationalApplication from OriginalForwardVariationalSources

open private canonicalForwardPathApplication from OriginalForwardPathSources

open private canonicalForwardEvolutionApplication from OriginalForwardEvolutionSources

open private canonicalForwardInitialApplication from OriginalForwardInitialSources

open private canonicalForwardContractionApplication from OriginalForwardContractionSources

open private canonicalForwardBudgetApplication from OriginalForwardBudgetSources

open private canonicalForwardLimitApplication from OriginalForwardLimitSources

open private canonicalForwardWeakApplication from OriginalForwardWeakSources

open private canonicalForwardExtensionApplication from OriginalForwardExtensionSources

set_option maxHeartbeats 2400000 in
-- Choosing the operator inside the original nested witnesses exceeded the default at whnf.
private def canonicalForwardGradientPairApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart)
    (haction : canonicalSmoothGradientActionApplication S k hT ht hchart hambient)
    (hweak : canonicalForwardWeakApplication S k hT ht hw hchart hambient)
    (hext : canonicalForwardExtensionApplication S k hT ht hw hchart hambient haction hweak) :
    Prop :=
  let q := S.family.metric c
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let w := hweak.choose
  let P := fun Z : Test => (exists_unique_native_weighted_source_map q Z.val
    Z.property.1 Z.property.2).choose w
  ∀ (t : Icc (0 : ℝ) T) (htr : (t : ℝ) ∈ Ioo (0 : ℝ) T),
    let F := (hext t htr).choose
    let g := S.family.metric (c - t)
    let ρ := k (c - t)
    let μ := riemannianVolumeMeasure I M g
    ∃ hs : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.sqrt (ρ x)),
    ∀ Z : Test, ∃ W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      (∀ x, W x = (hambient Z).choose t x) ∧
      let d := rowAdjointDivergence g ρ W
      let X := fun x => (ρ x)⁻¹ • W x
      ∀ (h : C^∞⟮I, M; ℝ⟯) (hh : HasCompactSupport h),
        let p := fun x => ρ x * g.inner x (X x) (gradFun g h x)
        let r := fun x => ρ x * h x * d x
        Integrable p μ ∧ Integrable r μ ∧
        ⟪P Z, F (weightedGradientInput g ρ hs h hh)⟫_ℝ = ∫ x, p x ∂μ ∧
        (∫ x, p x ∂μ) = -(∫ x, r x ∂μ)

open private smooth_positive_sqrt from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalWeightedL2

set_option maxHeartbeats 12000000 in
-- Specialization to the chosen action and extension exceeded the default at whnf.
private theorem gradient_pair_application {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (hp : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hcompact : canonicalCompactRealizationApplication S k hT ht hchart)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart)
    (haction : canonicalSmoothGradientActionApplication S k hT ht hchart hambient)
    (hweak : canonicalForwardWeakApplication S k hT ht hw hchart hambient)
    (hext : canonicalForwardExtensionApplication S k hT ht hw hchart hambient haction hweak) :
    canonicalForwardGradientPairApplication S k hT ht hw hchart hambient haction hweak hext := by
  classical
  unfold canonicalForwardGradientPairApplication
  intro q Test w P t htr F g ρ μ
  let : ∀ V : AdjointCarrier M, SigmaCompactSpace V.val := fun V =>
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  have hr : ∀ x, 0 < ρ x := hp _ (hreg t t.property)
  have hs := smooth_positive_sqrt ρ hr
  refine ⟨hs, fun Z => ?_⟩
  let W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨(hambient Z).choose t, contMDiffOn_univ.mp ((hambient Z).choose_spec.1.comp
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun x _ => ⟨htr, mem_univ x⟩))⟩
  refine ⟨W, fun _ => rfl, ?_⟩
  intro d X h hh p r
  let B := (haction.choose Z t).choose
  have hpair : ⟪P Z, F (weightedGradientInput g ρ hs h hh)⟫_ℝ =
      ⟪B, weightedGradientInput g ρ hs h hh⟫_ℝ :=
    (hext t htr).choose_spec.1.2.2 _ Z
  rw [hpair]
  refine native_forward_gradient_pair q g ρ hr W B ?_ hs h hh
  intro V qV gV R ψ
  let v := ht.choose.choose.choose V Z
  let L := (hw V).choose
  have hv : compactVectorRealization qV (v (projIcc 0 T hT.le t)) ((hchart V).choose Z t) :=
    hcompact.1 V Z t htr
  have hwv : (fun x : V.val => W x) = (hchart V).choose Z t :=
    funext fun x => (hambient Z).choose_spec.2.1 V t htr x
  rw [projIcc_of_mem hT.le t.property, ← hwv] at hv
  obtain ⟨A, hA, hd, ha, he⟩ := (haction.choose Z t).choose_spec.1.2 V
  exact ⟨v t, hv, L.metricConstant,
    L.metricBound _ ⟨sub_le_sub_left t.2.2 c, sub_le_self c t.2.1⟩, A, hA, hd, ha, he L⟩

/-- Compact differential pairing with the original global adjoint density. -/
theorem original_unit_sources_forward_gradient_pair {D : RealTimeInterval}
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
          canonicalGlobalIntrinsicApplication S k hT ht hchart ∧
          canonicalWeightedAdjointApplication S k hT ht hchart ∧
          canonicalPhysicalLengthApplication S k hT ht hchart ∧
          canonicalCompactRealizationApplication S k hT ht hchart ∧
          ∃ hambient : canonicalAmbientAdjointApplication S k hT ht hchart,
            ∃ haction : canonicalSmoothGradientActionApplication S k hT ht hchart hambient,
              canonicalPhysicalActionApplication S k hT ht hchart hambient haction ∧
              canonicalTerminalPairingApplication S k hT ht hchart hambient ∧
              canonicalTransposeLimitApplication S k hT ht hw hchart hambient ∧
              canonicalForwardSharpApplication S k hT ht hw hchart hambient ∧
              canonicalForwardVariationalApplication S k hT ht hw ∧
              canonicalForwardPathApplication S k hT ht hw hchart hambient ∧
              canonicalForwardEvolutionApplication S k hT ht hw ∧
              canonicalForwardInitialApplication S k hT ht hw hchart hambient ∧
              canonicalForwardContractionApplication S k hT ht hw ∧
              canonicalForwardBudgetApplication S k hT ht hw hchart hambient ∧
              canonicalForwardLimitApplication S k hT ht hw hchart hambient ∧
              ∃ hweak : canonicalForwardWeakApplication S k hT ht hw hchart hambient,
                ∃ hext : canonicalForwardExtensionApplication S k hT ht hw hchart
                  hambient haction hweak,
                  canonicalForwardGradientPairApplication S k hT ht hw hchart
                    hambient haction hweak hext := by
  intro hki hkm
  obtain ⟨ht, hw, hp⟩ := original_unit_sources_forward_extension S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  refine ⟨ht, hw, ?_⟩
  revert hp
  repeat apply And.imp_right
  rintro ⟨hchart, hglobal, hweighted, hlength, hcompact, hambient, haction, hphysical,
    hterminal, htrans, hsharp, hvar, hpath, hevol, hinit, hcon, hbud, hlim, hweak, hext⟩
  exact ⟨hchart, hglobal, hweighted, hlength, hcompact, hambient, haction, hphysical,
    hterminal, htrans, hsharp, hvar, hpath, hevol, hinit, hcon, hbud, hlim, hweak, hext,
    gradient_pair_application S k hT hpos hreg ht hw hchart hcompact hambient haction hweak hext⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_forward_gradient_pair))
end MovingForcingConsumers
