/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

set_option maxHeartbeats 800000 in
-- Compare the fixed dependent field and mass witnesses after the default-limit timeout.
private def canonicalPhysicalActionApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart)
    (haction : canonicalSmoothGradientActionApplication S k hT ht hchart hambient) : Prop :=
  let hW := haction.choose
  let q := S.family.metric c
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∀ Z : Test,
    let W := (hambient Z).choose
    let X := fun r x => (k r x)⁻¹ • W (c - r) x
    let g := S.family.metric
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    let m := fun r x => k r x * (g r).inner x (X r x) (X r x)
    let en := fun r => ∫ x, k r x * ambientGradientSquare (g r) (X r) x ∂μ r
    let source := ∫ x, k c x * q.inner x (Z.val x) (Z.val x) ∂μ c
    ∀ s ∈ Ioo (c - T) c,
      Integrable (m s) (μ s) ∧
      (∫ x, m s x ∂μ s) = ‖(hW Z (projIcc 0 T hT.le (c - s))).choose‖ ^ 2 ∧
      IntervalIntegrable en volume s c ∧
      (∫ x, m s x ∂μ s) + 2 * (∫ r in s..c, en r) ≤ source ∧ source ≤ 1

set_option maxHeartbeats 3600000 in
-- Compare the same completed vector, open restriction and metric transport after timeout.
private theorem interior_physical_mass {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hlength : canonicalPhysicalLengthApplication S k hT ht hchart)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart)
    (hW : nativeCanonicalWeightedL2Contract S k hT ht) :
    let q := S.family.metric c
    let Test := {Z : (∀ x : M, TangentSpace I x) //
      @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
    ∀ (Z : Test) (t : Icc (0 : ℝ) T), (t : ℝ) ∈ Ioo (0 : ℝ) T →
      (∀ x, 0 < k (c - t) x) →
      let W := (hambient Z).choose t
      let X := fun x => (k (c - t) x)⁻¹ • W x
      let g := S.family.metric (c - t)
      let m := fun x => k (c - t) x * g.inner x (X x) (X x)
      Integrable m (riemannianVolumeMeasure I M g) ∧
        (∫ x, m x ∂riemannianVolumeMeasure I M g) = ‖(hW Z t).choose‖ ^ 2 := by
  classical
  intro q Test Z t htr hp W X g m
  refine ambient_physical_mass g (k (c - t)) hp W (hW Z t).choose ?_
  intro V inst R gV NV
  let F := (hlength V Z).1.some
  let ψ := fun x : V.val => (Real.sqrt (k (c - t) (x : M)))⁻¹
  let Ft := vectorL2MetricEquiv (q.restrictOpen V.val) gV
    (F.metricBound (c - t)
      ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
  let u := Ft (ht.choose.choose.choose V Z t)
  refine ((hW Z t).choose_spec.1.2 V).elim fun A hA' => ?_
  refine hA'.elim fun hA hs' => ?_
  refine hs'.elim fun hs ha' => ?_
  refine ha'.elim fun ha he => ?_
  have hNV := (VectorPhysicalNorm.exists_unique_physical_vector_norm gV).choose_spec.1
  have hmul := VectorPhysicalNorm.physical_vector_norm_mul gV NV hNV.1 hNV.2.1
    ψ hs A hA ha u
  have heq : R (hW Z t).choose = vectorL2Mul gV ψ hs A hA ha u := he F
  let v := ht.choose.choose.choose V Z
  let Y := (hchart V).choose Z t
  have hlen : (fun x => Real.sqrt (gV.inner x (Y x) (Y x))) =ᵐ[riemannianVolumeMeasure I V.val gV]
      NV (Ft (v (projIcc 0 T hT.le t))) := ((hlength V Z).2 t htr).1 F
  have hu : v (projIcc 0 T hT.le t) = v t := congrArg v (projIcc_of_mem hT.le t.property)
  have hn : NV (Ft (v (projIcc 0 T hT.le t))) = NV u := congrArg (fun z => NV (Ft z)) hu
  rw [hn] at hlen
  filter_upwards [hmul, hlen] with x hx hy
  have hw : W x = Y x := (hambient Z).choose_spec.2.1 V t htr x
  have hnx := congrArg (fun z => NV z x) heq
  refine hnx.trans (hx.trans ?_)
  rw [abs_of_nonneg (show 0 ≤ ψ x from inv_nonneg.mpr (Real.sqrt_nonneg _)), hw]
  exact congrArg (ψ x * ·) hy.symm

set_option maxHeartbeats 1600000 in
-- Transfer the joint budget using the same completed witness after the default timeout.
private theorem physical_action_application {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hki : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hkm : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hlength : canonicalPhysicalLengthApplication S k hT ht hchart)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart)
    (haction : canonicalSmoothGradientActionApplication S k hT ht hchart hambient) :
    canonicalPhysicalActionApplication S k hT ht hchart hambient haction := by
  classical
  unfold canonicalPhysicalActionApplication
  intro hW q Test Z W X g μ m en source s hs
  have hsource : source ≤ 1 := by
    have hc : c ∈ D.regular := by
      simpa only [sub_zero] using hreg 0 ⟨le_rfl, hT.le⟩
    have hk0 := hpos c hc
    refine le_trans (integral_mono_of_nonneg ?_ hki ?_) hkm
    · exact Eventually.of_forall fun x =>
        mul_nonneg (hk0 x).le (metric_inner_self_nonneg q x (Z.val x))
    · filter_upwards [Z.property.2] with x hx
      exact mul_le_of_le_one_right (hk0 x).le hx
  have hr : c - s ∈ Ioo (0 : ℝ) T :=
    ⟨sub_pos.mpr hs.2, sub_lt_comm.mp hs.1⟩
  let t : Icc (0 : ℝ) T := ⟨c - s, Ioo_subset_Icc_self hr⟩
  let mass := fun u : Icc (0 : ℝ) T => ‖(hW Z u).choose‖ ^ 2
  have hm := interior_physical_mass S k hT ht hchart hlength hambient hW Z t hr
    (hpos _ (hreg t t.property))
  change Integrable (fun x => k (c - (c - s)) x *
      (g (c - (c - s))).inner x ((k (c - (c - s)) x)⁻¹ • W (c - s) x)
        ((k (c - (c - s)) x)⁻¹ • W (c - s) x)) (μ (c - (c - s))) ∧
    (∫ x, k (c - (c - s)) x *
      (g (c - (c - s))).inner x ((k (c - (c - s)) x)⁻¹ • W (c - s) x)
        ((k (c - (c - s)) x)⁻¹ • W (c - s) x) ∂μ (c - (c - s))) = mass t at hm
  rw [sub_sub_cancel] at hm
  have heq : (∫ x, m s x ∂μ s) = mass t := hm.2
  refine ⟨hm.1, ?_, ?_⟩
  · exact heq.trans (congrArg mass (projIcc_of_mem hT.le (Ioo_subset_Icc_self hr)).symm)
  let Erev := fun r => ∫ x, k (c - r) x *
    ambientGradientSquare (g (c - r)) (fun y => (k (c - r) y)⁻¹ • W r y) x ∂μ (c - r)
  have ha := haction.choose_spec.choose_spec Z
  have hb := physical_action_window c T Erev mass source ha.2.2.1 hsource
    (fun u => (ha.2.2.2 u).2.2) s hs t.property
  have he : (fun r => Erev (c - r)) = en := by
    funext r
    simp only [Erev, en, X, sub_sub_cancel]
  rw [he] at hb
  rw [heq]
  exact hb

/-- Forward physical action for every original terminal unit source on the proper slab. -/
theorem original_unit_sources_physical_action {D : RealTimeInterval}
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
              canonicalPhysicalActionApplication S k hT ht hchart hambient haction := by
  intro hki hkm
  obtain ⟨ht, hw, hp⟩ := original_unit_sources_smooth_gradient_action S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  refine ⟨ht, hw, ?_⟩
  revert hp
  repeat apply And.imp_right
  rintro ⟨hchart, hglobal, hweighted, hlength, hcompact, hambient, haction⟩
  exact ⟨hchart, hglobal, hweighted, hlength, hcompact, hambient, haction,
    physical_action_application S k hpos hT hreg hki hkm ht hchart hlength hambient haction⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_physical_action))
end MovingForcingConsumers
