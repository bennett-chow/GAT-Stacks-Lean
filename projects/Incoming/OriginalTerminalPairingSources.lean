/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

private def canonicalTerminalPairingApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart) : Prop :=
  let : ∀ V : AdjointCarrier M, SigmaCompactSpace V.val := fun V =>
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let q := S.family.metric c
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∀ (V : AdjointCarrier M) (Z : Test),
    let g := fun r => (S.family.metric r).restrictOpen V.val
    let μ := fun r => riemannianVolumeMeasure I V.val (g r)
    let W := (hambient Z).choose
    let X := fun r (x : V.val) => (k r x)⁻¹ • W (c - r) x
    ∀ β : Yuan.MovingSourceTrace.CovectorField I V.val, Pro.MovingMass.CovSmooth β →
      IsCompact (closure {x : V.val | β x ≠ 0}) →
      let f := fun r (x : V.val) => k r x * β x (X r x)
      let b := fun x : V.val => k c x * β x (Z.val x)
      Integrable b (μ c) ∧
      (∃ z : timeH1 ℝ T,
        z.initial = ∫ x, b x ∂μ c ∧
        ∀ r ∈ Ioo (c - T) c, Integrable (f r) (μ r) ∧
          z.toFun (c - r) = ∫ x, f r x ∂μ r) ∧
      Tendsto (fun r => ∫ x, f r x ∂μ r) (𝓝[<] c) (𝓝 (∫ x, b x ∂μ c))

open private compact_mul_fixed from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorReferenceTesting

private lemma terminal_trace_clock {c T : ℝ} (hT : 0 < T)
    (z : timeH1 ℝ T) (a : ℝ) (f : ℝ → ℝ) (hi : z.initial = a)
    (he : ∀ r ∈ Ioo (c - T) c, z.toFun (c - r) = f r) :
    Tendsto f (𝓝[<] c) (𝓝 a) := by
  have hw : Ioo (c - T) c ∈ 𝓝[<] c := Ioo_mem_nhdsLT (sub_lt_self c hT)
  have hsub : Tendsto (fun r => c - r) (𝓝[<] c) (𝓝[Icc 0 T] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_self] using
        (tendsto_const_nhds (x := c)).sub
          (show Tendsto (fun r => r) (𝓝[<] c) (𝓝 c) from nhdsWithin_le_nhds)
    · filter_upwards [hw] with r hr
      exact ⟨sub_nonneg.mpr hr.2.le, (sub_lt_comm.mp hr.1).le⟩
  have h0 := (z.continuousOn_toFun 0 ⟨le_rfl, hT.le⟩).tendsto
  rw [timeH1.toFun_zero, hi] at h0
  exact (h0.comp hsub).congr' (Filter.eventually_of_mem hw fun r hr => he r hr)

set_option maxHeartbeats 2400000 in
-- Compare the dependent time paths and local cutoff witnesses after the default timeout.
private theorem canonical_compact_time_path {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hTime : nativeCanonicalVectorTimeTestingContract S k hT ht hw) :
    let : ∀ V : AdjointCarrier M, SigmaCompactSpace V.val := fun V =>
      isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
    let q := S.family.metric c
    let Test := {Z : (∀ x : M, TangentSpace I x) //
      @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
    ∀ (V : AdjointCarrier M) (Z : Test),
      let qV := q.restrictOpen V.val
      let g := fun r => (S.family.metric r).restrictOpen V.val
      let F := (hw V).choose
      let b := (hw V).choose_spec.choose
      let u := (exists_unique_native_source_open_extension q V.val
        Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose b
      let v := ht.choose.choose.choose V Z
      ∀ (U : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val))
        (K : Set V.val), IsCompact K →
        (∀ t, tsupport ((U t).val : ∀ x, TangentSpace I x) ⊆ K) →
        compactVectorTimeH1Contract qV U hT →
        ∃ z : timeH1 ℝ T,
          z.initial = ⟪u, compactVectorToL2 qV (U 0)⟫_ℝ ∧
          ∀ t : Icc (0 : ℝ) T,
            let a := (⟨c - t, sub_le_sub_left t.property.2 c,
              sub_le_self c t.property.1⟩ : Icc (c - T) c)
            z.toFun t = vectorL2FamilyMass qV g F.metricBound a (v t)
              (compactVectorToL2 qV (U t)) := by
  classical
  intro inst q Test V Z qV g F b u v U K hK hs hU
  obtain ⟨χ, hχ, hc, hsupp, _, hone⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := I)
      (hK.image (continuous_subtype_val : Continuous (Subtype.val : V.val → M)))
      V.val.isOpen (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  have h1 (x : V.val) (hx : x ∈ K) : χ x = 1 :=
    (eventually_nhdsSet_iff_forall.mp hone x ⟨x, hx, rfl⟩).self_of_nhds
  refine (hTime V χ hχ hc hsupp).elim fun A hB' => ?_
  refine hB'.elim fun B hA' => ?_
  refine hA'.elim fun hA hB' => ?_
  refine hB'.elim fun hB ha' => ?_
  refine ha'.elim fun ha hb' => ?_
  refine hb'.elim fun hb hψ' => ?_
  refine hψ'.elim fun ψ hd' => ?_
  refine hd'.elim fun hd hcp' => ?_
  refine hcp'.elim fun hcp hsp' => ?_
  refine hsp'.elim fun hsp hdψ => ?_
  refine hdψ.2.elim fun C hC => ?_
  let φ := fun x : V.val => χ x
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := hχ.comp contMDiff_subtype_val
  let L := vectorH1Mul qV φ hφ A B hA hB ha hb
  let j := TensorH1ComplToTensorL2 qV 1 0
  have hfix (r : ℝ) : L (compactVectorToH1 qV (U r)) = compactVectorToH1 qV (U r) := by
    have hu := compact_mul_fixed φ hφ (U r) h1 (fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs r h)))
    exact (vectorH1Mul_core qV φ hφ A B hA hB ha hb (U r)).trans
      (congrArg (compactVectorToH1 qV) hu)
  let ζ := hU.choose_spec.2.choose
  have hζ := hU.choose_spec.2.choose_spec.1
  have hi : j (L ζ.initial) = compactVectorToL2 qV (U 0) := by
    rw [show ζ.initial = _ from hζ.1, hfix, TensorH1ComplToTensorL2_compactVectorToH1]
  have he (t : Icc (0 : ℝ) T) : j (L (ζ.toFun t)) = compactVectorToL2 qV (U t) := by
    rw [show ζ.toFun t = _ from hζ.2.1 t, hfix, TensorH1ComplToTensorL2_compactVectorToH1]
  have hz := (hC.2 Z).choose_spec.1.2.2.2.2 ζ
  let z := hz.choose
  have hh := hz.choose_spec.1
  refine ⟨z, hh.1.trans (congrArg (fun y => ⟪u, y⟫_ℝ) hi), ?_⟩
  intro t a
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  have hr : pr t = a := Subtype.ext (congrArg (fun y : Icc (0 : ℝ) T => c - (y : ℝ))
    (show pt t = t from projIcc_of_mem hT.le t.property))
  have hzt : z.toFun t = vectorL2FamilyMass qV g F.metricBound (pr t) (v t)
      (j (L (ζ.toFun t))) := hh.2.2.1 t
  rw [hr, he] at hzt
  exact hzt

set_option maxHeartbeats 3600000 in
-- Check the moving metric, completed source and local time path together after timeout.
private theorem terminal_pairing_application {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    {c T : ℝ} (hT : 0 < T) (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hcompact : canonicalCompactRealizationApplication S k hT ht hchart)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart) :
    canonicalTerminalPairingApplication S k hT ht hchart hambient := by
  classical
  have hKD : Icc (c - T) c ⊆ D.regular := by
    intro r hr
    have hh := hreg (c - r) (by constructor <;> linarith only [hr.1, hr.2])
    simpa only [sub_sub_cancel] using hh
  have hd := native_canonical_vector_local_dual S hS k hT hKD ht hw
  have htime := native_canonical_vector_time_testing S k hT ht hw hd
  have hpaths := canonical_compact_time_path S k hT ht hw htime
  unfold canonicalTerminalPairingApplication
  intro inst q Test V Z g μ W X β hβ hc f b
  let qV := q.restrictOpen V.val
  let F := (hw V).choose
  let B := (hw V).choose_spec.choose
  let v := ht.choose.choose.choose V Z
  let Y := (hchart V).choose Z
  obtain ⟨U, hu, hs, hU⟩ := moving_sharp_test qV g c hT
    (isSolutionOn_restrictOpen S hS V.val).smoothMetric hreg β hβ hc
  obtain ⟨z, hi, hz⟩ := hpaths V Z U _ hc hs hU
  have hi0 : Integrable b (μ c) ∧ z.initial = ∫ x, b x ∂μ c := by
    have hb : B =ᵐ[μ c] fun x : V.val => k c (x : M) := (hw V).choose_spec.choose_spec.1
    have hu0 : ∀ x v, qV.inner x v ((U 0).val x) = β x v := by
      simpa only [sub_zero] using hu 0 ⟨le_rfl, hT.le⟩
    have hp := (exists_unique_native_source_open_extension q V.val Z.val Z.property.1
      Z.property.2).choose_spec.1.2.choose_spec.1.1.1 B (U 0)
    have he : (fun x => B x * qV.inner x (Z.val x) ((U 0).val x)) =ᵐ[μ c] b := by
      filter_upwards [hb] with x hx
      exact congrArg₂ (· * ·) hx (hu0 x (Z.val x))
    exact ⟨hp.1.congr he, hi.trans (hp.2.trans (integral_congr_ae he))⟩
  have hrev (t : Icc (0 : ℝ) T) (htr : (t : ℝ) ∈ Ioo (0 : ℝ) T) :
      Integrable (fun x : V.val => β x (W t x)) (μ (c - t)) ∧
      z.toFun t = ∫ x : V.val, β x (W t x) ∂μ (c - t) := by
    have hr : compactVectorRealization qV (v (projIcc 0 T hT.le t)) (Y t) :=
      hcompact.1 V Z t htr
    have hv : v (projIcc 0 T hT.le t) = v t := congrArg v (projIcc_of_mem hT.le t.property)
    rw [hv] at hr
    have hp := moving_compact_pairing qV (g (c - t))
      (F.metricBound (c - t) ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
      (v t) (Y t) hr (U t)
    have he : (fun x => (g (c - t)).inner x (Y t x) ((U t).val x)) =
        fun x : V.val => β x (W t x) := by
      funext x
      have ha : W t x = Y t x := (hambient Z).choose_spec.2.1 V t htr x
      exact (hu t t.property x (Y t x)).trans (congrArg (β x) ha.symm)
    refine ⟨hp.1.congr (Filter.EventuallyEq.of_eq he), ?_⟩
    exact (hz t).trans (hp.2.trans (integral_congr_ae (Filter.EventuallyEq.of_eq he)))
  have hfor (r : ℝ) (hr : r ∈ Ioo (c - T) c) :
      Integrable (f r) (μ r) ∧ z.toFun (c - r) = ∫ x, f r x ∂μ r := by
    have ht' : c - r ∈ Ioo (0 : ℝ) T := ⟨sub_pos.mpr hr.2, sub_lt_comm.mp hr.1⟩
    have hp := hrev ⟨c - r, Ioo_subset_Icc_self ht'⟩ ht'
    change Integrable (fun x : V.val => β x (W (c - r) x)) (μ (c - (c - r))) ∧
      z.toFun (c - r) = ∫ x : V.val, β x (W (c - r) x) ∂μ (c - (c - r)) at hp
    rw [sub_sub_cancel] at hp
    have he : f r = fun x : V.val => β x (W (c - r) x) := by
      funext x
      have hn := (hpos r (hKD (Ioo_subset_Icc_self hr)) x).ne'
      let w : TangentSpace I x := W (c - r) x
      have hm : β x ((k r x)⁻¹ • w) = (k r x)⁻¹ * β x w := (β x).map_smul _ _
      exact (congrArg (k r x * ·) hm).trans (mul_inv_cancel_left₀ hn _)
    rw [he]
    exact hp
  refine ⟨hi0.1, ⟨z, hi0.2, hfor⟩, ?_⟩
  exact terminal_trace_clock hT z _ _ hi0.2 (fun r hr => (hfor r hr).2)

/-- Weak terminal trace against all compact smooth covectors on the original carriers. -/
theorem original_unit_sources_terminal_pairing {D : RealTimeInterval}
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
              canonicalTerminalPairingApplication S k hT ht hchart hambient := by
  intro hki hkm
  obtain ⟨ht, hw, hp⟩ := original_unit_sources_physical_action S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  refine ⟨ht, hw, ?_⟩
  revert hp
  repeat apply And.imp_right
  rintro ⟨hchart, hglobal, hweighted, hlength, hcompact, hambient, haction, hphysical⟩
  exact ⟨hchart, hglobal, hweighted, hlength, hcompact, hambient, haction, hphysical,
    terminal_pairing_application S hS k hpos hT hreg ht hw hchart hcompact hambient⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_terminal_pairing))
end MovingForcingConsumers
