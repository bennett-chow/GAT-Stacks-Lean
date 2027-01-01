/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalSmoothInteriorSources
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

private def canonicalPairingContinuityApplication {D : RealTimeInterval}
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
  ∀ (V : O) (Z : Test) (ψ : C^∞⟮I, V.val; ℝ⟯), HasCompactSupport ψ →
    ∀ (C : ℝ) (hC : 0 ≤ C)
      (hcψ : ∀ x, Real.sqrt ((q.restrictOpen V.val).inner x
        (gradFun (q.restrictOpen V.val) ψ x) (gradFun (q.restrictOpen V.val) ψ x)) ≤ C)
      (F : SmoothCcTensorH1 (q.restrictOpen V.val) 0 0),
      Continuous (fun r => ⟪vectorL2GradientContraction (q.restrictOpen V.val) ψ
        ψ.contMDiff C hC hcψ (hc.choose V Z (pt r)),
        scalarH1ToL2 (q.restrictOpen V.val) (smoothToTensorH1Compl _ 0 0 F)⟫_ℝ)

set_option maxHeartbeats 400000 in
-- Unpack the native time-H1 trace after the completed default whnf timeout.
private theorem canonical_pairing_continuous {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hcomponent : nativeCanonicalVectorComponentTestingContract S k hT ht hw) :
    canonicalPairingContinuityApplication S k hT ht := by
  classical
  unfold canonicalPairingContinuityApplication
  intro q O inst Test hc pt V Z ψ hψ C hC hcψ F
  let qV := q.restrictOpen V.val
  let f := TensorRSField.scalar0 F.toCcTensor.toSection
  let K : Set M := Subtype.val '' tsupport f
  have hK : IsCompact K :=
    (SmoothCcTensor.scalar0_hasCompactSupport qV F.toCcTensor).image continuous_subtype_val
  have hKV : K ⊆ (V.val : Set M) := by
    rintro x ⟨y, _hy, rfl⟩
    exact y.property
  have hcut := DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
    (I := I) hK V.val.isOpen hKV
  let χ := hcut.choose
  have hχone (x : V.val) (hx : x ∈ tsupport f) : χ x = 1 :=
    ((eventually_nhdsSet_iff_forall.mp hcut.choose_spec.2.2.2.2)
      x ⟨x, hx, rfl⟩).self_of_nhds
  have hresult := hcomponent V χ hcut.choose_spec.1 hcut.choose_spec.2.1
    hcut.choose_spec.2.2.1 ψ ψ.contMDiff hψ
  let B := hresult.choose
  let hB := hresult.choose_spec.choose
  let hb := hresult.choose_spec.choose_spec.choose
  have hdata := hresult.choose_spec.choose_spec.choose_spec
  have hxdata := hdata Z F hχone
  have hwdata := hxdata.choose_spec.2.2.2
  have hgdata := hwdata.choose_spec.2.2
  have hzdata := hgdata.choose_spec.2.2
  let z := hzdata.choose
  have hzpair := hzdata.choose_spec.1.2.2.1
  have hcont : Continuous (fun r : ℝ => z.toFun (pt r)) :=
    z.continuousOn_toFun.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) (fun r => (pt r).property)
  have hbound := vectorL2GradientContraction_bounds_independent qV ψ ψ.contMDiff
    C B hC hB hcψ hb
  apply hcont.congr
  intro r
  have he := congrArg (fun L' : TensorL2 1 0 qV →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I V.val qV) =>
      ⟪L' (hc.choose V Z (pt r)),
        scalarH1ToL2 qV (smoothToTensorH1Compl qV 0 0 F)⟫_ℝ) hbound
  exact (hzpair (pt r)).trans he.symm

private def canonicalSmoothPairingApplication {D : RealTimeInterval}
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
    let qV := q.restrictOpen V.val
    let row := fun r => hc.choose V Z (pt r)
    let P := SmoothRowPatch qV row
    ∃ Y : ℝ → ∀ x : V.val, TangentSpace I x,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × V.val => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I V.val))
        (Ioo (0 : ℝ) T ×ˢ univ) ∧
      (∀ p : P, ∀ r ∈ (SmoothRowPatch.timeSet p), ∀ x ∈ (SmoothRowPatch.spaceSet p),
        Y r x = (SmoothRowPatch.field p) r x) ∧
      ∀ (p : P) (ψ : C^∞⟮I, V.val; ℝ⟯), HasCompactSupport ψ →
        ∀ (C : ℝ) (hC : 0 ≤ C)
          (hcψ : ∀ x, Real.sqrt (qV.inner x (gradFun qV ψ x) (gradFun qV ψ x)) ≤ C)
          (F : SmoothCcTensorH1 qV 0 0),
          tsupport (TensorRSField.scalar0 F.toCcTensor.toSection) ⊆ (SmoothRowPatch.spaceSet p) →
          ∀ r ∈ Ioo (0 : ℝ) T ∩ (SmoothRowPatch.timeSet p),
            (∫ x, qV.inner x (gradFun qV ψ x) (Y r x) *
              TensorRSField.scalar0 F.toCcTensor.toSection x ∂riemannianVolumeMeasure I V.val qV) =
              ⟪vectorL2GradientContraction qV ψ ψ.contMDiff C hC hcψ (row r),
                scalarH1ToL2 qV (smoothToTensorH1Compl qV 0 0 F)⟫_ℝ

private theorem canonical_smooth_pairing {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hglue : canonicalSmoothInteriorApplication S k hT ht)
    (hcont : canonicalPairingContinuityApplication S k hT ht) :
    canonicalSmoothPairingApplication S k hT ht := by
  classical
  unfold canonicalSmoothPairingApplication
  intro q O inst Test hc pt V Z qV row P
  obtain ⟨Y, hY, hmatch⟩ := (hglue V Z).2
  refine ⟨Y, hY, hmatch, ?_⟩
  intro p ψ hψ C hC hcψ F hF
  have hrep : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) T ∩ (SmoothRowPatch.timeSet p)),
      ∀ᵐ x ∂(riemannianVolumeMeasure I V.val qV).restrict (SmoothRowPatch.spaceSet p),
        ∀ i, qV.inner x (gradFun qV ((SmoothRowPatch.coframe p) i) x) (Y r x) =
          vectorL2GradientContraction qV ((SmoothRowPatch.coframe p) i)
            ((SmoothRowPatch.coframe p) i).contMDiff
            ((SmoothRowPatch.bound p) i) ((SmoothRowPatch.bound_nonneg p) i)
            ((SmoothRowPatch.gradient_le p) i) (row r) x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (SmoothRowPatch.represents p),
      ae_restrict_mem (isOpen_Ioo.inter (SmoothRowPatch.time_open p)).measurableSet] with r hr hrA
    filter_upwards [hr, ae_restrict_mem (SmoothRowPatch.space_open p).measurableSet] with x hx hxW
    rw [hmatch p r hrA.2 x hxW]
    exact hx
  exact coframe_continuous_pairing qV (Module.finrank ℝ E) (SmoothRowPatch.frame p)
    (SmoothRowPatch.coframe p) (SmoothRowPatch.spaceSet p)
    (SmoothRowPatch.space_open p) (SmoothRowPatch.span p) (SmoothRowPatch.bound p)
    (SmoothRowPatch.bound_nonneg p) (SmoothRowPatch.gradient_le p) ψ C hC hcψ
    (Ioo (0 : ℝ) T ∩ (SmoothRowPatch.timeSet p))
    (isOpen_Ioo.inter (SmoothRowPatch.time_open p)) row Y
    (hY.mono (prod_mono_left inter_subset_left)) hrep F hF
    (hcont V Z ψ hψ C hC hcψ F).continuousOn

theorem original_unit_sources_continuous_pairing {D : RealTimeInterval}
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
        canonicalSmoothPairingApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_smooth_interior S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets,
    hcoupledStep, hcoupledInterior, hsmooth, hchartVector, hcoframe, hcanonical,
    hoverlap, hglue⟩ := hp
  have hKD : Icc (c - T) c ⊆ D.regular := by
    intro r hr
    have h := hreg (c - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simpa only [sub_sub_cancel] using h
  have hd := native_canonical_vector_local_dual S hS k hT hKD ht hw
  have htest := native_canonical_vector_time_testing S k hT ht hw hd
  have hrefTest := native_canonical_vector_reference_testing S hS k hT hreg ht hw htest
  have hadj := native_canonical_vector_adjoint_testing S hS k hT hreg ht hw hrefTest
  have hgen := native_canonical_vector_generator_testing S k hT ht hw hadj
  have hcomponent := native_canonical_vector_component_testing S k hT ht hw hgen
  have hcont := canonical_pairing_continuous S k hT ht hw hcomponent
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets, hcoupledStep,
    hcoupledInterior, hsmooth, hchartVector, hcoframe, hcanonical,
    hoverlap, hglue, hcont, canonical_smooth_pairing S k hT ht hglue hcont⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_continuous_pairing))
end MovingForcingConsumers
