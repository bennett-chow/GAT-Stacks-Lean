/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

set_option maxHeartbeats 600000 in
-- Elaborate the same ambient, mass and gradient witnesses after the default-limit timeout.
private def canonicalSmoothGradientActionApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart) : Prop :=
  ∃ hW : nativeCanonicalWeightedL2Contract S k hT ht,
  ∃ hG : nativeCanonicalGlobalGradientDensityContract S k hT ht.choose.choose,
  let q := S.family.metric c
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∀ Z : Test,
    let W := (hambient Z).choose
    let X := fun r x => (k (c - r) x)⁻¹ • W r x
    let g := fun r => S.family.metric (c - r)
    let e := fun r x => ambientGradientSquare (g r) (X r) x
    let en := fun r => ∫ x, k (c - r) x * e r x ∂riemannianVolumeMeasure I M (g r)
    let G := (hG Z).choose
    (∀ᵐ r ∂timeMeasure T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g r), G (r, x) ^ 2 = e r x) ∧
    (∀ᵐ r ∂timeMeasure T, Integrable (fun x => k (c - r) x * e r x)
      (riemannianVolumeMeasure I M (g r))) ∧
    Integrable en (timeMeasure T) ∧
    ∀ t : Icc (0 : ℝ) T,
      let action := ∫ r in (0 : ℝ)..(t : ℝ), en r
      0 ≤ action ∧ action ≤ 1 / 2 ∧
      ‖(hW Z t).choose‖ ^ 2 + 2 * action ≤
        ∫ x, k c x * q.inner x (Z.val x) (Z.val x) ∂riemannianVolumeMeasure I M q

open private spacetime_slice from RicciFlow.Analysis.Integration.L2.ScalarOpenSpacetime
open private window_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalGlobalGradientAction

omit [I.Boundaryless] in
private lemma observed_slice (V : TopologicalSpace.Opens M) (q : SmoothRiemannianMetric I M)
    (θ : M → ℝ) (G : ℝ × M → ℝ) (R : ℝ × V → ℝ) (r : ℝ)
    (h : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      |θ x| * G (r, x) = |θ x| * scalarOpenSpacetime V R (r, x)) :
    (fun x => |θ x| * G (r, x)) =ᵐ[riemannianVolumeMeasure I M q]
      fun x => |θ x| * (Subtype.val : V → M).extend (fun y => R (r, y)) 0 x := by
  filter_upwards [h] with x hx
  exact hx.trans (congrArg (fun z : ℝ => |θ x| * z) (spacetime_slice V R r x))

private lemma interior_clock (T : ℝ) : ∀ᵐ r ∂timeMeasure T, r ∈ Ioo (0 : ℝ) T := by
  unfold timeMeasure
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact self_mem_ae_restrict measurableSet_Ioo

set_option maxHeartbeats 3600000 in
-- Compare the original dependent carrier, clock and gradient witnesses after the timeout.
private theorem canonical_gradient_identification {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hcompact : canonicalCompactRealizationApplication S k hT ht hchart)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart)
    (hW : nativeCanonicalWeightedL2Contract S k hT ht)
    (hG : nativeCanonicalGlobalGradientDensityContract S k hT ht.choose.choose)
    (hAction : nativeCanonicalSpacetimeActionContract S k hT ht hW) :
    let q := S.family.metric c
    let Test := {Z : (∀ x : M, TangentSpace I x) //
      @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
    ∀ Z : Test,
      let W := (hambient Z).choose
      let X := fun r x => (k (c - r) x)⁻¹ • W r x
      let g := fun r => S.family.metric (c - r)
      let G := (hG Z).choose
      ∀ᵐ r ∂timeMeasure T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g r),
        G (r, x) ^ 2 = ambientGradientSquare (g r) (X r) x := by
  classical
  intro q Test Z W X g G
  let : SigmaFinite (riemannianVolumeMeasure I M q) := riemannianVolumeMeasure_sigmaFinite q
  apply ambient_gradient_exhaustion g T X G
  intro V χ hχ hc hs θ hθ hn
  let : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  refine (hAction V).elim fun F hF => ?_
  refine hF.elim fun L hL => ?_
  refine (hL.2 χ hχ hc hs).elim fun A h₁ => ?_
  refine h₁.elim fun hA h₂ => ?_
  refine h₂.elim fun hf h₃ => ?_
  refine h₃.elim fun ha h₄ => ?_
  refine h₄.elim fun _ hY => ?_
  refine (hY.2 Z).exists.elim fun Y hy => ?_
  refine hy.2.2.exists.elim fun R hR => ?_
  have ho := (hG Z).choose_spec.2.2.1 V χ hχ hc hs A hA hf ha Y hy.1 F L R hR.1 θ hθ hn
  filter_upwards [interior_clock T, hy.1, hR.1.2.1, Measure.ae_ae_of_ae_prod ho]
    with r hr hy' hR' hor
  let t := projIcc 0 T hT.le r
  have he : (t : ℝ) = r := congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self hr))
  have htr : (t : ℝ) ∈ Ioo (0 : ℝ) T := he.symm ▸ hr
  let f := fun x : V.val => χ x / k (c - t) x
  have hfc : HasCompactSupport f := by
    have hsub : tsupport f ⊆ tsupport (fun x : V.val => χ (x : M)) := by
      simp only [f, div_eq_mul_inv]
      exact tsupport_mul_subset_left
    exact (restrict_compactTest V.val χ hχ hc hs).2.1.of_isClosed_subset
      (isClosed_tsupport f) hsub
  have hx : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, X t x⟩ : TangentBundle I M)) :=
    contMDiffOn_univ.mp ((hambient Z).choose_spec.2.2.1.1.comp
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun x _ => ⟨htr, mem_univ x⟩))
  have hloc : ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
      θ x ≠ 0 → G (r, x) ^ 2 = ambientGradientSquare (g t) (X t) x := by
    have hb := F.metricBound (c - t) ⟨sub_le_sub_left t.2.2 c, sub_le_self c t.2.1⟩
    have hd := F.connectionBound (c - t) ⟨sub_le_sub_left t.2.2 c, sub_le_self c t.2.1⟩
    refine ambient_gradient_observation q (g t) V.val hb hd ⟨X t, hx⟩
      ((hchart V).choose Z t) _ (hcompact.1 V Z t htr) f (hf t) hfc A hA (ha t) (Y r)
      ?_ (fun x => R (r, x)) (fun x => G (r, x)) θ hR'.2 ?_ ?_ ?_
    · simpa only [projIcc_of_mem hT.le t.property] using hy'
    · exact observed_slice V.val q θ G R r hor
    · intro x h
      have hx' := (hn x (subset_tsupport θ h)).self_of_nhds
      exact hs (subset_tsupport χ (show χ x ≠ 0 from hx'.trans_ne one_ne_zero))
    · intro x h
      filter_upwards [continuous_subtype_val.continuousAt (hn x (subset_tsupport θ h))]
        with y hy₁
      change χ (y : M) = 1 at hy₁
      change f y • (hchart V).choose Z t y = (k (c - t) y)⁻¹ • W t y
      have hw : W t y = (hchart V).choose Z t y := (hambient Z).choose_spec.2.1 V t htr y
      have heq : f y = (k (c - t) y)⁻¹ := by simp only [f, hy₁, one_div]
      exact congrArg₂ (fun (a : ℝ) (v : TangentSpace I (y : M)) => a • v) heq hw.symm
  rw [he] at hloc
  exact hloc

set_option maxHeartbeats 1200000 in
-- Transfer the joint action with its original witnesses after the default-limit timeout.
private theorem smooth_action_application {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hki : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hkm : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hcompact : canonicalCompactRealizationApplication S k hT ht hchart)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart) :
    canonicalSmoothGradientActionApplication S k hT ht hchart hambient := by
  classical
  have hKD : Icc (c - T) c ⊆ D.regular := by
    intro r hr
    have hh := hreg (c - r) (by constructor <;> linarith only [hr.1, hr.2])
    simpa only [sub_sub_cancel] using hh
  have hW := native_canonical_weighted_L2 S hS k hk hpos hheat hT hKD hki hkm ht
  have hG := native_canonical_global_gradient_density S hS k hk hpos hheat hT hKD hki hkm ht
  have hA := native_canonical_spacetime_action S hS k hk hpos hheat hT hKD hki hkm ht hW
  have ha : nativeCanonicalGlobalGradientActionContract S k hT ht hW hG := by
    unfold nativeCanonicalGlobalGradientActionContract
    exact native_canonical_global_gradient_action S hS k hk hpos hheat hT hKD hki hkm ht hW hG
  have hi := canonical_gradient_identification S k hT ht hchart hcompact hambient hW hG hA
  unfold canonicalSmoothGradientActionApplication
  refine ⟨hW, hG, ?_⟩
  intro q Test Z W X g e en G
  have hid := hi Z
  unfold nativeCanonicalGlobalGradientActionContract at ha
  have hp := ha Z
  let pt := projIcc 0 T hT.le
  let p := fun r => c - pt r
  let b := fun r => ∫ x, k (p r) x * G (r, x) ^ 2
    ∂riemannianVolumeMeasure I M (S.family.metric (p r))
  have he : ∀ᵐ r ∂timeMeasure T,
      Integrable (fun x => k (c - r) x * e r x) (riemannianVolumeMeasure I M (g r)) ∧
      b r = en r := by
    filter_upwards [interior_clock T, hid, hp.2.1] with r hr hx hu
    have hpr : p r = c - r := by simp only [p, pt, projIcc_of_mem hT.le (Ioo_subset_Icc_self hr)]
    have hl : (fun x => k (c - r) x * G (r, x) ^ 2) =ᵐ[riemannianVolumeMeasure I M (g r)]
        fun x => k (c - r) x * e r x := hx.mono fun x hh => congrArg (k (c - r) x * ·) hh
    change Integrable (fun x => k (p r) x * G (r, x) ^ 2)
      (riemannianVolumeMeasure I M (S.family.metric (p r))) at hu
    dsimp only [b]
    rw [hpr] at hu ⊢
    exact ⟨hu.congr hl, integral_congr_ae hl⟩
  have heb : b =ᵐ[timeMeasure T] en := he.mono fun _ hh => hh.2
  refine ⟨hid, he.mono fun _ hh => hh.1, hp.2.2.1.congr heb, ?_⟩
  intro t action
  have hsource : (∫ x, k c x * q.inner x (Z.val x) (Z.val x)
      ∂riemannianVolumeMeasure I M q) ≤ 1 := by
    have hk0 := hpos c (hKD ⟨sub_le_self c hT.le, le_rfl⟩)
    refine le_trans (integral_mono_of_nonneg ?_ hki ?_) hkm
    · exact Eventually.of_forall fun x =>
        mul_nonneg (hk0 x).le (metric_inner_self_nonneg q x (Z.val x))
    · filter_upwards [Z.property.2] with x hx
      exact mul_le_of_le_one_right (hk0 x).le hx
  have hn := (hp.2.2.2 t).1
  have hl := (hp.2.2.2 t).2.1
  have hu := (hp.2.2.2 t).2.2
  have hw : (∫ r in (0 : ℝ)..(t : ℝ), b r) = action := window_congr t heb
  have hl' : 0 ≤ action := le_trans hl hw.le
  have hu' : ‖(hW Z t).choose‖ ^ 2 + 2 * action ≤
      ∫ x, k c x * q.inner x (Z.val x) (Z.val x) ∂riemannianVolumeMeasure I M q := by
    exact (congrArg (fun a => ‖(hW Z t).choose‖ ^ 2 + 2 * a) hw).symm.trans_le hu
  refine ⟨hl', ?_, hu'⟩
  have hb : 0 ≤ ‖(hW Z t).choose‖ ^ 2 := hn
  linarith only [hb, hu', hsource]

/-- The smooth ambient quotient has the original joint mass and sharp action budget. -/
theorem original_unit_sources_smooth_gradient_action {D : RealTimeInterval}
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
            canonicalSmoothGradientActionApplication S k hT ht hchart hambient := by
  intro hki hkm
  obtain ⟨ht, hw, hp⟩ := original_unit_sources_ambient_adjoint S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  refine ⟨ht, hw, ?_⟩
  revert hp
  repeat apply And.imp_right
  rintro ⟨hchart, hglobal, hweighted, hlength, hcompact, hambient⟩
  exact ⟨hchart, hglobal, hweighted, hlength, hcompact, hambient,
    smooth_action_application S hS k hk hpos hheat hT hreg hki hkm ht hchart hcompact hambient⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_smooth_gradient_action))
end MovingForcingConsumers
