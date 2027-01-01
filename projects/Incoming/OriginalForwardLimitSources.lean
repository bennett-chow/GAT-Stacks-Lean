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
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpBudget
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpContraction
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpInitial
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpEvolution
import OriginalForwardVariationalSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpPath
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpVariational
import OriginalForwardSharpSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpVariational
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

set_option maxHeartbeats 1200000 in
-- The dependent original-source signature exceeded the default at whnf.
private def canonicalForwardLimitApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart) : Prop :=
  let : ∀ V : AdjointCarrier M, SigmaCompactSpace V.val := fun V =>
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let q := S.family.metric c
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∃ w : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    w =ᵐ[riemannianVolumeMeasure I M q] (fun x => Real.sqrt (k c x)) ∧
  ∀ V : AdjointCarrier M,
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    let μ := fun r => riemannianVolumeMeasure I V.val (g r)
    let R := (exists_unique_native_vector_open_L2_restriction q V.val).choose
    let FV := (hw V).choose
    ∀ (s : ℝ) (hs : s ∈ Ioo (c - T) c),
      let t := (⟨c - s, sub_nonneg.mpr hs.2.le, (sub_lt_comm.mp hs.1).le⟩ : Icc (0 : ℝ) T)
      let L := vectorL2MetricEquiv qV (g s) (FV.metricBound s (Ioo_subset_Icc_self hs))
      ∀ (O : ℕ → TopologicalSpace.Opens M)
        (_hO : ∀ n, IsCompact (closure (O n : Set M))) (_hmono : Monotone O)
        (_hcover : (⋃ n, (O n : Set M)) = univ),
        let : ∀ n, SigmaCompactSpace (O n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen I (O n).isOpen)
        ∀ F : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (O n)) hT,
          let A := fun n => TensorL2 1 0 (q.restrictOpen (O n))
          let J := fun n => (exists_unique_native_vector_open_extension q (O n)).choose
          let P := fun n => R.comp ((J n).toContinuousLinearMap.comp
            ((ContinuousMap.evalCLM ℝ t).comp (F n).vectorL2))
          let H := fun n => (L.toContinuousLinearMap.comp (P n)).adjoint
          let hb0 : 0 < c - s := sub_pos.mpr hs.2
          let hbT : c - s ≤ T := (sub_lt_comm.mp hs.1).le
          let z : Icc (0 : ℝ) (c - s) := ⟨0, le_rfl, hb0.le⟩
          let d : Icc (0 : ℝ) (c - s) := ⟨c - s, hb0.le, le_rfl⟩
          let Q := fun n => L.toContinuousLinearMap.comp (R.comp (J n).toContinuousLinearMap)
          let Mv := fun n => vectorL2FamilyMass (q.restrictOpen (O n))
            (fun r => (S.family.metric (c - r)).restrictOpen (O n))
            (fun r (hr : r ∈ Icc (0 : ℝ) (c - s)) =>
              (F n).metricBound (c - r)
                ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩)
          let G := fun n => vectorL2MetricEquiv (q.restrictOpen (O n))
            ((S.family.metric s).restrictOpen (O n))
            ((F n).metricBound s (Ioo_subset_Icc_self hs))
          let EV := (exists_unique_native_vector_open_extension (S.family.metric s) V.val).choose
          let EO := fun n =>
            (exists_unique_native_vector_open_extension (S.family.metric s) (O n)).choose
          let φ := fun n (x : O n) => Real.sqrt (k c (x : M))
          ∃ B : ℕ → ℝ, ∃ hB : ∀ n, 0 ≤ B n,
          ∃ hφ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (φ n), ∃ ha : ∀ n x, |φ n x| ≤ B n,
          let Dg := fun n =>
            vectorL2Mul (q.restrictOpen (O n)) (φ n) (hφ n) (B n) (hB n) (ha n)
          ∀ β : Yuan.MovingSourceTrace.CovectorField I V.val, Pro.MovingMass.CovSmooth β →
            IsCompact (closure {x : V.val | β x ≠ 0}) →
            ∃ U : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
              (∀ x v, (g s).inner x v (U.val x) = β x v) ∧
              let e := fun x : V.val => k s x * (g s).inner x (U.val x) (U.val x)
              Integrable e (μ s) ∧
              let y := compactVectorToL2 (g s) U
              ∃ u : ∀ n, Icc (0 : ℝ) (c - s) → A n,
                (∀ n, Continuous (u n)) ∧
                (∀ n, nativeForwardSharpTrace (solutionOnRestrictOpen S (O n))
                  hT (F n) hb0 hbT (u n)) ∧
                (∀ n w, Mv n d w (u n d) = ⟪Q n w, y⟫_ℝ) ∧
                (∀ n, u n z = H n y) ∧
                (∀ᶠ n in atTop, EO n (G n (u n d)) = EV y) ∧
                (∀ᶠ n in atTop, ‖J n (Dg n (u n z))‖ ^ 2 ≤ ∫ x, e x ∂μ s) ∧
                let f := fun n => J n (Dg n (u n z))
                ∃ Y : TensorL2 1 0 q, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ‖Y‖ ^ 2 ≤ ∫ x, e x ∂μ s ∧
                  (∀ l : TensorL2 1 0 q →L[ℝ] ℝ,
                    Tendsto (fun n => l (f (σ n))) atTop (𝓝 (l Y))) ∧
                  ∀ Z : Test,
                    let PZ := (exists_unique_native_weighted_source_map q Z.val
                      Z.property.1 Z.property.2).choose w
                    let W := (hambient Z).choose
                    let X := fun x : V.val => (k s x)⁻¹ • W (c - s) x
                    let p := ∫ x : V.val, k s x * β x (X x) ∂μ s
                    Tendsto (fun n => ⟪PZ, f n⟫_ℝ) atTop (𝓝 p) ∧ ⟪PZ, Y⟫_ℝ = p

set_option maxHeartbeats 12000000 in
-- Specializing the original dependent paths exceeded the default at whnf.
private theorem forward_limit_application {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) (hp : ∀ x, 0 < k c x)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hchart : canonicalIntrinsicChartApplication S k hT ht)
    (hambient : canonicalAmbientAdjointApplication S k hT ht hchart)
    (hi : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hbud : canonicalForwardBudgetApplication S k hT ht hw hchart hambient) :
    canonicalForwardLimitApplication S k hT ht hw hchart hambient := by
  unfold canonicalForwardLimitApplication
  intro i q Tst
  have hemp (_n : ℕ) : IsCompact (closure ((⊥ : TopologicalSpace.Opens M) : Set M)) :=
    isCompact_empty.closure
  obtain ⟨w, hw'⟩ := (native_forward_sharp_limit q (k c) hp hi (fun _ => ⊥) hemp).1
  refine ⟨w, hw', ?_⟩
  intro V qV g μ R FV s hs t L O hO hmono hcover iO F A J P Htr hb0 hbT z d Q Mv G EV EO φ
  obtain ⟨B, hB, hφ, ha, hpath⟩ := hbud V s hs O hO hmono hcover F
  obtain ⟨b, hb, hlim⟩ := (native_forward_sharp_limit q (k c) hp hi O hO).2 w hw'
  refine ⟨B, hB, hφ, ha, ?_⟩
  intro Dg β hβ hc
  obtain ⟨U, hu, he, u, huc, htr, hd, hf, heq, hn, hall⟩ := hpath β hβ hc
  refine ⟨U, hu, he, u, huc, htr, hd, hf, heq, hn, ?_⟩
  intro f
  obtain ⟨Y, σ, hm, hy, hl, hid⟩ :=
    hlim B hB hφ ha (fun n => u n z) _ hn
  refine ⟨Y, σ, hm, hy, hl, ?_⟩
  intro Z PZ W X p
  have heZ := hid Z.val Z.property.1 Z.property.2
  have htZ := (hall Z b hb).1
  exact ⟨htZ.congr' (Eventually.of_forall fun n => (heZ.1 n).symm), heZ.2 p htZ⟩

/-- One weak limit of the chosen forward sequence realizes every canonical pairing. -/
theorem original_unit_sources_forward_limit {D : RealTimeInterval}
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
              canonicalForwardLimitApplication S k hT ht hw hchart hambient := by
  intro hki hkm
  obtain ⟨ht, hw, hp⟩ := original_unit_sources_forward_budget S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  refine ⟨ht, hw, ?_⟩
  revert hp
  repeat apply And.imp_right
  rintro ⟨hchart, hglobal, hweighted, hlength, hcompact, hambient, haction, hphysical,
    hterminal, htrans, hsharp, hvar, hpath, hevol, hinit, hcon, hbud⟩
  have hc : c ∈ D.regular := by simpa only [sub_zero] using hreg 0 ⟨le_rfl, hT.le⟩
  exact ⟨hchart, hglobal, hweighted, hlength, hcompact, hambient, haction, hphysical,
    hterminal, htrans, hsharp, hvar, hpath, hevol, hinit, hcon, hbud,
    forward_limit_application S k hT (hpos c hc) ht hw hchart hambient hki hbud⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_forward_limit))
end MovingForcingConsumers
