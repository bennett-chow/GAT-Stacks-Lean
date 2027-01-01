/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalNativeTimeSources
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

private def canonicalIntrinsicChartApplication {D : RealTimeInterval}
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
    let g := fun t => (S.family.metric t).restrictOpen V.val
    ∃ Y : Test → ℝ → ∀ x : V.val, TangentSpace I x,
      (∀ Z : Test,
        let row := fun r => hc.choose V Z (pt r)
        let P := SmoothRowPatch qV row
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
          (fun p : ℝ × V.val => (⟨p.2, Y Z p.1 p.2⟩ : TangentBundle I V.val))
          (Ioo (0 : ℝ) T ×ˢ univ) ∧
        Geometry.nativeSmoothTangentTimeContract (Ioo (0 : ℝ) T) (Y Z) ∧
        (∀ p : P, ∀ r ∈ (SmoothRowPatch.timeSet p), ∀ x ∈ (SmoothRowPatch.spaceSet p),
          Y Z r x = (SmoothRowPatch.field p) r x) ∧
        ∀ (ψ : C^∞⟮I, V.val; ℝ⟯), HasCompactSupport ψ →
          ∀ (C : ℝ) (hC : 0 ≤ C)
            (hcψ : ∀ x, Real.sqrt (qV.inner x (gradFun qV ψ x) (gradFun qV ψ x)) ≤ C),
            ∀ r ∈ Ioo (0 : ℝ) T,
              let v := fun x => qV.inner x (gradFun qV ψ x) (Y Z r x)
              let f := vectorL2GradientContraction qV ψ ψ.contMDiff C hC hcψ (row r)
              scalarCompactPairingContract qV v f ∧
                scalarCompactPairingIdentificationContract qV v f) ∧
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
    let W := (extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' Ω₀
    let ξs := fun j => (⟨ξ j, hξ j⟩ : C^∞⟮I, V.val; ℝ⟯)
    ∀ (s t : ℝ), a < s → s < t → t < b →
    ∀ (Ω₁ Ω₂ : Set Eucl), IsOpen Ω₁ → closure Ω₁ ⊆ Ω₀ →
      IsOpen Ω₂ → closure Ω₂ ⊆ Ω₁ →
    ∀ (u w : ℝ), s < u → u < w → w < t →
    ∀ (Ω₃ : Set Eucl), IsOpen Ω₃ → closure Ω₃ ⊆ Ω₂ →
    let μ₃ := (volume.restrict (Icc u w)).prod ((volume : Measure Eucl).restrict Ω₃)
    ∃ hf : Geometry.compactChartFrameContract (I := I) α η,
    ∃ Γ A : Fin (Module.finrank ℝ E) → ℝ →
      compactlySupportedSmoothTangentSections (I := I) (M := V.val),
      (∀ i t x, (Γ i t).val x =
        Pro.MovingMass.vecCoefficient (g t) qV x (gradFun qV (ξ i) x)) ∧
      (∀ i t x, (A i t).val x = -vectorReconstructionAt x
        (Geometry.Connection.rawTensorConnLap (g t) 1 0
          (fun y => (compactTangentTensorEquiv (g t) (Γ i t)).toSection y) x) +
        ricciSharp (g t) x ((Γ i t).val x) +
          metricScalarAt (g t) x • (Γ i t).val x) ∧
    ∃ hm : ∀ i, movingFrameForcingCoefficientContract g D (Γ i) (A i) hf.choose ξs W,
      let aa := fun i t => ((hm i).choose t).choose.choose.choose
      let bb := fun i t => ((hm i).choose t).choose.choose.choose_spec.choose
      let A₀ := fun i j (p : ℝ × Eucl) => (aa i (c - p.1) j).val (κ p.2)
      let B₀ := fun i j l (p : ℝ × Eucl) => (bb i (c - p.1) j l).val (κ p.2)
      let θ := fun p : ℝ × Eucl => riemannianVolumeDensity qV (g (c - p.1)) (κ p.2)
      let ρ := fun p : ℝ × Eucl => densityOnEuclid (g (c - p.1)) α p.2
      let χ := fun p => (ρ p)⁻¹ * coefficientJet ρ [none] p
      let Am := fun l j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g (c - p.1)) α l j p.2
      let a₀ := nativeCouplingZeroCoeff A₀ B₀ θ χ
      let b₀ := nativeCouplingFirstCoeff B₀ θ
      (∀ i j, ContDiffOn ℝ ∞ (a₀ i j) (Ioo a b ×ˢ Ω₀)) ∧
      (∀ i j l, ContDiffOn ℝ ∞ (b₀ i j l) (Ioo a b ×ˢ Ω₀)) ∧
      ∃ (B : Fin (Module.finrank ℝ E) → ℝ) (hB : ∀ i, 0 ≤ B i)
        (hb : ∀ i x,
          Real.sqrt (qV.inner x (gradFun qV (ξ i) x) (gradFun qV (ξ i) x)) ≤ B i),
      ∃ N : ℕ → ℝ, (∀ m, 0 ≤ N m) ∧ ∀ Z : Test,
      ∃ Vsm : Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (Vsm i) (Ioo u w ×ˢ Ω₃)) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun p => θ p * Vsm i p) (Ioo u w ×ˢ Ω₃)) ∧
        (∀ i, ∀ᵐ r ∂volume.restrict (Icc u w),
          (fun y => θ (r, y) * Vsm i (r, y)) =ᵐ[volume.restrict Ω₃]
            fun y => vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
              (hc.choose V Z (pt r)) (κ y)) ∧
        (∀ i p, p ∈ Ioo u w ×ˢ Ω₃ → coefficientJet (Vsm i) [none] p =
          (∑ l, ∑ j, ((ρ p)⁻¹ * Am l j p) *
            coefficientJet (Vsm i) [some j, some l] p) +
          (∑ l, ((ρ p)⁻¹ * ∑ j, fderiv ℝ (fun y => Am l j (p.1, y)) p.2
            (EuclideanSpace.single j 1)) * coefficientJet (Vsm i) [some l] p) +
          ((∑ j, a₀ i j p * Vsm j p) +
            ∑ j, ∑ l, b₀ i j l p * coefficientJet (Vsm j) [some l] p)) ∧
        (∀ m, ∃ K : Fin (Module.finrank ℝ E) →
          List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₃,
          (∀ i, HasProductWeakJet (m + 1) μ₃ (Ioo u w ×ˢ Ω₃) (Vsm i) (K i)) ∧
          (∑ i, productJetNormSq (m + 1) (K i)) ≤ N m) ∧
        let Uglob := fun i (p : ℝ × Eucl) => (θ p)⁻¹ *
          qV.inner (κ p.2) (gradFun qV (ξ i) (κ p.2)) (Y Z p.1 (κ p.2))
        (∀ i, EqOn (Uglob i) (Vsm i) (Ioo u w ×ˢ Ω₃)) ∧
        (∀ i, ContDiffOn ℝ ∞ (Uglob i) (Ioo u w ×ˢ Ω₃)) ∧
        (∀ i z, EqOn (coefficientJet (Uglob i) z) (coefficientJet (Vsm i) z)
          (Ioo u w ×ˢ Ω₃)) ∧
        (∀ i p, p ∈ Ioo u w ×ˢ Ω₃ → coefficientJet (Uglob i) [none] p =
          (∑ l, ∑ j, ((ρ p)⁻¹ * Am l j p) *
            coefficientJet (Uglob i) [some j, some l] p) +
          (∑ l, ((ρ p)⁻¹ * ∑ j, fderiv ℝ (fun y => Am l j (p.1, y)) p.2
            (EuclideanSpace.single j 1)) * coefficientJet (Uglob i) [some l] p) +
          ((∑ j, a₀ i j p * Uglob j p) +
            ∑ j, ∑ l, b₀ i j l p * coefficientJet (Uglob j) [some l] p)) ∧
        ∀ p ∈ Ioo u w ×ˢ Ω₃, deriv (fun r => Y Z r (κ p.2)) p.1 =
          rawBundleConnLap (g (c - p.1)) (LeviCivita (g (c - p.1)))
            (Y Z p.1) (κ p.2) -
          ricciSharp (g (c - p.1)) (κ p.2) (Y Z p.1 (κ p.2)) -
          metricScalarAt (g (c - p.1)) (κ p.2) • Y Z p.1 (κ p.2)

set_option maxHeartbeats 800000 in
-- Elaborate the unchanged dependent witness package after recorded bounded timeouts.
private theorem canonical_intrinsic_chart {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hsource : canonicalNativeTimeApplication S k hT ht) :
    canonicalIntrinsicChartApplication S k hT ht := by
  classical
  unfold canonicalIntrinsicChartApplication
  intro q O inst Test hc pt V qV g
  let hv := hsource V
  let Y := hv.choose
  have hY := hv.choose_spec.1
  refine ⟨Y, hY, ?_⟩
  intro α Ω hΩ hΩc hΩs a b ha hab hb Ω₀ hΩ₀ hΩ₀Ω hcf η ξ hξ κ W ξs
    s t has hst htb Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ u w hsu huw hwt Ω₃ hΩ₃ hΩ₃Ω₂ μ₃
  have hdata := hv.choose_spec.2 α Ω hΩ hΩc hΩs a b ha hab hb Ω₀ hΩ₀ hΩ₀Ω
    s t has hst htb Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ u w hsu huw hwt Ω₃ hΩ₃ hΩ₃Ω₂
  let hf := hdata.choose
  let hΓs := hdata.choose_spec
  let Γ := hΓs.choose
  let hAs := hΓs.choose_spec
  let A := hAs.choose
  have hΓ := hAs.choose_spec.1
  have hA := hAs.choose_spec.2.1
  let hms := hAs.choose_spec.2.2
  let hm := hms.choose
  have hcoeff := hms.choose_spec
  have ha₀ := hcoeff.1
  have hb₀ := hcoeff.2.1
  let hBs := hcoeff.2.2
  let B := hBs.choose
  let hB := hBs.choose_spec.choose
  let hbound := hBs.choose_spec.choose_spec.choose
  let hNs := hBs.choose_spec.choose_spec.choose_spec
  let N := hNs.choose
  have hN := hNs.choose_spec.1
  have hZ := hNs.choose_spec.2
  refine ⟨hf, Γ, A, hΓ, hA, hm, ha₀, hb₀, B, hB, hbound, N, hN, ?_⟩
  intro Z
  let hz := hZ Z
  let Vsm := hz.choose
  have hvsm := hz.choose_spec.1
  have hθv := hz.choose_spec.2.1
  have hid := hz.choose_spec.2.2.1
  have hpdesm := hz.choose_spec.2.2.2.1
  have hjets := hz.choose_spec.2.2.2.2.1
  have hu := hz.choose_spec.2.2.2.2.2
  refine ⟨Vsm, hvsm, hθv, hid, hpdesm, hjets, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, ?_⟩
  have hJ : Ioo u w ⊆ Ioo (0 : ℝ) T := by
    intro r hr
    constructor <;> linarith only [hr.1, hr.2, ha, has, hsu, hwt, htb, hb]
  have h30 : Ω₃ ⊆ Ω₀ := subset_closure.trans
    (hΩ₃Ω₂.trans (subset_closure.trans (hΩ₂Ω₁.trans (subset_closure.trans hΩ₁Ω₀))))
  have h3t : Ω₃ ⊆ Chart.chartTargetEuclid (I := I) α :=
    h30.trans (subset_closure.trans (hΩ₀Ω.trans (subset_closure.trans hΩs)))
  have hW : IsOpen W :=
    isOpen_extChartAt_preimage' α (hΩ₀.preimage (toEuclidean (E := E)).continuous)
  have hκ (y : Eucl) (hy : y ∈ Ω₃) : κ y ∈ W := by
    have hyt : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      have hy' := h3t hy
      rwa [Chart.chartTargetEuclid_eq_preimage_symm] at hy'
    refine ⟨(extChartAt I α).map_target hyt, ?_⟩
    change toEuclidean (extChartAt I α ((extChartAt I α).symm
      ((toEuclidean (E := E)).symm y))) ∈ Ω₀
    rw [(extChartAt I α).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply]
    exact h30 hy
  have hspan : ∀ x ∈ W, ∀ v : TangentSpace I x,
      v = ∑ l, mvfderiv I (ξs l : V.val → ℝ) x v • (hf.choose l).val x :=
    fun x hx => chart_frame_spans qV α Ω Ω₀ hcf hf x hx
  have hframe : ∀ y ∈ Ω₃, ∀ l, (hf.choose l).val (κ y) =
      chartBasisVecFiber (I := I) α l (κ y) := by
    intro y hy l
    exact (hf.choose_spec.2.2.2 y (h3t hy)
      (hcf.choose_spec.2.2.2.1 y (subset_closure (h30 hy))) l).self_of_nhds
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × V.val => (⟨p.2, Y Z p.1 p.2⟩ : TangentBundle I V.val))
      (Ioo u w ×ˢ univ) := ((hY Z).1).mono (prod_mono hJ Subset.rfl)
  exact native_chart_intrinsic_pde (solutionOnRestrictOpen S V.val)
    (isSolutionOn_restrictOpen S hS V.val) qV c (Ioo u w) isOpen_Ioo
    (fun r hr => hreg r (Ioo_subset_Icc_self (hJ hr))) α Ω₃ hΩ₃ h3t
    hf.choose ξs W hW hκ hspan hframe (fun i r => Γ i (c - r)) (fun i r => A i (c - r))
    (fun i r => hΓ i (c - r)) (fun i r => hA i (c - r))
    (fun i r => ((hm i).choose (c - r)).choose.choose) (Y Z) hs hu.2.1 hu.2.2.2

theorem original_unit_sources_intrinsic_chart {D : RealTimeInterval}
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
        canonicalIntrinsicChartApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_native_time S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets,
    hcoupledStep, hcoupledInterior, hsmooth, hchartVector, hcoframe, hcanonical,
    hoverlap, hglue, hcont, hpair, hglobal, hphysical, hchartPDE,
    hintrinsic, hlocalIntrinsic, hcriterion, hop, hnativeTime⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets, hcoupledStep,
    hcoupledInterior, hsmooth, hchartVector, hcoframe, hcanonical,
    hoverlap, hglue, hcont, hpair, hglobal, hphysical,
    hchartPDE, hintrinsic, hlocalIntrinsic, hcriterion, hop,
    hnativeTime, canonical_intrinsic_chart S hS k hT hreg ht hnativeTime⟩



run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_intrinsic_chart))
end MovingForcingConsumers
