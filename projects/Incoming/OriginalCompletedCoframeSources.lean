/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalNativeChartVectorSources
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

private def originalCarrierCoframeContractions {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (c : ℝ) : Prop :=
  ∀ V : {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))},
    let _ : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
    ∀ (r : ℝ) (α : V.val) (O O₀ : Set Eucl), IsOpen O₀ →
      ∀ hcf : nativeCompactCoordinateCoframeContract ((S.family.metric c).restrictOpen V.val)
        α O O₀, ∀ hf : Geometry.compactChartFrameContract (I := I) α hcf.choose,
      let W := (extChartAt I α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O₀
      ∃ ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, V.val; ℝ⟯,
        (∀ i x, ξ i x = Chart.chartPullback I α (fun y : Eucl => hcf.choose y * y i) x) ∧
        IsOpen W ∧
        (∀ y ∈ O₀ ∩ Chart.chartTargetEuclid (I := I) α,
          (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ W) ∧
        completedCoframeContractionContract ((S.family.metric r).restrictOpen V.val)
          hf.choose ξ W

private theorem coframe_on_original_carriers {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (c : ℝ) : originalCarrierCoframeContractions S c := by
  intro V _σ r α O O₀ hO₀ hcf hf
  dsimp only
  let η := hcf.choose
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have hd := hcf.choose_spec
  dsimp only at hd
  obtain ⟨_hη, _hηc, _hηs, hnear, hξ, _hvalues, _hpair, hrec⟩ := hd
  let ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, V.val; ℝ⟯ :=
    fun i => ⟨Chart.chartPullback I α (fun y : Eucl => η y * y i), (hξ i).1⟩
  have hW : IsOpen ((extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O₀) :=
    isOpen_extChartAt_preimage' α (hO₀.preimage (toEuclidean (E := E)).continuous)
  refine ⟨ξ, fun _ _ => rfl, hW, ?_, ?_⟩
  · intro y hy
    have hyt : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rcases hy.2 with ⟨z, hz, rfl⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    refine ⟨(extChartAt I α).map_target hyt, ?_⟩
    change toEuclidean (extChartAt I α ((extChartAt I α).symm _)) ∈ O₀
    rw [(extChartAt I α).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply]
    exact hy.1
  · apply completed_coframe_contraction ((S.family.metric r).restrictOpen V.val)
      (Module.finrank ℝ E) hf.choose ξ _ hW
    intro x hx
    let y := toEuclidean (extChartAt I α x)
    have hy : y ∈ O₀ := hx.2
    have hyt : y ∈ Chart.chartTargetEuclid (I := I) α :=
      ⟨extChartAt I α x, (extChartAt I α).map_source hx.1, rfl⟩
    have hκ : κ y = x := by
      change (extChartAt I α).symm ((toEuclidean (E := E)).symm
        (toEuclidean (extChartAt I α x))) = x
      rw [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I α).left_inv hx.1]
    have hηy : η y = 1 :=
      (show η =ᶠ[𝓝 y] (fun _ => 1) from hnear y (subset_closure hy)).eq_of_nhds
    have hframe (i) : (hf.choose i).val (κ y) = chartBasisVecFiber (I := I) α i (κ y) := by
      have hh := hf.choose_spec.2.2.1 y hyt i
      change (hf.choose i).val (κ y) = η y • chartBasisVecFiber (I := I) α i (κ y) at hh
      exact hh.trans (by rw [hηy, one_smul])
    have hs : ∀ v : TangentSpace I (κ y),
        v = ∑ l, mvfderiv I (ξ l) (κ y) v • (hf.choose l).val (κ y) := by
      intro v
      have hh := hrec y hy v
      simp only [inner_gradFun] at hh
      change v = ∑ l, mvfderiv I (ξ l) (κ y) v • chartBasisVecFiber (I := I) α l (κ y) at hh
      simpa only [hframe] using hh
    exact hκ ▸ hs

private def canonicalCoframeContractionApplication {D : RealTimeInterval}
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
  ∀ V : O,
    let qV := q.restrictOpen V.val
    ∀ (α : V.val) (Ω Ω₀ : Set Eucl), IsOpen Ω₀ →
      ∀ hcf : nativeCompactCoordinateCoframeContract qV α Ω Ω₀,
      ∀ hf : Geometry.compactChartFrameContract (I := I) α hcf.choose,
      let W := (extChartAt I α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' Ω₀
      ∃ ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, V.val; ℝ⟯,
        (∀ i x, ξ i x = Chart.chartPullback I α (fun y : Eucl => hcf.choose y * y i) x) ∧
        IsOpen W ∧
        ∀ (B : Fin (Module.finrank ℝ E) → ℝ) (hB : ∀ i, 0 ≤ B i)
          (hb : ∀ i x,
            Real.sqrt (qV.inner x (gradFun qV (ξ i) x) (gradFun qV (ξ i) x)) ≤ B i)
          (ψ : C^∞⟮I, V.val; ℝ⟯) (C : ℝ) (hC : 0 ≤ C)
          (hψ : ∀ x, Real.sqrt (qV.inner x (gradFun qV ψ x) (gradFun qV ψ x)) ≤ C),
          ∃ a : Fin (Module.finrank ℝ E) → compactlySupportedSmoothFunctions I V.val,
            (∀ i x, (a i).val x = qV.inner x (gradFun qV ψ x) ((hf.choose i).val x)) ∧
            ∀ (Z : Test) (r : Icc (0 : ℝ) T),
              ∀ᵐ x ∂riemannianVolumeMeasure I V.val qV, x ∈ W →
                vectorL2GradientContraction qV ψ ψ.contMDiff C hC hψ (hc.choose V Z r) x =
                  ∑ i, (a i).val x * vectorL2GradientContraction qV (ξ i) (ξ i).contMDiff
                    (B i) (hB i) (hb i) (hc.choose V Z r) x

set_option maxHeartbeats 400000 in
-- Retained completed default-limit failure in consumer-v01.
private theorem canonical_coframe_contraction {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) :
    canonicalCoframeContractionApplication S k hT ht := by
  classical
  unfold canonicalCoframeContractionApplication
  intro q O inst Test hc V qV α Ω Ω₀ hΩ₀ hcf hf W
  have hr := coframe_on_original_carriers S c V c α Ω Ω₀ hΩ₀ hcf hf
  obtain ⟨ξ, hξ, hW, _hκ, hcon⟩ := hr
  refine ⟨ξ, hξ, hW, ?_⟩
  intro B hB hb ψ C hC hψ
  have hresult := hcon B hB hb ψ C hC hψ
  obtain ⟨a, ha, hfor⟩ := hresult
  exact ⟨a, ha, fun Z r => hfor (hc.choose V Z r)⟩

theorem original_unit_sources_completed_coframe {D : RealTimeInterval}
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
        canonicalCoframeContractionApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_chart_vector S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets,
    hcoupledStep, hcoupledInterior, hsmooth, hchartVector⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets, hcoupledStep,
    hcoupledInterior, hsmooth, hchartVector, coframe_on_original_carriers S c,
    canonical_coframe_contraction S k hT ht⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_completed_coframe))
end MovingForcingConsumers
