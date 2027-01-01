/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalNativeCoupledInteriorJetsSources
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

private def canonicalNativeSmoothApplication {D : RealTimeInterval}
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
          (∑ i, productJetNormSq (m + 1) (K i)) ≤ N m)

set_option maxHeartbeats 800000 in
-- Retained completed 200000/400000-limit failures in consumer-v01/v02/v03.
private theorem canonical_native_smooth {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ r ∈ Icc (0 : ℝ) T, c - r ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hsource : canonicalNativeCouplingApplication S k hT ht) :
    canonicalNativeSmoothApplication S k hT ht := by
  classical
  unfold canonicalNativeSmoothApplication
  intro q O _σ Test hc pt V qV g α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
    hcf η ξ hξ κ W ξs s t has hst htb Ω₁ Ω₂
    hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ u w hsu huw hwt Ω₃ hΩ₃ hΩ₃Ω₂ μ₃
  let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω₀)
  let μ₂ := (volume.restrict (Icc s t)).prod ((volume : Measure Eucl).restrict Ω₂)
  have hΩ₀c := hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s := hΩ₀Ω.trans (subset_closure.trans hΩs)
  let slab : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT :=
    Classical.choice (canonical_slab_nonempty S k hT ht hw V)
  have hmetric : ∀ r ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set V.val) qV (g (c - r)) slab.metricConstant := by
    intro r hr
    exact slab.metricBound (c - r) ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩
  have hg := reversed_metric_smooth (solutionOnRestrictOpen S V.val)
    (isSolutionOn_restrictOpen S hS V.val) c
  choose Nc hNc hchart using restricted_native_chart qV (fun r => g (c - r))
    (reversedInterval D c) hg hT hreg hmetric h0a.le hbT.le α hΩ₀ hΩ₀c hΩ₀s
  choose hf Γ A hΓ hA hm ha hb B hB hbnd N hN hZ using
    hsource V α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
      s t has hst htb Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ u w hsu huw hwt Ω₃ hΩ₃ hΩ₃Ω₂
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
  have hx20 : closure Ω₂ ⊆ Ω₀ := hΩ₂Ω₁.trans (subset_closure.trans hΩ₁Ω₀)
  have hΩ₂c := hΩ₀c.of_isClosed_subset isClosed_closure (hx20.trans subset_closure)
  have hΩ₂s := hx20.trans (subset_closure.trans hΩ₀s)
  have hstT : Icc s t ⊆ (reversedInterval D c).regular :=
    fun r hr => hreg r ⟨h0a.le.trans (has.le.trans hr.1), hr.2.trans (htb.le.trans hbT.le)⟩
  have hclosed : Icc s t ×ˢ closure Ω₂ ⊆ Ioo a b ×ˢ Ω₀ :=
    Set.prod_mono (fun _ hr => ⟨has.trans_le hr.1, hr.2.trans_lt htb⟩) hx20
  choose C hC hsm using native_coupled_smooth (ι := Fin (Module.finrank ℝ E))
    (fun r => g (c - r)) (reversedInterval D c) hg s t u w hsu huw hwt hstT
    α Ω₂ Ω₃ hΩ₂ hΩ₂c hΩ₂s hΩ₃ hΩ₃Ω₂ (Ioo a b ×ˢ Ω₀) (isOpen_Ioo.prod hΩ₀)
    hclosed a₀ b₀ ha hb
  have ht20 : Icc s t ⊆ Icc a b := Icc_subset_Icc has.le htb.le
  have ht32 : Icc u w ⊆ Icc s t := Icc_subset_Icc hsu.le hwt.le
  have hx20' : Ω₂ ⊆ Ω₀ := subset_closure.trans hx20
  have hx32 : Ω₃ ⊆ Ω₂ := subset_closure.trans hΩ₃Ω₂
  have h20 : μ₂ ≤ μ₀ := Measure.prod_mono
    (Measure.restrict_mono ht20 le_rfl) (Measure.restrict_mono hx20' le_rfl)
  have h32 : μ₃ ≤ μ₂ := Measure.prod_mono
    (Measure.restrict_mono ht32 le_rfl) (Measure.restrict_mono hx32 le_rfl)
  have he20 : μ₂ = μ₀.restrict (Icc s t ×ˢ Ω₂) := inner_product_measure ht20 hx20'
  have ho20 : Ioo s t ×ˢ Ω₂ ⊆ Ioo a b ×ˢ Ω₀ :=
    Set.prod_mono (Ioo_subset_Ioo has.le htb.le) hx20'
  have hk20 : Ioo s t ×ˢ Ω₂ ⊆ Icc s t ×ˢ Ω₂ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hθ := density_chart_smooth qV hg α (Subset.rfl (s :=
    Chart.chartTargetEuclid (I := I) α))
  have hc₀ := native_chart_coefficients (I := I)
    (T := reversedInterval D c) (g := fun r => g (c - r)) hg α
  have habS : Icc a b ⊆ (reversedInterval D c).regular :=
    fun r hr => hreg r ⟨h0a.le.trans hr.1, hr.2.trans hbT.le⟩
  have hθb := coefficient_jet_bounded_on_cylinder hΩ₀.measurableSet hΩ₀c
    hc₀.1 (Set.prod_mono habS hΩ₀s) hθ []
  have hθinner : ContDiffOn ℝ ∞ θ (Ioo u w ×ˢ Ω₃) := hθ.mono
    (Set.prod_mono (Ioo_subset_Icc_self.trans (ht32.trans hstT))
      ((hx32.trans hx20').trans (subset_closure.trans hΩ₀s)))
  refine ⟨hf, Γ, A, hΓ, hA, hm, ha, hb, B, hB, hbnd,
    fun m => C m * ((Nc + 1) * N),
    fun m => mul_nonneg (hC m) (mul_nonneg (add_nonneg hNc zero_le_one) hN), ?_⟩
  intro Z
  choose J v f Hess G Hn Dt Third Mixed QT RT Ft Ht Dtt Tt K NH hnorm hdata using hZ Z
  let ν := timeMeasure T
  let μ := (volume : Measure Eucl).restrict Ω₀
  let R := chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
  have hle : μ₀ ≤ ν.prod μ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc h0a.le hbT.le) le_rfl) le_rfl
  let Q := R.comp (scalarH1ToL2 qV)
  let P := fun l => scalarChartPartial qV α hΩ₀ hΩ₀c hΩ₀s l
  let Un := fun i => smallerLp hle
    (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν (v i)))
  let Dn := fun i l => smallerLp hle
    (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((P l).compLpL 2 ν (v i)))
  let U₂ := fun i => smallerLp h20 (Un i)
  let D₂ := fun i l => smallerLp h20 (Dn i l)
  let F₂ := fun i => smallerLp h20 (NH i)
  have hD₂ (i l) : HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂) (D₂ i l) (U₂ i) (some l) :=
    restrict_weak_lp h20 he20 ho20 hk20 (Un i) (Dn i l) (some l) ((hdata i).2.1 l)
  have hF₂ (i) : F₂ i =ᵐ[μ₂] fun p => (∑ j, a₀ i j p * U₂ j p) +
      ∑ j, ∑ l, b₀ i j l p * D₂ j l p := by
    filter_upwards [smallerLp_coeFn h20 (NH i), ae_mono h20 (hdata i).2.2.2.1,
      ae_all_iff.mpr (fun j => smallerLp_coeFn h20 (Un j)),
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun l => smallerLp_coeFn h20 (Dn j l)))]
      with p hp hf hu hd
    simpa only [U₂, D₂, hu, hd] using hp.trans hf
  have hPDE (i) : NormalizedChartEquation μ₂ (Ioo s t ×ˢ Ω₂) ρ Am (U₂ i) (D₂ i) (F₂ i) :=
    normalized_chart_equation_restrict h20 he20 ho20 hk20 ρ Am
      (Un i) (NH i) (Dn i) (hdata i).2.2.2.2
  have hresult := hsm U₂ F₂ D₂ hD₂ hF₂ hPDE
  obtain ⟨Vsm, hVsm, hUV, _hDV, _hFV, _hu, _hi, hVPDE, hVjets⟩ := hresult
  refine ⟨Vsm, hVsm, fun i => hθinner.mul (hVsm i), ?_, hVPDE, ?_⟩
  · intro i
    have hfirst := (hdata i).1.1.1.1.1.1.1
    have hj := same_chart_weighted_jet qV g h0a.le hbT.le α hΩ₀ hΩ₀c hΩ₀s
      (v i) (J i) hθb hfirst.2.2.2.2.2.2.1 hfirst.2.2.1
    have he : (fun p => θ p * Vsm i p) =ᵐ[μ₃] (fun p => J i [] p) := by
      filter_upwards [ae_mono (h32.trans h20) hj.1,
        ae_mono (h32.trans h20) (smallerLp_coeFn hle
          (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν (v i)))),
        ae_mono h32 (smallerLp_coeFn h20 (Un i)), hUV i] with p hj hu hv hw
      exact (hj.trans (congrArg (fun z => θ p * z) (hu.symm.trans (hv.symm.trans hw)))).symm
    filter_upwards [Measure.ae_ae_of_ae_prod he,
      ae_mono (Measure.restrict_mono (ht32.trans ht20) le_rfl) hfirst.2.2.2.1] with r hr hc
    exact Filter.EventuallyEq.trans hr
      (ae_mono (Measure.restrict_mono (hx32.trans hx20') le_rfl) hc)
  · have hrow (i) : ‖v i‖ ^ 2 + ‖f i‖ ^ 2 ≤ productJetNormSq 1 (J i) +
        ‖v i‖ ^ 2 + ‖f i‖ ^ 2 + (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) +
        (∑ l, ‖G i l‖ ^ 2) + (‖Dt i‖ ^ 2 + (∑ j, ∑ l, ‖Hn i j l‖ ^ 2) +
          (∑ j, ∑ l, ∑ m, ‖Third i j l m‖ ^ 2) + ∑ j, ‖Mixed i j‖ ^ 2) := by
      have hj := productJetNormSq_nonneg 1 (J i)
      have hh : 0 ≤ (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) + (∑ l, ‖G i l‖ ^ 2) +
          (‖Dt i‖ ^ 2 + (∑ j, ∑ l, ‖Hn i j l‖ ^ 2) +
            (∑ j, ∑ l, ∑ m, ‖Third i j l m‖ ^ 2) + ∑ j, ‖Mixed i j‖ ^ 2) := by positivity
      linarith only [hj, hh]
    have hsmall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
    have hrest : 0 ≤ (∑ i, ((∑ j, ∑ l, ∑ m, ‖QT i j l m‖ ^ 2) +
        ∑ j, ‖RT i j‖ ^ 2)) + (∑ i, ‖Ft i‖ ^ 2) +
        (∑ i, (‖Dtt i‖ ^ 2 + ∑ j, ∑ l, ‖Ht i j l‖ ^ 2)) +
        (∑ i, ‖Tt i‖ ^ 2) + ∑ i, productJetNormSq 2 (K i) := by
      have hk : 0 ≤ ∑ i, productJetNormSq 2 (K i) :=
        Finset.sum_nonneg fun i _ => productJetNormSq_nonneg 2 (K i)
      positivity
    have hnNH : 0 ≤ ∑ i, ‖NH i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnvf : 0 ≤ ∑ i, (‖v i‖ ^ 2 + ‖f i‖ ^ 2) := by positivity
    have hvf : (∑ i, (‖v i‖ ^ 2 + ‖f i‖ ^ 2)) ≤ N := by
      linarith only [hsmall, hnorm, hrest, hnNH]
    have hNH : (∑ i, ‖NH i‖ ^ 2) ≤ N := by
      linarith only [hsmall, hnorm, hrest, hnvf]
    have hnative := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hchart (v i) (f i)).1)
    simp only [← Finset.mul_sum] at hnative
    have hUD := hnative.trans (mul_le_mul_of_nonneg_left hvf hNc)
    have htotal : (∑ i, (‖Un i‖ ^ 2 + (∑ l, ‖Dn i l‖ ^ 2) + ‖NH i‖ ^ 2)) ≤
        (Nc + 1) * N := by
      rw [Finset.sum_add_distrib]
      linarith only [hUD, hNH]
    have hrestr : (∑ i, (‖U₂ i‖ ^ 2 + (∑ l, ‖D₂ i l‖ ^ 2) + ‖F₂ i‖ ^ 2)) ≤
        (∑ i, (‖Un i‖ ^ 2 + (∑ l, ‖Dn i l‖ ^ 2) + ‖NH i‖ ^ 2)) :=
      Finset.sum_le_sum fun i _ => add_le_add
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm h20 (Un i)) 2)
          (Finset.sum_le_sum fun l _ =>
            pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm h20 (Dn i l)) 2))
        (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm h20 (NH i)) 2)
    intro m
    obtain ⟨Ksm, hKsm, hn⟩ := hVjets m
    exact ⟨Ksm, fun i => ⟨(hKsm i).1.trans (hUV i), (hKsm i).2⟩,
      hn.trans (mul_le_mul_of_nonneg_left (hrestr.trans htotal) (hC m))⟩

theorem original_unit_sources_coupled_smooth {D : RealTimeInterval}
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
        canonicalNativeSmoothApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_coupled_interior_jets S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets,
    hcoupledStep, hcoupledInterior⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling, hsourceJets, hspatialJets, hcoupledStep,
    hcoupledInterior, canonical_native_smooth S hS k hT hreg ht hw hcoupling⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_coupled_smooth))
end MovingForcingConsumers
