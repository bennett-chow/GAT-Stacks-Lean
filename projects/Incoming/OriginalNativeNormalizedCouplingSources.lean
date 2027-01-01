/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalNativeMetricJetsSources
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

set_option maxHeartbeats 400000 in
-- Retained completed default-limit failure in consumer-v01 at the native L2 interface.
private lemma restricted_native_chart (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) {T C a b : ℝ} (hT : 0 < T)
    (hKD : Icc (0 : ℝ) T ⊆ D.regular)
    (hb : ∀ r ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (h0a : 0 ≤ a) (hbT : b ≤ T) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    let ν := timeMeasure T
    let μ := ν.prod ((volume : Measure Eucl).restrict O)
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O)
    let R := chartRestrictionLp q α hO.measurableSet hOc hOs 2
    let Q := R.comp (scalarH1ToL2 q)
    let P := fun l => scalarChartPartial q α hO hOc hOs l
    let hle : μ₀ ≤ μ := Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc h0a hbT) le_rfl) le_rfl
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
    let A := fun l j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α l j p.2
    ∃ Nc : ℝ, 0 ≤ Nc ∧ ∀ (v : timeL2 (TensorH1Compl q 0 0) T)
      (f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T),
      let U := smallerLp hle (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (Q.compLpL 2 ν v))
      let DU := fun l => smallerLp hle (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((P l).compLpL 2 ν v))
      let F := smallerLp hle (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (R.compLpL 2 ν f))
      (‖U‖ ^ 2 + ∑ l, ‖DU l‖ ^ 2) ≤ Nc * (‖v‖ ^ 2 + ‖f‖ ^ 2) ∧
      (∀ l, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ O) (DU l) U (some l)) ∧
      (nativeScalarSpacetimeTesting q g hT v f →
        ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ O →
          (∫ p, ρ p * U p * fderiv ℝ φ p (jetDirection none) ∂μ₀) =
            (∑ l, ∑ j, ∫ p, A l j p * DU l p *
              fderiv ℝ φ p (jetDirection (some j)) ∂μ₀) -
              ∫ p, ρ p * F p * φ p ∂μ₀) := by
  intro ν μ μ₀ R Q P hle ρ A
  choose Nc hNc hc using native_scalar_chart_spacetime q g D hg hT hKD hb α hO hOc hOs
  have hcoeff := native_chart_coefficients (I := I) (T := D) (g := g) hg α
  have hΓ := hcoeff.1
  have hρ := hcoeff.2.1
  have hA := hcoeff.2.2.1
  have hclosed := Set.prod_mono hKD hOs
  have hopen := (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed
  have hρb : MemLp ρ ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hclosed hρ []
  have hrest : μ₀ = μ.restrict (Icc a b ×ˢ O) :=
    inner_product_measure (Icc_subset_Icc h0a hbT) Subset.rfl
  have hs := Set.prod_mono (Ioo_subset_Ioo h0a hbT) (Subset.rfl (s := O))
  have hk := Set.prod_mono (Ioo_subset_Icc_self (a := a) (b := b)) (Subset.rfl (s := O))
  refine ⟨Nc, zero_le_one.trans hNc, ?_⟩
  intro v f U DU F
  let Uraw := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
  let Draw := fun l => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    ((P l).compLpL 2 ν v)
  let Fraw := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν f)
  have hd := hc v f
  have hD (l) : HasProductWeakDerivative μ (Ioo (0 : ℝ) T ×ˢ O)
      (Draw l) Uraw (some l) :=
    product_weak_derivative_of_slice l (hd.2.2.2.2.1.mono fun _ ht => ht l)
  refine ⟨?_, fun l => restrict_weak_lp hle hrest hs hk Uraw (Draw l) (some l) (hD l), ?_⟩
  · have hnU := pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle Uraw) 2
    have hnD := Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
      pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (Draw l)) 2)
    have hn := hd.1
    linarith only [hn, hnU, hnD, sq_nonneg ‖Fraw‖]
  · intro hw φ hφ hφc hφs
    let S := scalarLpMultiplier hρb Fraw
    have hS : S =ᵐ[μ] fun p => ρ p * Fraw p := scalarLpMultiplier_coeFn hρb Fraw
    have he := physical_weighted_equation (isOpen_Ioo.prod hO) ρ A
      (fun l j => (hA l j).continuousOn.mono hopen) Uraw Fraw S Draw hS
      (fun ψ hψ hψc hψs => (hd.2.2.2.2.2 hw ψ hψ hψc hψs).2.2.2)
    have her := weighted_chart_equation_restrict hle hrest hs hk ρ A Uraw S Draw he
      φ hφ hφc hφs
    rw [her]
    congr 1
    apply integral_congr_ae
    filter_upwards [smallerLp_coeFn hle S, ae_mono hle hS, smallerLp_coeFn hle Fraw]
      with p hp hq hr
    rw [hp, hq, hr]

set_option maxHeartbeats 400000 in
-- Retained completed default-limit failure of the dependent predicate in consumer-v06.
private def canonicalNativeCouplingApplication {D : RealTimeInterval}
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
    ∀ (a b : ℝ) (h0a : 0 < a), a < b → ∀ hbT : b < T,
    ∀ (Ω₀ : Set Eucl) (hΩ₀ : IsOpen Ω₀), ∀ hΩ₀Ω : closure Ω₀ ⊆ Ω,
    let hcf := native_compact_coordinate_coframe qV α hΩ hΩc hΩs hΩ₀Ω
    let η := hcf.choose
    let ξ := fun i : Fin (Module.finrank ℝ E) =>
      Chart.chartPullback I α (fun y : Eucl => η y * y i)
    let hξ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (ξ i) := fun i => (hcf.choose_spec.2.2.2.2.1 i).1
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω₀)
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let hΩ₀c : IsCompact (closure Ω₀) :=
      hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
    let hΩ₀s : closure Ω₀ ⊆ Chart.chartTargetEuclid (I := I) α :=
      hΩ₀Ω.trans (subset_closure.trans hΩs)
    let W := (extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' Ω₀
    let ξs := fun j => (⟨ξ j, hξ j⟩ : C^∞⟮I, V.val; ℝ⟯)
    ∀ (s t : ℝ), a < s → s < t → t < b →
    ∀ (Ω₁ Ω₂ : Set Eucl), IsOpen Ω₁ → closure Ω₁ ⊆ Ω₀ →
      IsOpen Ω₂ → closure Ω₂ ⊆ Ω₁ →
    let μ₁ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω₁)
    let μ₂ := (volume.restrict (Icc s t)).prod ((volume : Measure Eucl).restrict Ω₂)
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
      ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
      ∃ J : Fin (Module.finrank ℝ E) →
        List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
      ∃ v : Fin (Module.finrank ℝ E) → timeL2 (TensorH1Compl qV 0 0) T,
      ∃ f : Fin (Module.finrank ℝ E) →
        timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I V.val qV)) T,
      ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
      let ν := timeMeasure T
      let μ := (volume : Measure Eucl).restrict Ω₀
      let R := chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
      let hle : μ₀ ≤ ν.prod μ :=
        Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc h0a.le hbT.le) le_rfl) le_rfl
      let F := fun i => smallerLp hle
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν (f i)))
      ∃ G : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
      ∃ Hn : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₁,
      ∃ Dt : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₁,
      ∃ Third : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
      ∃ Mixed : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
      ∃ QT : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
      ∃ RT : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
      ∃ Ft : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
      ∃ Ht : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₃,
      ∃ Dtt : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₃,
      ∃ Tt : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₃,
      ∃ K : Fin (Module.finrank ℝ E) → List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₃,
      ∃ NH : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
      let Q := R.comp (scalarH1ToL2 qV)
      let P := fun l => scalarChartPartial qV α hΩ₀ hΩ₀c hΩ₀s l
      let Un := fun i => smallerLp hle
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν (v i)))
      let Dn := fun i l => smallerLp hle
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((P l).compLpL 2 ν (v i)))
      (∑ i, (productJetNormSq 1 (J i) + ‖v i‖ ^ 2 + ‖f i‖ ^ 2 +
        (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) + (∑ l, ‖G i l‖ ^ 2) +
        (‖Dt i‖ ^ 2 + (∑ j, ∑ l, ‖Hn i j l‖ ^ 2) +
          (∑ j, ∑ l, ∑ m, ‖Third i j l m‖ ^ 2) + ∑ j, ‖Mixed i j‖ ^ 2))) +
        (∑ i, ((∑ j, ∑ l, ∑ m, ‖QT i j l m‖ ^ 2) + ∑ j, ‖RT i j‖ ^ 2)) +
        (∑ i, ‖Ft i‖ ^ 2) +
        (∑ i, (‖Dtt i‖ ^ 2 + ∑ j, ∑ l, ‖Ht i j l‖ ^ 2)) + (∑ i, ‖Tt i‖ ^ 2) +
        (∑ i, productJetNormSq 2 (K i)) + (∑ i, ‖NH i‖ ^ 2) ≤ N ∧
      ∀ i,
        ((((((((∀ l, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ Ω₀) (G i l) (F i) (some l) ∧
          (G i l =ᵐ[μ₀] fun p =>
            (∑ j, ((aa i (c - p.1) j).val (κ p.2) * J j [some l] p +
              coefficientJet (fun z => (aa i (c - z.1) j).val (κ z.2)) [some l] p *
                J j [] p)) +
              ∑ j, ∑ k, ((bb i (c - p.1) j k).val (κ p.2) * Hess j k l p +
                coefficientJet (fun z => (bb i (c - z.1) j k).val (κ z.2)) [some l] p *
                  J j [some k] p))) ∧
        (∀ j l, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ Ω₀)
          (Hess i j l) (J i [some j]) (some l)) ∧
        HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ Ω₀) (J i []) (J i) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b),
          (fun y => J i [] (r, y)) =ᵐ[volume.restrict Ω₀]
            fun y => vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
              (hc.choose V Z (pt r)) (κ y)) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b),
          MemWkp 2 2 (fun y => J i [] (r, y)) Ω₀) ∧
        nativeScalarSpacetimeTesting qV (fun r => g (c - r)) hT (v i) (f i) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b),
          chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
            (scalarH1ToL2 qV (v i r)) =ᵐ[volume.restrict Ω₀] fun y =>
              riemannianVolumeDensity (g (c - r)) qV (κ y) * J i [] (r, y)) ∧
        ∀ᵐ r ∂volume.restrict (Icc a b),
          chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2 (f i r)
            =ᵐ[volume.restrict Ω₀] fun y =>
              (∑ j, J j [] (r, y) * (aa i (c - r) j).val (κ y)) +
                ∑ j, ∑ l, J j [some l] (r, y) * (bb i (c - r) j l).val (κ y)) ∧
        let Q := R.comp (scalarH1ToL2 qV)
        let P := fun j => scalarChartPartial qV α hΩ₀ hΩ₀c hΩ₀s j
        let Wn := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν (v i))
        let Dn := fun j => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          ((P j).compLpL 2 ν (v i))
        (∀ j l, HasProductWeakDerivative μ₁ (Ioo a b ×ˢ Ω₁)
          (Hn i j l) (fun p => Dn j p) (some l)) ∧
        HasProductWeakDerivative μ₁ (Ioo a b ×ˢ Ω₁) (Dt i) (fun p => Wn p) none ∧
        (∀ j l m, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
          (Third i j l m) (fun p => Hn i j l p) (some m)) ∧
        (∀ j, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
          (Mixed i j) (fun p => Dn j p) none) ∧
        ∀ j, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
          (Mixed i j) (fun p => Dt i p) (some j)) ∧
        (∀ j l m, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
          (QT i j l m) (fun p => Hess i j l p) (some m)) ∧
        (∀ j, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
          (RT i j) (fun p => J i [some j] p) none) ∧
        ∀ j, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
          (RT i j) (fun p => J i [none] p) (some j)) ∧
        HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂) (Ft i) (fun p => F i p) none ∧
        Ft i =ᵐ[μ₂] fun p =>
          (∑ j, ((aa i (c - p.1) j).val (κ p.2) * J j [none] p +
            coefficientJet (fun z => (aa i (c - z.1) j).val (κ z.2)) [none] p * J j [] p)) +
          ∑ j, ∑ l, ((bb i (c - p.1) j l).val (κ p.2) * RT j l p +
            coefficientJet (fun z => (bb i (c - z.1) j l).val (κ z.2)) [none] p *
              J j [some l] p)) ∧
        (∀ j l, HasProductWeakDerivative μ₃ (Ioo u w ×ˢ Ω₃)
          (Ht i j l) (fun p => Mixed i j p) (some l)) ∧
        (∀ j l, HasProductWeakDerivative μ₃ (Ioo u w ×ˢ Ω₃)
          (Ht i j l) (fun p => Hn i j l p) none) ∧
        HasProductWeakDerivative μ₃ (Ioo u w ×ˢ Ω₃) (Dtt i) (fun p => Dt i p) none) ∧
        HasProductWeakDerivative μ₃ (Ioo u w ×ˢ Ω₃) (Tt i)
          (fun p => J i [none] p) none) ∧
        HasProductWeakJet 2 μ₃ (Ioo u w ×ˢ Ω₃) (fun p => J i [] p) (K i) ∧
        (∀ z, z.length ≤ 1 → K i z =ᵐ[μ₃] J i z) ∧
        (∀ j l, K i [some l, some j] =ᵐ[μ₃] Hess i j l) ∧
        (∀ j, K i [none, some j] =ᵐ[μ₃] RT i j) ∧
        (∀ j, K i [some j, none] =ᵐ[μ₃] RT i j) ∧ K i [none, none] = Tt i) ∧
        (∀ l, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ Ω₀) (Dn i l) (Un i) (some l)) ∧
        (NH i =ᵐ[μ₀] fun p => F i p - χ p * Un i p) ∧
        (NH i =ᵐ[μ₀] fun p => (∑ j, a₀ i j p * Un j p) +
          ∑ j, ∑ l, b₀ i j l p * Dn j l p) ∧
        (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
          (∫ p, ρ p * Un i p * fderiv ℝ φ p (jetDirection none) ∂μ₀) =
            (∑ l, ∑ j, ∫ p, Am l j p * Dn i l p *
              fderiv ℝ φ p (jetDirection (some j)) ∂μ₀) -
            ∫ p, (ρ p * NH i p + coefficientJet ρ [none] p * Un i p) * φ p ∂μ₀)

set_option maxHeartbeats 800000 in
-- Retained completed 200000/400000-limit failures in consumer-v07/v08.
private theorem canonical_native_coupling {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ r ∈ Icc (0 : ℝ) T, c - r ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hsource : canonicalSecondJetApplication S k hT ht) :
    canonicalNativeCouplingApplication S k hT ht := by
  classical
  unfold canonicalNativeCouplingApplication
  intro q O _σ Test hc pt V qV g α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
    hcf η ξ hξ μ₀ κ hΩ₀c hΩ₀s W ξs s t has hst htb Ω₁ Ω₂
    hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ μ₁ μ₂ u w hsu huw hwt Ω₃ hΩ₃ hΩ₃Ω₂ μ₃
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
  choose hf Γ A hΓ hA hm B hB hb N hN hZ using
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
  have habS : ∀ r ∈ Icc a b, c - r ∈ D.regular :=
    fun r hr => hreg r ⟨h0a.le.trans hr.1, hr.2.trans hbT.le⟩
  have hca (i j) : ContDiffOn ℝ ∞ (A₀ i j) (Ioo a b ×ˢ Ω₀) ∧
      ∀ z, MemLp (coefficientJet (A₀ i j) z) ∞ μ₀ :=
    reversed_chart_coefficient c (fun p : ℝ × V.val => (aa i p.1 j).val p.2)
      ((hm i).choose_spec.1 j) α hΩ₀ hΩ₀c hΩ₀s habS
  have hcb (i j l) : ContDiffOn ℝ ∞ (B₀ i j l) (Ioo a b ×ˢ Ω₀) ∧
      ∀ z, MemLp (coefficientJet (B₀ i j l) z) ∞ μ₀ :=
    reversed_chart_coefficient c (fun p : ℝ × V.val => (bb i p.1 j l).val p.2)
      ((hm i).choose_spec.2.1 j l) α hΩ₀ hΩ₀c hΩ₀s habS
  have hcoeff := native_chart_coefficients (I := I)
    (T := reversedInterval D c) (g := fun r => g (c - r)) hg α
  have hΓo := hcoeff.1
  have hρ := hcoeff.2.1
  have hρpos := hcoeff.2.2.2
  have hclosed := Set.prod_mono habS hΩ₀s
  have hopen := (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed
  have hθ := density_chart_smooth qV hg α (Subset.rfl (s :=
    Chart.chartTargetEuclid (I := I) α))
  have hθb := coefficient_jet_bounded_on_cylinder hΩ₀.measurableSet hΩ₀c
    hΓo hclosed hθ
  have hχ : ContDiffOn ℝ ∞ χ
      ((reversedInterval D c).regular ×ˢ Chart.chartTargetEuclid (I := I) α) :=
    (hρ.inv hρpos).mul (coefficient_jet_smooth hΓo hρ [none])
  have hχb : MemLp χ ∞ μ₀ :=
    coefficient_jet_bounded_on_cylinder hΩ₀.measurableSet hΩ₀c hΓo hclosed hχ []
  have hμΩ := product_measure_ae_interior hΩ₀.measurableSet (a := a) (b := b)
  have hρχ : ∀ᵐ p ∂μ₀, ρ p * χ p = coefficientJet ρ [none] p := by
    filter_upwards [hμΩ] with p hp
    dsimp only [χ]
    rw [← mul_assoc, mul_inv_cancel₀ (hρpos p (hopen hp)), one_mul]
  have hn := native_normalized_coupling μ₀ (Ioo a b ×ˢ Ω₀) (isOpen_Ioo.prod hΩ₀)
    hμΩ A₀ B₀ θ χ ρ Am (fun i j => (hca i j).1) (fun i j l => (hcb i j l).1)
    (hθ.mono hopen) (hχ.mono hopen) (fun i j => (hca i j).2 [])
    (fun i j l => (hcb i j l).2 []) (fun z _ => hθb z) hχb hρχ
  choose C hC hcouple using hn.2.2
  refine ⟨hf, Γ, A, hΓ, hA, hm, hn.1, hn.2.1, B, hB, hb,
    (1 + C * Nc) * N, by positivity, ?_⟩
  intro Z
  choose J v f Hess G Hn Dt Third Mixed QT RT Ft Ht Dtt Tt K hnorm hdata using hZ Z
  let ν := timeMeasure T
  let μ := (volume : Measure Eucl).restrict Ω₀
  let R := chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
  have hle : μ₀ ≤ ν.prod μ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc h0a.le hbT.le) le_rfl) le_rfl
  let F := fun i => smallerLp hle
    (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν (f i)))
  let Q := R.comp (scalarH1ToL2 qV)
  let P := fun l => scalarChartPartial qV α hΩ₀ hΩ₀c hΩ₀s l
  let Un := fun i => smallerLp hle
    (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν (v i)))
  let Dn := fun i l => smallerLp hle
    (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((P l).compLpL 2 ν (v i)))
  have hfirst (i) := (hdata i).1.1.1.1.1.1
  have hnative (i) := hchart (v i) (f i)
  have hJ (i) : HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ Ω₀)
      (fun p => θ p * Un i p) (J i) := by
    have hj := same_chart_weighted_jet qV g h0a.le hbT.le α hΩ₀ hΩ₀c hΩ₀s
      (v i) (J i) (hθb []) (hfirst i).2.2.2.2.2.2.1 (hfirst i).2.2.1
    refine ⟨?_, hj.2⟩
    filter_upwards [hj.1, smallerLp_coeFn hle
      (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν (v i)))]
      with p hp hq
    exact hp.trans (congrArg (fun z => θ p * z) hq.symm)
  have hF (i) : F i =ᵐ[μ₀] fun p =>
      (∑ j, A₀ i j p * J j [] p) + ∑ j, ∑ l, B₀ i j l p * J j [some l] p :=
    chart_source_identification qV h0a.le hbT.le α hΩ₀ hΩ₀c hΩ₀s (f i) J
      (A₀ i) (B₀ i) (fun j => (hca i j).2 []) (fun j l => (hcb i j l).2 [])
      (hfirst i).2.2.2.2.2.2.2
  choose NH hNHn hNHe hNHf hNHp using hcouple Un F Dn J
    (fun i => (hnative i).2.1) hJ hF
    (fun i => (hnative i).2.2 (hfirst i).2.2.2.2.2.1)
  refine ⟨J, v, f, Hess, G, Hn, Dt, Third, Mixed, QT, RT, Ft, Ht, Dtt, Tt, K, NH, ?_,
    fun i => ⟨hdata i, (hnative i).2.1, hNHe i, hNHf i, hNHp i⟩⟩
  have hvf : (∑ i, (‖v i‖ ^ 2 + ‖f i‖ ^ 2)) ≤ N := by
    have hsmall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => show
        ‖v i‖ ^ 2 + ‖f i‖ ^ 2 ≤ productJetNormSq 1 (J i) + ‖v i‖ ^ 2 + ‖f i‖ ^ 2 +
          (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) + (∑ l, ‖G i l‖ ^ 2) +
          (‖Dt i‖ ^ 2 + (∑ j, ∑ l, ‖Hn i j l‖ ^ 2) +
            (∑ j, ∑ l, ∑ m, ‖Third i j l m‖ ^ 2) + ∑ j, ‖Mixed i j‖ ^ 2) from by
      have hj := productJetNormSq_nonneg 1 (J i)
      have hh : 0 ≤ (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) + (∑ l, ‖G i l‖ ^ 2) +
          (‖Dt i‖ ^ 2 + (∑ j, ∑ l, ‖Hn i j l‖ ^ 2) +
            (∑ j, ∑ l, ∑ m, ‖Third i j l m‖ ^ 2) + ∑ j, ‖Mixed i j‖ ^ 2) := by positivity
      linarith only [hj, hh])
    have hrest : 0 ≤ (∑ i, ((∑ j, ∑ l, ∑ m, ‖QT i j l m‖ ^ 2) +
        ∑ j, ‖RT i j‖ ^ 2)) + (∑ i, ‖Ft i‖ ^ 2) +
        (∑ i, (‖Dtt i‖ ^ 2 + ∑ j, ∑ l, ‖Ht i j l‖ ^ 2)) +
        (∑ i, ‖Tt i‖ ^ 2) + ∑ i, productJetNormSq 2 (K i) := by
      have hk : 0 ≤ ∑ i, productJetNormSq 2 (K i) :=
        Finset.sum_nonneg fun i _ => productJetNormSq_nonneg 2 (K i)
      positivity
    linarith only [hsmall, hnorm, hrest]
  have hns := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hnative i).1)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hns
  simp only [Finset.sum_add_distrib] at hvf
  have hinput := hns.trans (mul_le_mul_of_nonneg_left hvf hNc)
  have hh := hNHn.trans (mul_le_mul_of_nonneg_left hinput hC)
  exact (add_le_add hnorm hh).trans_eq (by ring)

theorem original_unit_sources_native_normalized_coupling {D : RealTimeInterval}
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
        canonicalNativeCouplingApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_native_metric_jets S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets,
    canonical_native_coupling S hS k hT hreg ht hw hsecond⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_native_normalized_coupling))
end MovingForcingConsumers
