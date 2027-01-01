/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalNativeNormalizedCouplingSources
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

private lemma proper_source_jets {n : ℕ} {ι : Type*} [Fintype ι]
    (a b : ℝ) (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O)
    (hOc : IsCompact (closure O))
    (ac : ι → ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (bc : ι → ι → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (ac i j) (Ioo a b ×ˢ O))
    (hb : ∀ i j l, ContDiffOn ℝ ∞ (bc i j l) (Ioo a b ×ˢ O)) :
    ∀ (s t : ℝ), a < s → s < t → t < b →
      ∀ (O' : Set (EuclideanSpace ℝ (Fin n))), IsOpen O' → closure O' ⊆ O → ∀ m : ℕ,
        firstOrderSourceJetContract m
          ((volume.restrict (Icc s t)).prod (volume.restrict O')) (Ioo s t ×ˢ O') ac bc := by
  intro s t has _hst htb O' hO' hO'O m
  have hO'c := hOc.of_isClosed_subset isClosed_closure (hO'O.trans subset_closure)
  have hclosed := Set.prod_mono (Icc_subset_Ioo has htb) hO'O
  have hopen := (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed
  exact first_order_source_jets m _ _ (isOpen_Ioo.prod hO') ac bc
    (fun i j => (ha i j).mono hopen) (fun i j l => (hb i j l).mono hopen)
    (fun i j z => coefficient_jet_bounded_on_cylinder hO'.measurableSet hO'c
      (isOpen_Ioo.prod hO) hclosed (ha i j) z)
    (fun i j l z => coefficient_jet_bounded_on_cylinder hO'.measurableSet hO'c
      (isOpen_Ioo.prod hO) hclosed (hb i j l) z)

private def originalCarrierSourceJets {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (c : ℝ) : Prop :=
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  ∀ V : O,
    let q := (S.family.metric c).restrictOpen V.val
    let g := fun t => (S.family.metric t).restrictOpen V.val
    ∀ (α : V.val) (Ω : Set Eucl) (_hΩ : IsOpen Ω) (_hΩc : IsCompact (closure Ω))
      (_hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α),
    ∀ (a b : ℝ) (_habS : ∀ r ∈ Icc a b, c - r ∈ D.regular),
    ∀ (F : Fin (Module.finrank ℝ E) →
        compactlySupportedSmoothTangentSections (I := I) (M := V.val))
      (ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, V.val; ℝ⟯) (W : Set V.val)
      (Γ A : Fin (Module.finrank ℝ E) → ℝ →
        compactlySupportedSmoothTangentSections (I := I) (M := V.val))
      (hm : ∀ i, movingFrameForcingCoefficientContract g D (Γ i) (A i) F ξ W),
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let aa := fun i t => ((hm i).choose t).choose.choose.choose
    let bb := fun i t => ((hm i).choose t).choose.choose.choose_spec.choose
    let A₀ := fun i j (p : ℝ × Eucl) => (aa i (c - p.1) j).val (κ p.2)
    let B₀ := fun i j l (p : ℝ × Eucl) => (bb i (c - p.1) j l).val (κ p.2)
    let θ := fun p : ℝ × Eucl => riemannianVolumeDensity q (g (c - p.1)) (κ p.2)
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g (c - p.1)) α p.2
    let χ := fun p => (ρ p)⁻¹ * coefficientJet ρ [none] p
    let a₀ := nativeCouplingZeroCoeff A₀ B₀ θ χ
    let b₀ := nativeCouplingFirstCoeff B₀ θ
    ∀ (s t : ℝ), a < s → s < t → t < b →
      ∀ (Ω' : Set Eucl), IsOpen Ω' → closure Ω' ⊆ Ω → ∀ m : ℕ,
        firstOrderSourceJetContract m
          ((volume.restrict (Icc s t)).prod ((volume : Measure Eucl).restrict Ω'))
          (Ioo s t ×ˢ Ω') a₀ b₀

private theorem original_source_jets {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (c : ℝ) :
    originalCarrierSourceJets S c := by
  classical
  unfold originalCarrierSourceJets
  intro O _σ V q g α Ω hΩ hΩc hΩs a b habS F ξ W Γ A hm
    κ aa bb A₀ B₀ θ ρ χ a₀ b₀
  have hg := reversed_metric_smooth (solutionOnRestrictOpen S V.val)
    (isSolutionOn_restrictOpen S hS V.val) c
  have hca (i j) := reversed_chart_coefficient c
    (fun p : ℝ × V.val => (aa i p.1 j).val p.2)
    ((hm i).choose_spec.1 j) α hΩ hΩc hΩs habS
  have hcb (i j l) := reversed_chart_coefficient c
    (fun p : ℝ × V.val => (bb i p.1 j l).val p.2)
    ((hm i).choose_spec.2.1 j l) α hΩ hΩc hΩs habS
  have hcoeff := native_chart_coefficients (I := I)
    (T := reversedInterval D c) (g := fun r => g (c - r)) hg α
  have hΓ := hcoeff.1
  have hρ := hcoeff.2.1
  have hρpos := hcoeff.2.2.2
  have hclosed := Set.prod_mono habS hΩs
  have hopen := (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed
  have hθ := density_chart_smooth q hg α (Subset.rfl (s :=
    Chart.chartTargetEuclid (I := I) α))
  have hχ : ContDiffOn ℝ ∞ χ
      ((reversedInterval D c).regular ×ˢ Chart.chartTargetEuclid (I := I) α) :=
    (hρ.inv hρpos).mul (coefficient_jet_smooth hΓ hρ [none])
  have hz (i j) : ContDiffOn ℝ ∞ (a₀ i j) (Ioo a b ×ˢ Ω) := by
    change ContDiffOn ℝ ∞ (fun p => A₀ i j p * θ p +
      (∑ l, B₀ i j l p * coefficientJet θ [some l] p) -
        if i = j then χ p else 0) (Ioo a b ×ˢ Ω)
    have hs : ContDiffOn ℝ ∞
        (fun p => A₀ i j p * θ p + ∑ l, B₀ i j l p * coefficientJet θ [some l] p)
        (Ioo a b ×ˢ Ω) :=
      ((hca i j).1.mul (hθ.mono hopen)).add (ContDiffOn.sum fun l _ =>
        (hcb i j l).1.mul ((coefficient_jet_smooth hΓ hθ [some l]).mono hopen))
    by_cases hij : i = j
    · simpa only [hij, ite_true] using hs.sub (hχ.mono hopen)
    · simpa only [hij, ite_false, sub_zero] using hs
  have hf (i j l) : ContDiffOn ℝ ∞ (b₀ i j l) (Ioo a b ×ˢ Ω) :=
    (hcb i j l).1.mul (hθ.mono hopen)
  exact proper_source_jets a b Ω hΩ hΩc a₀ b₀ hz hf

theorem original_unit_sources_first_order_source_jets {D : RealTimeInterval}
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
        originalCarrierSourceJets S c := by
  intro hki hkm
  have hp := original_unit_sources_native_normalized_coupling S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT, hsecond, hmetricJets, hcoupling,
    original_source_jets S hS c⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_first_order_source_jets))
end MovingForcingConsumers
