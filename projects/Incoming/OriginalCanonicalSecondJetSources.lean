/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalWeightedSecondTimeSources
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
open private product_weak_jet_restrict productJetNormSq_restrict_le from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private restrict_weak_lp from RicciFlow.Analysis.Sobolev.NativeScalarThirdDerivative

private lemma common_second_jet {n : ℕ}
    {μ₀ μ₂ μ₃ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hle₀ : μ₃ ≤ μ₀) (hle₂ : μ₃ ≤ μ₂)
    {A Ω₀ Ω₂ Ω₃ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (he₀ : μ₃ = μ₀.restrict A) (he₂ : μ₃ = μ₂.restrict A)
    (hs₀ : Ω₃ ⊆ Ω₀) (hs₂ : Ω₃ ⊆ Ω₂) (hA : Ω₃ ⊆ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : List (JetDirection n) → Lp ℝ 2 μ₀)
      (Hess : Fin n → Fin n → Lp ℝ 2 μ₀) (RT : Fin n → Lp ℝ 2 μ₂)
      (Tt : Lp ℝ 2 μ₃),
      HasProductWeakJet 1 μ₀ Ω₀ (J []) J →
      (∀ j l, HasProductWeakDerivative μ₀ Ω₀ (Hess j l) (J [some j]) (some l)) →
      (∀ j, HasProductWeakDerivative μ₂ Ω₂ (RT j) (fun p => J [some j] p) none) →
      (∀ j, HasProductWeakDerivative μ₂ Ω₂ (RT j) (fun p => J [none] p) (some j)) →
      HasProductWeakDerivative μ₃ Ω₃ Tt (fun p => J [none] p) none →
      ∃ K : List (JetDirection n) → Lp ℝ 2 μ₃,
        productJetNormSq 2 K ≤ C * (productJetNormSq 1 J +
          (∑ j, ∑ l, ‖Hess j l‖ ^ 2) + (∑ j, ‖RT j‖ ^ 2) + ‖Tt‖ ^ 2) ∧
        HasProductWeakJet 2 μ₃ Ω₃ (fun p => J [] p) K ∧
        (∀ z, z.length ≤ 1 → K z =ᵐ[μ₃] J z) ∧
        (∀ j l, K [some l, some j] =ᵐ[μ₃] Hess j l) ∧
        (∀ j, K [none, some j] =ᵐ[μ₃] RT j) ∧
        (∀ j, K [some j, none] =ᵐ[μ₃] RT j) ∧ K [none, none] = Tt := by
  classical
  choose C hC hb using second_weak_jet_assembly μ₃ Ω₃
  let D : ℝ := (Fintype.card (JetDirection n) : ℝ) ^ 2
  have hD : 0 ≤ D := sq_nonneg _
  refine ⟨C * (1 + D), by positivity, ?_⟩
  intro J Hess RT Tt hJ hH hRt hRx hTt
  let J₃ := fun z => smallerLp hle₀ (J z)
  let H₃ : JetDirection n → JetDirection n → Lp ℝ 2 μ₃ := fun e d =>
    match e, d with
    | none, none => Tt
    | none, some j => smallerLp hle₂ (RT j)
    | some j, none => smallerLp hle₂ (RT j)
    | some j, some l => smallerLp hle₀ (Hess j l)
  have hmix (j e d) (h : HasProductWeakDerivative μ₂ Ω₂ (RT j)
      (fun p => J [e] p) d) : HasProductWeakDerivative μ₃ Ω₃
      (smallerLp hle₂ (RT j)) (J₃ [e]) d := by
    have hh := product_weak_derivative_restrict hs₂ hA h
    rw [← he₂] at hh
    exact product_weak_derivative_congr hh (smallerLp_coeFn hle₀ (J [e])).symm
      (smallerLp_coeFn hle₂ (RT j)).symm
  have hmatrix (e d) : HasProductWeakDerivative μ₃ Ω₃ (H₃ e d) (J₃ [e]) d := by
    cases e with
    | none =>
      cases d with
      | none =>
        exact product_weak_derivative_congr hTt
          (smallerLp_coeFn hle₀ (J [none])).symm EventuallyEq.rfl
      | some j => exact hmix j none (some j) (hRx j)
    | some j =>
      cases d with
      | none => exact hmix j (some j) none (hRt j)
      | some l =>
        exact restrict_weak_lp hle₀ he₀ hs₀ hA (J [some j]) (Hess j l)
          (some l) (hH j l)
  choose K hK hl he hn using hb (fun p => J [] p) J₃ H₃
    (product_weak_jet_restrict hle₀ he₀ hs₀ hA hJ) hmatrix
  refine ⟨K, ?_, hK, ?_, ?_, ?_, ?_, ?_⟩
  · have hHn : 0 ≤ ∑ j, ∑ l, ‖Hess j l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hRn : 0 ≤ ∑ j, ‖RT j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hR (j) : ‖smallerLp hle₂ (RT j)‖ ^ 2 ≤ ∑ j, ‖RT j‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle₂ (RT j)) 2).trans
        (Finset.single_le_sum (f := fun j => ‖RT j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    have hHs (j l) : ‖smallerLp hle₀ (Hess j l)‖ ^ 2 ≤ ∑ j, ∑ l, ‖Hess j l‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle₀ (Hess j l)) 2).trans
        ((Finset.single_le_sum (f := fun l => ‖Hess j l‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ l)).trans
        (Finset.single_le_sum (f := fun j => ∑ l, ‖Hess j l‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)))
    have hentry (e d) : ‖H₃ e d‖ ^ 2 ≤
        (∑ j, ∑ l, ‖Hess j l‖ ^ 2) + (∑ j, ‖RT j‖ ^ 2) + ‖Tt‖ ^ 2 := by
      cases e with
      | none =>
        cases d with
        | none => dsimp only [H₃]; linarith only [hHn, hRn]
        | some j => dsimp only [H₃]; linarith only [hR j, hHn, sq_nonneg ‖Tt‖]
      | some j =>
        cases d with
        | none => dsimp only [H₃]; linarith only [hR j, hHn, sq_nonneg ‖Tt‖]
        | some l => dsimp only [H₃]; linarith only [hHs j l, hRn, sq_nonneg ‖Tt‖]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun d _ => hentry e d))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have hj := productJetNormSq_restrict_le 1 hle₀ J
    have hp := mul_nonneg hD (productJetNormSq_nonneg 1 J)
    have hi : productJetNormSq 1 J₃ + ∑ e, ∑ d, ‖H₃ e d‖ ^ 2 ≤
        (1 + D) * (productJetNormSq 1 J + (∑ j, ∑ l, ‖Hess j l‖ ^ 2) +
          (∑ j, ‖RT j‖ ^ 2) + ‖Tt‖ ^ 2) := by
      dsimp only [D] at hp ⊢
      nlinarith only [hs, hj, hp, hHn, hRn, sq_nonneg ‖Tt‖]
    exact (hn.trans (mul_le_mul_of_nonneg_left hi hC)).trans_eq (by ring)
  · intro z hz
    rw [hl z hz]
    exact smallerLp_coeFn hle₀ (J z)
  · intro j l
    rw [he]
    exact smallerLp_coeFn hle₀ (Hess j l)
  · intro j
    rw [he]
    exact smallerLp_coeFn hle₂ (RT j)
  · intro j
    rw [he]
    exact smallerLp_coeFn hle₂ (RT j)
  · exact he none none

set_option maxHeartbeats 400000 in
-- The dependent predicate exceeded the default budget in consumer-v01.
private def canonicalSecondJetApplication {D : RealTimeInterval}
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
        (∑ i, (productJetNormSq 1 (J i) + ‖v i‖ ^ 2 + ‖f i‖ ^ 2 +
          (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) + (∑ l, ‖G i l‖ ^ 2) +
          (‖Dt i‖ ^ 2 + (∑ j, ∑ l, ‖Hn i j l‖ ^ 2) +
            (∑ j, ∑ l, ∑ m, ‖Third i j l m‖ ^ 2) + ∑ j, ‖Mixed i j‖ ^ 2))) +
          (∑ i, ((∑ j, ∑ l, ∑ m, ‖QT i j l m‖ ^ 2) + ∑ j, ‖RT i j‖ ^ 2)) +
          (∑ i, ‖Ft i‖ ^ 2) +
          (∑ i, (‖Dtt i‖ ^ 2 + ∑ j, ∑ l, ‖Ht i j l‖ ^ 2)) + (∑ i, ‖Tt i‖ ^ 2) +
          (∑ i, productJetNormSq 2 (K i)) ≤ N ∧
        ∀ i,
          (((((((∀ l, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ Ω₀) (G i l) (F i) (some l) ∧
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
          (∀ j, K i [some j, none] =ᵐ[μ₃] RT i j) ∧ K i [none, none] = Tt i

set_option maxHeartbeats 400000 in
-- The original-source application exceeded the default budget in consumer-v02.
private theorem canonical_second_jet {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hsource : canonicalWeightedSecondTimeApplication S k hT ht) :
    canonicalSecondJetApplication S k hT ht := by
  classical
  unfold canonicalSecondJetApplication
  intro q O _σ Test hc pt V qV g α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
    hcf η ξ hξ μ₀ κ hΩ₀c hΩ₀s W ξs s t has hst htb Ω₁ Ω₂
    hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ μ₁ μ₂ u w hsu huw hwt Ω₃ hΩ₃ hΩ₃Ω₂ μ₃
  have hx₃₂ : Ω₃ ⊆ Ω₂ := subset_closure.trans hΩ₃Ω₂
  have hx₃₀ : Ω₃ ⊆ Ω₀ := hx₃₂.trans
    ((subset_closure.trans hΩ₂Ω₁).trans (subset_closure.trans hΩ₁Ω₀))
  have ht₃₂ : Icc u w ⊆ Icc s t := Icc_subset_Icc hsu.le hwt.le
  have ht₃₀ : Icc u w ⊆ Icc a b :=
    ht₃₂.trans (Icc_subset_Icc has.le htb.le)
  have hle₀ : μ₃ ≤ μ₀ := Measure.prod_mono
    (Measure.restrict_mono ht₃₀ le_rfl) (Measure.restrict_mono hx₃₀ le_rfl)
  have hle₂ : μ₃ ≤ μ₂ := Measure.prod_mono
    (Measure.restrict_mono ht₃₂ le_rfl) (Measure.restrict_mono hx₃₂ le_rfl)
  have he₀ : μ₃ = μ₀.restrict (Icc u w ×ˢ Ω₃) := inner_product_measure ht₃₀ hx₃₀
  have he₂ : μ₃ = μ₂.restrict (Icc u w ×ˢ Ω₃) := inner_product_measure ht₃₂ hx₃₂
  have hs₀ := Set.prod_mono (Ioo_subset_Ioo (has.trans hsu).le (hwt.trans htb).le) hx₃₀
  have hs₂ := Set.prod_mono (Ioo_subset_Ioo hsu.le hwt.le) hx₃₂
  have hK : Ioo u w ×ˢ Ω₃ ⊆ Icc u w ×ˢ Ω₃ :=
    Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  choose C hC hsecond using common_second_jet hle₀ hle₂ he₀ he₂ hs₀ hs₂ hK
  choose hf Γ A hΓ hA hm B hB hb N hN hZ using
    hsource V α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
      s t has hst htb Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ u w hsu huw hwt Ω₃ hΩ₃ hΩ₃Ω₂
  refine ⟨hf, Γ, A, hΓ, hA, hm, B, hB, hb, (1 + C) * N, by positivity, ?_⟩
  intro Z
  choose J v f Hess G Hn Dt Third Mixed QT RT Ft Ht Dtt Tt hnorm hdata using hZ Z
  have hfirst (i) := (hdata i).1.1.1.1.1
  have hweighted (i) := (hdata i).1.1.1
  choose K hnewn hnew using fun i => hsecond (J i) (Hess i) (RT i) (Tt i)
    (hfirst i).2.2.1 (hfirst i).2.1
    (hweighted i).2.2.1 (hweighted i).2.2.2 (hdata i).2
  refine ⟨J, v, f, Hess, G, Hn, Dt, Third, Mixed, QT, RT, Ft, Ht, Dtt, Tt, K, ?_,
    fun i => ⟨hdata i, hnew i⟩⟩
  have hinput : (∑ i, (productJetNormSq 1 (J i) + (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) +
      (∑ j, ‖RT i j‖ ^ 2) + ‖Tt i‖ ^ 2)) ≤ N := by
    have hv : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hf : 0 ≤ ∑ i, ‖f i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hg : 0 ≤ ∑ i, ∑ j, ‖G i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hd : 0 ≤ ∑ i, ‖Dt i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hh : 0 ≤ ∑ i, ∑ j, ∑ l, ‖Hn i j l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ht : 0 ≤ ∑ i, ∑ j, ∑ l, ∑ m, ‖Third i j l m‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm : 0 ≤ ∑ i, ∑ j, ‖Mixed i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hq : 0 ≤ ∑ i, ∑ j, ∑ l, ∑ m, ‖QT i j l m‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hft : 0 ≤ ∑ i, ‖Ft i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdt : 0 ≤ ∑ i, ‖Dtt i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hht : 0 ≤ ∑ i, ∑ j, ∑ l, ‖Ht i j l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [Finset.sum_add_distrib] at hnorm ⊢
    linarith only [hnorm, hv, hf, hg, hd, hh, ht, hm, hq, hft, hdt, hht]
  have hnSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hnewn i)
  rw [← Finset.mul_sum] at hnSum
  have hnn := hnSum.trans (mul_le_mul_of_nonneg_left hinput hC)
  exact (add_le_add hnorm hnn).trans_eq (by ring)

theorem original_unit_sources_canonical_second_jet {D : RealTimeInterval}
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
        canonicalSecondJetApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_weighted_second_time S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport, hsourceT, htemporal,
    hnativeT, hweightedT,
    canonical_second_jet S k hT ht hweightedT⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_canonical_second_jet))
end MovingForcingConsumers
