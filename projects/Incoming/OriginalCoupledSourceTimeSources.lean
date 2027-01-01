/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalWeightedThirdTransportSources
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
open private canonical_slab_nonempty from OriginalCanonicalSpatialHessianSources
open private smallerLp smallerLp_coeFn product_weak_derivative_congr
  productJetNormSq_nonneg from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

open private canonicalNativeScalarThirdApplication from OriginalNativeScalarThirdSources
open private canonicalWeightedThirdApplication from OriginalWeightedThirdTransportSources
open private reversed_chart_coefficient chart_source_identification from
  OriginalFirstOrderSpatialSourceSources
open private word_norm_sq_le_productJetNormSq productJetNormSq_restrict_le
  product_weak_jet_restrict inner_product_measure from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma coupled_source_time {n : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (a : ι → ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : ι → ι → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω)
    (hb : ∀ i j l, ContDiffOn ℝ ∞ (b i j l) Ω)
    (ha₀ : ∀ i j, MemLp (a i j) ∞ μ)
    (ha₁ : ∀ i j, MemLp (coefficientJet (a i j) [none]) ∞ μ)
    (hb₀ : ∀ i j l, MemLp (b i j l) ∞ μ)
    (hb₁ : ∀ i j l, MemLp (coefficientJet (b i j l) [none]) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ι → List (JetDirection n) → Lp ℝ 2 μ)
      (R : ι → Fin n → Lp ℝ 2 μ) (F : ι → Lp ℝ 2 μ),
      (∀ j, HasProductWeakJet 1 μ Ω (J j []) (J j)) →
      (∀ j l, HasProductWeakDerivative μ Ω (R j l) (J j [some l]) none) →
      (∀ i, F i =ᵐ[μ] fun p => (∑ j, a i j p * J j [] p) +
        ∑ j, ∑ l, b i j l p * J j [some l] p) →
      ∃ Ft : ι → Lp ℝ 2 μ,
        (∑ i, ‖Ft i‖ ^ 2) ≤ C * ((∑ j, productJetNormSq 1 (J j)) +
          ∑ j, ∑ l, ‖R j l‖ ^ 2) ∧
        ∀ i, HasProductWeakDerivative μ Ω (Ft i) (F i) none ∧
          Ft i =ᵐ[μ] fun p =>
            (∑ j, (a i j p * J j [none] p + coefficientJet (a i j) [none] p * J j [] p)) +
              ∑ j, ∑ l, (b i j l p * R j l p +
                coefficientJet (b i j l) [none] p * J j [some l] p) := by
  classical
  let A := fun i => Sum.elim (a i) (fun jl : ι × Fin n => b i jl.1 jl.2)
  have hA (i) (j : ι ⊕ (ι × Fin n)) : ContDiffOn ℝ ∞ (A i j) Ω := by
    rcases j with j | ⟨j, l⟩
    · exact ha i j
    · exact hb i j l
  have hA₀ (i) (j : ι ⊕ (ι × Fin n)) : MemLp (A i j) ∞ μ := by
    rcases j with j | ⟨j, l⟩
    · exact ha₀ i j
    · exact hb₀ i j l
  have hA₁ (i) (j : ι ⊕ (ι × Fin n)) :
      MemLp (coefficientJet (A i j) [none]) ∞ μ := by
    rcases j with j | ⟨j, l⟩
    · exact ha₁ i j
    · exact hb₁ i j l
  choose C hC hs using finite_source_time_derivative μ Ω hΩ A hA hA₀ hA₁
  refine ⟨C * (n + 2), mul_nonneg hC (by positivity), ?_⟩
  intro J R F hJ hR hF
  let Y := Sum.elim (fun j => J j []) (fun jl : ι × Fin n => J jl.1 [some jl.2])
  let Yt := Sum.elim (fun j => J j [none]) (fun jl : ι × Fin n => R jl.1 jl.2)
  have hY (j : ι ⊕ (ι × Fin n)) : HasProductWeakDerivative μ Ω (Yt j) (Y j) none := by
    rcases j with j | ⟨j, l⟩
    · exact (hJ j).2 [] (by simp) none
    · exact hR j l
  have hFY (i) : F i =ᵐ[μ] fun p => ∑ j, A i j p * Y j p := by
    simpa only [A, Y, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr] using hF i
  choose Ft hFn hFt using hs Y Yt F hY hFY
  refine ⟨Ft, ?_, ?_⟩
  · have h₀ : (∑ j, ‖J j []‖ ^ 2) ≤ ∑ j, productJetNormSq 1 (J j) :=
      Finset.sum_le_sum fun j _ => word_norm_sq_le_productJetNormSq (J j) [] (by simp)
    have ht : (∑ j, ‖J j [none]‖ ^ 2) ≤ ∑ j, productJetNormSq 1 (J j) :=
      Finset.sum_le_sum fun j _ => word_norm_sq_le_productJetNormSq (J j) [none] (by simp)
    have hd : (∑ j, ∑ l, ‖J j [some l]‖ ^ 2) ≤ (n : ℝ) * ∑ j, productJetNormSq 1 (J j) := by
      calc
        _ ≤ ∑ j, ∑ _l : Fin n, productJetNormSq 1 (J j) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
            word_norm_sq_le_productJetNormSq (J j) [some l] (by simp)
        _ = _ := by simp [Finset.mul_sum]
    have hr : 0 ≤ ∑ j, ∑ l, ‖R j l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hinput : (∑ j, ‖Y j‖ ^ 2) + (∑ j, ‖Yt j‖ ^ 2) ≤
        (n + 2) * ((∑ j, productJetNormSq 1 (J j)) + ∑ j, ∑ l, ‖R j l‖ ^ 2) := by
      simp only [Y, Yt, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Sum.elim_inl, Sum.elim_inr]
      nlinarith only [h₀, ht, hd, hr, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr]
    exact (hFn.trans (mul_le_mul_of_nonneg_left hinput hC)).trans_eq (by ring)
  · intro i
    simpa only [A, Y, Yt, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr] using hFt i

set_option maxHeartbeats 400000 in
-- Retained default-limit exhaustion for this dependent predicate in consumer-v02.
/-- The same canonical data, now with a time derivative of the actual physical source. -/
private def canonicalSourceTimeApplication {D : RealTimeInterval}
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
        (∑ i, (productJetNormSq 1 (J i) + ‖v i‖ ^ 2 + ‖f i‖ ^ 2 +
          (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) + (∑ l, ‖G i l‖ ^ 2) +
          (‖Dt i‖ ^ 2 + (∑ j, ∑ l, ‖Hn i j l‖ ^ 2) +
            (∑ j, ∑ l, ∑ m, ‖Third i j l m‖ ^ 2) + ∑ j, ‖Mixed i j‖ ^ 2))) +
          (∑ i, ((∑ j, ∑ l, ∑ m, ‖QT i j l m‖ ^ 2) + ∑ j, ‖RT i j‖ ^ 2)) +
          (∑ i, ‖Ft i‖ ^ 2) ≤ N ∧
        ∀ i,
          ((((∀ l, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ Ω₀) (G i l) (F i) (some l) ∧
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
                J j [some l] p)

set_option maxHeartbeats 800000 in
-- Retained completed 200000/400000-limit failures in consumer-v03/v04/v05.
private theorem canonical_source_time {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ r ∈ Icc (0 : ℝ) T, c - r ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hsource : canonicalWeightedThirdApplication S k hT ht) :
    canonicalSourceTimeApplication S k hT ht := by
  classical
  unfold canonicalSourceTimeApplication
  intro q O _σ Test hc pt V qV g α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
    hcf η ξ hξ μ₀ κ hΩ₀c hΩ₀s W ξs s t has hst htb Ω₁ Ω₂
    hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ μ₁ μ₂
  choose hf Γ A hΓ hA hm B hB hb N hN hZ using
    hsource V α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
      s t has hst htb Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁
  let aa := fun i t => ((hm i).choose t).choose.choose.choose
  let bb := fun i t => ((hm i).choose t).choose.choose.choose_spec.choose
  let A₀ := fun i j (p : ℝ × Eucl) => (aa i (c - p.1) j).val (κ p.2)
  let B₀ := fun i j l (p : ℝ × Eucl) => (bb i (c - p.1) j l).val (κ p.2)
  have habS : ∀ r ∈ Icc a b, c - r ∈ D.regular :=
    fun r hr => hreg r ⟨h0a.le.trans hr.1, hr.2.trans hbT.le⟩
  have hca (i j) : ContDiffOn ℝ ∞ (A₀ i j) (Ioo a b ×ˢ Ω₀) ∧
      ∀ w, MemLp (coefficientJet (A₀ i j) w) ∞ μ₀ :=
    reversed_chart_coefficient c (fun p : ℝ × V.val => (aa i p.1 j).val p.2)
      ((hm i).choose_spec.1 j) α hΩ₀ hΩ₀c hΩ₀s habS
  have hcb (i j l) : ContDiffOn ℝ ∞ (B₀ i j l) (Ioo a b ×ˢ Ω₀) ∧
      ∀ w, MemLp (coefficientJet (B₀ i j l) w) ∞ μ₀ :=
    reversed_chart_coefficient c (fun p : ℝ × V.val => (bb i p.1 j l).val p.2)
      ((hm i).choose_spec.2.1 j l) α hΩ₀ hΩ₀c hΩ₀s habS
  have hx : Ω₂ ⊆ Ω₀ := (subset_closure.trans hΩ₂Ω₁).trans (subset_closure.trans hΩ₁Ω₀)
  have htime : Icc s t ⊆ Icc a b := Icc_subset_Icc has.le htb.le
  have hle₂ : μ₂ ≤ μ₀ := Measure.prod_mono (Measure.restrict_mono htime le_rfl)
    (Measure.restrict_mono hx le_rfl)
  have he₂ : μ₂ = μ₀.restrict (Icc s t ×ˢ Ω₂) := inner_product_measure htime hx
  have hsub : Ioo s t ×ˢ Ω₂ ⊆ Ioo a b ×ˢ Ω₀ :=
    Set.prod_mono (Ioo_subset_Ioo has.le htb.le) hx
  have hsubK : Ioo s t ×ˢ Ω₂ ⊆ Icc s t ×ˢ Ω₂ :=
    Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  choose Ct hCt hct using coupled_source_time μ₂ (Ioo s t ×ˢ Ω₂)
    (isOpen_Ioo.prod hΩ₂) A₀ B₀
    (fun i j => (hca i j).1.mono hsub) (fun i j l => (hcb i j l).1.mono hsub)
    (fun i j => ((hca i j).2 []).mono_measure hle₂)
    (fun i j => ((hca i j).2 [none]).mono_measure hle₂)
    (fun i j l => ((hcb i j l).2 []).mono_measure hle₂)
    (fun i j l => ((hcb i j l).2 [none]).mono_measure hle₂)
  refine ⟨hf, Γ, A, hΓ, hA, hm, B, hB, hb, (1 + Ct) * N, by positivity, ?_⟩
  intro Z
  choose J v f Hess G Hn Dt Third Mixed QT RT hnorm hdata using hZ Z
  let ν := timeMeasure T
  let μ := (volume : Measure Eucl).restrict Ω₀
  let R := chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
  have hle : μ₀ ≤ ν.prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc h0a.le hbT.le) le_rfl) le_rfl
  let F := fun i => smallerLp hle
    (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν (f i)))
  have hF (i) : F i =ᵐ[μ₀] fun p =>
      (∑ j, A₀ i j p * J j [] p) + ∑ j, ∑ l, B₀ i j l p * J j [some l] p :=
    chart_source_identification qV h0a.le hbT.le α hΩ₀ hΩ₀c hΩ₀s (f i) J
      (A₀ i) (B₀ i) (fun j => (hca i j).2 []) (fun j l => (hcb i j l).2 [])
      (hdata i).1.1.2.2.2.2.2.2.2
  let J₂ := fun j z => smallerLp hle₂ (J j z)
  let F₂ := fun i => smallerLp hle₂ (F i)
  have hJ₂ (j) : HasProductWeakJet 1 μ₂ (Ioo s t ×ˢ Ω₂) (J₂ j []) (J₂ j) := by
    have hh := product_weak_jet_restrict hle₂ he₂ hsub hsubK (hdata j).1.1.2.2.1
    exact ⟨EventuallyEq.rfl, hh.2⟩
  have hRT₂ (j l) : HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
      (RT j l) (J₂ j [some l]) none :=
    product_weak_derivative_congr ((hdata j).2.2.1 l)
      (smallerLp_coeFn hle₂ (J j [some l])).symm EventuallyEq.rfl
  have hF₂ (i) : F₂ i =ᵐ[μ₂] fun p =>
      (∑ j, A₀ i j p * J₂ j [] p) + ∑ j, ∑ l, B₀ i j l p * J₂ j [some l] p := by
    filter_upwards [smallerLp_coeFn hle₂ (F i), ae_mono hle₂ (hF i),
      ae_all_iff.mpr (fun j => smallerLp_coeFn hle₂ (J j [])),
      ae_all_iff.mpr (fun j => ae_all_iff.mpr fun l =>
        smallerLp_coeFn hle₂ (J j [some l]))] with p hp hf hu hd
    simpa only [J₂, hu, hd] using hp.trans hf
  choose Ft hFtn hFt using hct J₂ RT F₂ hJ₂ hRT₂ hF₂
  refine ⟨J, v, f, Hess, G, Hn, Dt, Third, Mixed, QT, RT, Ft, ?_, ?_⟩
  · have hjn : (∑ j, productJetNormSq 1 (J₂ j)) ≤ ∑ j, productJetNormSq 1 (J j) :=
      Finset.sum_le_sum fun j _ => productJetNormSq_restrict_le 1 hle₂ (J j)
    have hinput : (∑ j, productJetNormSq 1 (J₂ j)) + (∑ j, ∑ l, ‖RT j l‖ ^ 2) ≤ N := by
      apply le_trans (add_le_add hjn le_rfl)
      apply le_trans _ hnorm
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i _
        have hv := sq_nonneg ‖v i‖
        have hf := sq_nonneg ‖f i‖
        have hh : 0 ≤ ∑ j, ∑ l, ‖Hess i j l‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hg : 0 ≤ ∑ l, ‖G i l‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hd := sq_nonneg ‖Dt i‖
        have hn : 0 ≤ ∑ j, ∑ l, ‖Hn i j l‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hth : 0 ≤ ∑ j, ∑ l, ∑ m, ‖Third i j l m‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hm : 0 ≤ ∑ j, ‖Mixed i j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith only [hv, hf, hh, hg, hd, hn, hth, hm]
      · apply Finset.sum_le_sum
        intro i _
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hn := hFtn.trans (mul_le_mul_of_nonneg_left hinput hCt)
    exact (add_le_add hnorm hn).trans_eq (by ring)
  · intro i
    refine ⟨hdata i, product_weak_derivative_congr (hFt i).1
      (smallerLp_coeFn hle₂ (F i)) EventuallyEq.rfl, ?_⟩
    filter_upwards [(hFt i).2,
      ae_all_iff.mpr (fun j => smallerLp_coeFn hle₂ (J j [])),
      ae_all_iff.mpr (fun j => smallerLp_coeFn hle₂ (J j [none])),
      ae_all_iff.mpr (fun j => ae_all_iff.mpr fun l =>
        smallerLp_coeFn hle₂ (J j [some l]))] with p hp hu ht hd
    dsimp only [J₂] at hp
    simp only [hu, ht, hd] at hp
    exact hp

theorem original_unit_sources_source_time {D : RealTimeInterval}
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
        canonicalSourceTimeApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_weighted_third S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird, htransport,
    canonical_source_time S k hT hreg ht htransport⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_source_time))
end MovingForcingConsumers
