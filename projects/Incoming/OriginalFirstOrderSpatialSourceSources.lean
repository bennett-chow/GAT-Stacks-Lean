/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalCanonicalSpatialHessianSources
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

open private chart_product_slices from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
open private smallerLp smallerLp_coeFn finite_coefficient_source
  coefficient_jet_bounded_on_cylinder productJetNormSq_nonneg from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private reversedInterval from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

omit [T2Space M] [SigmaCompactSpace M] in
private lemma reversed_chart_coefficient {D : RealTimeInterval} (c : ℝ)
    (f : ℝ × M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f
      (D.regular ×ˢ (univ : Set M)))
    (α : M) {Ω : Set Eucl} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α)
    {a b : ℝ} (hab : ∀ r ∈ Icc a b, c - r ∈ D.regular) :
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let F := fun p : ℝ × Eucl => f (c - p.1, κ p.2)
    ContDiffOn ℝ ∞ F (Ioo a b ×ˢ Ω) ∧
      ∀ w, MemLp (coefficientJet F w) ∞
        ((volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω)) := by
  intro κ F
  let O := Chart.chartTargetEuclid (I := I) α
  let R := (reversedInterval D c).regular
  have hκ : ContMDiffOn 𝓘(ℝ, Eucl) I ∞ κ O :=
    (contMDiffOn_extChartAt_symm (I := I) α).comp
      (toEuclidean (E := E)).symm.contDiff.contMDiff.contMDiffOn (by
        intro y hy
        change y ∈ Chart.chartTargetEuclid (I := I) α at hy
        rwa [Chart.chartTargetEuclid_eq_preimage_symm] at hy)
  have ht : ContMDiffOn 𝓘(ℝ, ℝ × Eucl) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Eucl => c - p.1) (R ×ˢ O) :=
    (contDiff_const.sub contDiff_fst).contMDiff.contMDiffOn
  have hx : ContMDiffOn 𝓘(ℝ, ℝ × Eucl) 𝓘(ℝ, Eucl) ∞
      (Prod.snd : ℝ × Eucl → Eucl) (R ×ˢ O) := contDiff_snd.contMDiff.contMDiffOn
  have hs : ContDiffOn ℝ ∞ F (R ×ˢ O) :=
    (hf.comp (ht.prodMk (hκ.comp hx (fun _ hp => hp.2)))
      (fun _ hp => ⟨hp.1, mem_univ _⟩)).contDiffOn
  have hclosed : Icc a b ×ˢ closure Ω ⊆ R ×ˢ O := prod_mono hab hΩs
  exact ⟨hs.mono ((Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed),
    coefficient_jet_bounded_on_cylinder hΩ.measurableSet hΩc
      ((reversedInterval D c).regular_isOpen.prod (Chart.chartTargetEuclid_isOpen α))
      hclosed hs⟩

omit [T2Space M] [SigmaCompactSpace M] in
private lemma lp_source_of_slice_identity {n : ℕ} {ι : Type*} [Fintype ι]
    (ν : Measure ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite ν] [SFinite μ]
    (a : ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ j, MemLp (a j) ∞ (ν.prod μ))
    (Y : ι → Lp ℝ 2 (ν.prod μ)) (F : Lp ℝ 2 (ν.prod μ))
    (hF : ∀ᵐ r ∂ν, (fun y => F (r, y)) =ᵐ[μ]
      fun y => ∑ j, a j (r, y) * Y j (r, y)) :
    F =ᵐ[ν.prod μ] fun p => ∑ j, a j p * Y j p := by
  obtain ⟨_C, _hC, hs⟩ := finite_coefficient_source a ha
  obtain ⟨G, hG, _hn⟩ := hs Y
  have he : F = G := by
    apply Lp.ext
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable F).measurable
        (Lp.stronglyMeasurable G).measurable)).mpr
    filter_upwards [hF, Measure.ae_ae_of_ae_prod hG] with r hf hg
    exact EventuallyEq.trans hf (EventuallyEq.symm hg)
  rw [he]
  exact hG

omit [I.Boundaryless] in
private lemma chart_source_identification (q : SmoothRiemannianMetric I M)
    {T a b : ℝ} (h0a : 0 ≤ a) (hbT : b ≤ T) (α : M)
    {Ω : Set Eucl} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α) :
    let ν := timeMeasure T
    let μ := (volume : Measure Eucl).restrict Ω
    let μ₀ := (volume.restrict (Icc a b)).prod μ
    let R := chartRestrictionLp q α hΩ.measurableSet hΩc hΩs 2
    let hle : μ₀ ≤ ν.prod μ :=
      Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc h0a hbT) le_rfl) le_rfl
    ∀ (f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T)
      (J : Fin (Module.finrank ℝ E) → List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀)
      (aa : Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
      (bb : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ),
      (∀ j, MemLp (aa j) ∞ μ₀) → (∀ j l, MemLp (bb j l) ∞ μ₀) →
      (∀ᵐ r ∂volume.restrict (Icc a b), R (f r) =ᵐ[μ] fun y =>
        (∑ j, J j [] (r, y) * aa j (r, y)) +
          ∑ j, ∑ l, J j [some l] (r, y) * bb j l (r, y)) →
      let F := smallerLp hle
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν f))
      F =ᵐ[μ₀] fun p => (∑ j, aa j p * J j [] p) +
        ∑ j, ∑ l, bb j l p * J j [some l] p := by
  classical
  intro ν μ μ₀ R hle f J aa bb ha hb hs F
  let A := Sum.elim aa (fun jl : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
    bb jl.1 jl.2)
  let Y := Sum.elim (fun j => J j [])
    (fun jl : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) => J jl.1 [some jl.2])
  have hA (j) : MemLp (A j) ∞ μ₀ := by
    rcases j with j | ⟨j, l⟩
    · exact ha j
    · exact hb j l
  have ht : volume.restrict (Icc a b) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Icc h0a hbT) le_rfl
  have hfull := Lp.uncurry_compLpL_coeFn (𝕜 := ℝ)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) R f
  have hsmall := smallerLp_coeFn hle
    (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν f))
  have hslice : ∀ᵐ r ∂volume.restrict (Icc a b), (fun y => F (r, y)) =ᵐ[μ]
      fun y => ∑ j, A j (r, y) * Y j (r, y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hsmall, ae_mono ht hfull, hs] with r h₀ h₁ h₂
    filter_upwards [h₀, h₁, h₂] with y h₀ h₁ h₂
    have he := h₀.trans (h₁.trans h₂)
    simpa only [A, Y, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, mul_comm] using he
  have he := lp_source_of_slice_identity (volume.restrict (Icc a b)) μ A hA Y F hslice
  simpa only [A, Y, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr] using he

open private word_norm_sq_le_productJetNormSq from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma first_jet_hessian_bound {n : ℕ} {ι : Type*} [Fintype ι]
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (J : ι → List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : ι → Fin n → Fin n → Lp ℝ 2 μ) :
    (∑ j, ‖J j []‖ ^ 2) + (∑ j, ∑ l, ‖J j [some l]‖ ^ 2) +
      (∑ j, ∑ k, ∑ l, ‖Hess j k l‖ ^ 2) ≤
      (1 + (n : ℝ)) * ((∑ j, productJetNormSq 1 (J j)) +
        ∑ j, ∑ k, ∑ l, ‖Hess j k l‖ ^ 2) := by
  have hu : (∑ j, ‖J j []‖ ^ 2) ≤ ∑ j, productJetNormSq 1 (J j) :=
    Finset.sum_le_sum fun j _ => word_norm_sq_le_productJetNormSq (J j) [] (by simp)
  have hd : (∑ j, ∑ l, ‖J j [some l]‖ ^ 2) ≤
      (n : ℝ) * ∑ j, productJetNormSq 1 (J j) := by
    calc
      _ ≤ ∑ j, ∑ _l : Fin n, productJetNormSq 1 (J j) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
          word_norm_sq_le_productJetNormSq (J j) [some l] (by simp)
      _ = _ := by simp [Finset.mul_sum]
  have hh : 0 ≤ ∑ j, ∑ k, ∑ l, ‖Hess j k l‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [hu, hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh]

set_option maxHeartbeats 400000 in
-- The dependent canonical data type exceeded the retained default-budget run.
/-- The same canonical first-order system, now with spatial source derivatives and a joint bound. -/
private def canonicalFirstOrderSpatialSourceApplication {D : RealTimeInterval}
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
        (∑ i, (productJetNormSq 1 (J i) + ‖v i‖ ^ 2 + ‖f i‖ ^ 2 +
          (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) + ∑ l, ‖G i l‖ ^ 2)) ≤ N ∧
        ∀ i,
          (∀ l, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ Ω₀) (G i l) (F i) (some l) ∧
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
                  ∑ j, ∑ l, J j [some l] (r, y) * (bb i (c - r) j l).val (κ y)

set_option maxHeartbeats 400000 in
-- The full canonical application exceeded the retained default-budget run.
private theorem canonical_first_order_spatial_source {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ r ∈ Icc (0 : ℝ) T, c - r ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hhs : canonicalSpatialHessianApplication S k hT ht) :
    canonicalFirstOrderSpatialSourceApplication S k hT ht := by
  classical
  unfold canonicalFirstOrderSpatialSourceApplication
  intro q O _σ Test hc pt V qV g α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
    hcf η ξ hξ μ₀ κ hΩ₀c hΩ₀s W ξs
  choose hf Γ A hΓ hA hm B hB hb N hN hZ using
    hhs V α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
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
  choose C hC hsource using finite_first_order_spatial_source μ₀ (Ioo a b ×ˢ Ω₀)
    (isOpen_Ioo.prod hΩ₀) A₀ B₀ (fun i j => (hca i j).1) (fun i j l => (hcb i j l).1)
    (fun i j => (hca i j).2 []) (fun i j l => (hca i j).2 [some l])
    (fun i j l => (hcb i j l).2 []) (fun i j k l => (hcb i j k).2 [some l])
  let Nd : ℝ := 1 + (Module.finrank ℝ E : ℝ)
  have hNd : 0 ≤ Nd := add_nonneg zero_le_one (Nat.cast_nonneg _)
  refine ⟨hf, Γ, A, hΓ, hA, hm, B, hB, hb, (1 + C * Nd) * N,
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hC hNd)) hN, ?_⟩
  intro Z
  choose J v f Hess hnorm hdata using hZ Z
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
      (hdata i).2.2.2.2.2.2
  have hD (j l) : HasProductWeakDerivative μ₀ (Ioo a b ×ˢ Ω₀)
      (J j [some l]) (J j []) (some l) := (hdata j).2.1.2 [] (by simp) (some l)
  choose G hGn hG using hsource (fun j => J j []) (fun j l => J j [some l]) Hess F hD
    (fun j k l => (hdata j).1 k l) hF
  have hbase : (∑ j, productJetNormSq 1 (J j)) +
      (∑ j, ∑ k, ∑ l, ‖Hess j k l‖ ^ 2) ≤ N := by
    apply le_trans _ hnorm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    nlinarith only [sq_nonneg ‖v j‖, sq_nonneg ‖f j‖]
  have hinput := (first_jet_hessian_bound J Hess).trans
    (mul_le_mul_of_nonneg_left hbase hNd)
  have hbound : (∑ i, ∑ l, ‖G i l‖ ^ 2) ≤ C * (Nd * N) :=
    hGn.trans (mul_le_mul_of_nonneg_left hinput hC)
  refine ⟨J, v, f, Hess, G, ?_, fun i => ⟨hG i, hdata i⟩⟩
  calc
    _ = (∑ i, (productJetNormSq 1 (J i) + ‖v i‖ ^ 2 + ‖f i‖ ^ 2 +
        ∑ j, ∑ l, ‖Hess i j l‖ ^ 2)) + ∑ i, ∑ l, ‖G i l‖ ^ 2 :=
      Finset.sum_add_distrib
    _ ≤ N + C * (Nd * N) := add_le_add hnorm hbound
    _ = _ := by ring

theorem original_unit_sources_first_order_spatial_source {D : RealTimeInterval}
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
        canonicalFirstOrderSpatialSourceApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_canonical_spatial_hessian S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst, hhs⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart,
    hnorm, hinterior, hcf, hci, hj, hfl, hfr, hff, hlf, hsd, hcomp,
    hmove, htrans, hdir, href, hloc, hlocal, hfirst, hhs,
    canonical_first_order_spatial_source S k hT hreg ht hhs⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_first_order_spatial_source))
end MovingForcingConsumers
