/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalMovingForcingSources
import RicciFlow.Analysis.Sobolev.ScalarInverseDensityWeight

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace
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

open private forcingApplication from OriginalMovingForcingSources

open private scalarLpMul mul_memLp from RicciFlow.Analysis.Sobolev.ScalarH1Multiplier in
private lemma normalized_cutoff_component
    (q : SmoothRiemannianMetric I M) (φ χ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (B A : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (ha : ∀ x, |χ x| ≤ A) (hone : ∀ x ∈ tsupport φ, χ x = 1)
    (v : TensorL2 1 0 q) :
    (fun x => χ x * vectorL2GradientContraction q φ hφ B hB hb v x) =ᵐ[
      riemannianVolumeMeasure I M q] vectorL2GradientContraction q φ hφ B hB hb v := by
  let L := vectorL2GradientContraction q φ hφ B hB hb
  let P := scalarLpMul q χ hχ A ha
  have he : P (L v) = L v := by
    refine (denseRange_compactTangentTensorL2 q).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro U
    apply Lp.ext
    have hp : P (L (compactTangentTensorEquiv q U : TensorL2 1 0 q)) =ᵐ[
        riemannianVolumeMeasure I M q]
        fun x => χ x * L (compactTangentTensorEquiv q U : TensorL2 1 0 q) x :=
      (mul_memLp q χ hχ A ha (Lp.memLp _)).coeFn_toLp
    have hl : L (compactTangentTensorEquiv q U : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
        fun x => q.inner x (gradFun q φ x) (U.val x) := by
      rw [show L = vectorL2GradientContraction q φ hφ B hB hb from rfl,
        vectorL2GradientContraction_core]
      exact (memLp_compactTangent_contraction q φ hφ U).coeFn_toLp
    filter_upwards [hp, hl] with x hpx hlx
    rw [hpx, hlx]
    by_cases hx : x ∈ tsupport φ
    · rw [hone x hx, one_mul]
    · have hz : gradFun q φ x = 0 := by
        by_contra hn
        exact hx (support_gradFun_subset q φ hn)
      simp only [hz, map_zero, zero_apply, mul_zero]
  have hp : P (L v) =ᵐ[riemannianVolumeMeasure I M q] fun x => χ x * L v x :=
    (mul_memLp q χ hχ A ha (Lp.memLp _)).coeFn_toLp
  rw [he] at hp
  exact hp.symm

/-- The density-normalized compact component belongs to native scalar time L2-H1. -/
private def normalizedComponentApplication {D : RealTimeInterval}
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
    let g := fun r => (S.family.metric r).restrictOpen V.val
    ∀ (φ : V.val → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ), HasCompactSupport φ →
      ∃ (B : ℝ) (hB : 0 ≤ B)
        (hb : ∀ x, Real.sqrt (qV.inner x (gradFun qV φ x) (gradFun qV φ x)) ≤ B),
      ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
        let u := fun r => vectorL2GradientContraction qV φ hφ B hB hb
          (hc.choose V Z (pt r))
        ∃! v : timeL2 (TensorH1Compl qV 0 0) T,
          ‖v‖ ^ 2 ≤ N ∧
          ∀ᵐ r ∂timeMeasure T,
            (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val qV]
              fun x => riemannianVolumeDensity (g (c - pt r)) qV x * u r x) ∧
            (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val (g (c - pt r))]
              fun x => riemannianVolumeDensity (g (c - pt r)) qV x * u r x)

private lemma normalized_component_family (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) {c T Cmetric : ℝ} (hT : 0 < T)
    (hJD : Icc (c - T) c ⊆ D.regular)
    (hmetric : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M) q (g t) Cmetric)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hcφ : HasCompactSupport φ)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    {Test : Type*} (J : Test → ℝ → TensorL2 1 0 q) (M₀ : ℝ) (hM₀ : 0 ≤ M₀)
    (hu : ∀ Z : Test, ∃! u : timeL2 (TensorH1Compl q 0 0) T,
      ((fun r => scalarH1ToL2 q (u r)) =ᵐ[timeMeasure T]
        fun r => vectorL2GradientContraction q φ hφ B hB hb (J Z r)) ∧ ‖u‖ ^ 2 ≤ M₀) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
      ∃! v : timeL2 (TensorH1Compl q 0 0) T,
        ‖v‖ ^ 2 ≤ N ∧ ∀ᵐ r ∂timeMeasure T,
          (scalarH1ToL2 q (v r) =ᵐ[riemannianVolumeMeasure I M q]
            fun x => riemannianVolumeDensity (g (c - projIcc 0 T hT.le r)) q x *
              vectorL2GradientContraction q φ hφ B hB hb (J Z r) x) ∧
          (scalarH1ToL2 q (v r) =ᵐ[riemannianVolumeMeasure I M
              (g (c - projIcc 0 T hT.le r))]
            fun x => riemannianVolumeDensity (g (c - projIcc 0 T hT.le r)) q x *
              vectorL2GradientContraction q φ hφ B hB hb (J Z r) x) := by
  let pt := projIcc 0 T hT.le
  obtain ⟨χ, hχ, hχc, _hχs, hχrange, hχnear⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
      (I := I) hcφ isOpen_univ (subset_univ _)
  have hone (x : M) (hx : x ∈ tsupport φ) : χ x = 1 :=
    ((eventually_nhdsSet_iff_forall.mp hχnear) x hx).self_of_nhds
  have haχ (x : M) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (hχrange x).1]
    exact (hχrange x).2
  obtain ⟨A, C, hA, hC, hs, ha, hbW, _hW, _hN, htime⟩ :=
    scalar_inverse_density_weight.{0, _, _, _} q g D hg χ hχ hχc (c - T) c hJD
  let N := Real.sqrt (2 * (A ^ 2 + C ^ 2))
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  have hm : Measurable pr :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)).subtype_mk
      _).measurable
  refine ⟨N ^ 2 * M₀, mul_nonneg (sq_nonneg _) hM₀, ?_⟩
  intro Z
  obtain ⟨u, hus, _⟩ := hu Z
  obtain ⟨v, hvs, _⟩ := htime (timeMeasure T) pr hm u
  have hvnorm : ‖v‖ ^ 2 ≤ N ^ 2 * M₀ := by
    calc
      ‖v‖ ^ 2 ≤ (N * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvs.2.1 2
      _ = N ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
      _ ≤ N ^ 2 * M₀ := mul_le_mul_of_nonneg_left hus.2 (sq_nonneg _)
  have hvref : ∀ᵐ r ∂timeMeasure T,
      scalarH1ToL2 q (v r) =ᵐ[riemannianVolumeMeasure I M q]
        fun x => riemannianVolumeDensity (g (pr r)) q x *
          vectorL2GradientContraction q φ hφ B hB hb (J Z r) x := by
    filter_upwards [hvs.2.2, hus.1] with r hr hur
    have hcut := normalized_cutoff_component q φ χ hφ hχ B 1 hB hb haχ hone
      (J Z r)
    rw [hur] at hr
    filter_upwards [hr, hcut] with x hx hcx
    rw [hx]
    calc
      χ x * riemannianVolumeDensity (g (pr r)) q x *
          vectorL2GradientContraction q φ hφ B hB hb (J Z r) x =
        riemannianVolumeDensity (g (pr r)) q x * (χ x *
          vectorL2GradientContraction q φ hφ B hB hb (J Z r) x) := by ring
      _ = _ := by rw [hcx]
  refine ⟨v, ⟨hvnorm, ?_⟩, ?_⟩
  · filter_upwards [hvref] with r hr
    refine ⟨hr, ?_⟩
    apply (Measure.absolutelyContinuous_of_le_smul
      (volumeMeasure_le q (g (pr r)) (lt_of_lt_of_le zero_lt_one
        (hmetric (pr r) (pr r).property).1)
          (fun x w => ((hmetric (pr r) (pr r).property).2 x (mem_univ x) w).2))).ae_eq
    exact hr
  · intro v' hv'
    apply Lp.ext
    filter_upwards [hv'.2, hvref] with r hr hvr
    apply scalarH1ToL2_injective q
    exact Lp.ext (hr.1.trans hvr.symm)

set_option maxHeartbeats 4800000 in
-- Retained default and 1200000 runs exhausted the original-source wrapper.
private theorem normalization_on_canonical_row {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) :
    normalizedComponentApplication S k hT ht := by
  classical
  unfold normalizedComponentApplication
  intro q O _σO Test hc pt V qV g φ hφ hcφ
  obtain ⟨B, hB, hb, M₀, hM₀, hu⟩ :=
    native_canonical_vector_scalar_h1 S k c T hT ht hw V φ hφ hcφ
  obtain ⟨F, _b, _hb, _⟩ := hw V
  have hg := (isSolutionOn_restrictOpen S hS V.val).smoothMetric
  have hJD : Icc (c - T) c ⊆ D.regular := by
    intro t ht
    have hmem : c - t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [sub_sub_cancel] using hreg (c - t) hmem
  refine ⟨B, hB, hb, ?_⟩
  exact normalized_component_family qV g D hg hT hJD F.metricBound φ hφ hcφ B hB hb
    (fun Z r => hc.choose V Z (pt r)) M₀ hM₀ hu

set_option maxHeartbeats 1200000 in
-- Retained default run exhausted the full original-conclusion conjunction.
theorem original_unit_sources_scalar_normalization {D : RealTimeInterval}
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
    ((((((((((((((((∃ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      ∃ hW : nativeCanonicalWeightedL2Contract S k hT ht,
        ∃ hG : nativeCanonicalGlobalGradientDensityContract S k hT ht.choose.choose,
          ∃ hw : nativeCanonicalVectorWeakEquationContract S k hT ht,
            nativeCanonicalGlobalGradientActionContract S k hT ht hW hG ∧
            nativeCompactVectorTestLocalityContract (c := c) S hT ∧
            nativeCanonicalVectorMassTraceContract S k hT ht hw ∧
            nativeCanonicalVectorLocalDualContract S k hT ht hw ∧
            nativeCanonicalVectorTimeTestingContract S k hT ht hw ∧
            nativeCanonicalVectorGeometricTestingContract S k hT ht hw ∧
            nativeCanonicalVectorReferenceTestingContract S k hT ht hw ∧
            nativeCanonicalVectorAdjointTestingContract S k hT ht hw ∧
            nativeCanonicalVectorGeneratorTestingContract S k hT ht hw ∧
            nativeCanonicalVectorComponentTestingContract S k hT ht hw ∧
            nativeCanonicalVectorComponentExpansionContract S k hT ht hw) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (φ : V.val → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
        (_hc : HasCompactSupport φ),
        vectorH1GradientContractionContract ((S.family.metric c).restrictOpen V.val) φ hφ ∧
        ∃ (B : ℝ) (hB : 0 ≤ B)
          (hb : ∀ x, Real.sqrt (((S.family.metric c).restrictOpen V.val).inner x
            (gradFun ((S.family.metric c).restrictOpen V.val) φ x)
            (gradFun ((S.family.metric c).restrictOpen V.val) φ x)) ≤ B),
          vectorGradientContractionTestContract ((S.family.metric c).restrictOpen V.val)
            φ hφ B hB hb)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT),
        vectorInverseMassTimeTestContract ((S.family.metric c).restrictOpen V.val)
          (fun r => (S.family.metric r).restrictOpen V.val) hT F.metricBound)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT),
        vectorInverseMassFiberDerivativeContract (solutionOnRestrictOpen S V.val)
          ((S.family.metric c).restrictOpen V.val) c ∧
        vectorInverseMassTestRateContract (solutionOnRestrictOpen S V.val)
          ((S.family.metric c).restrictOpen V.val) F.metricBound F.ricciBound F.scalarBound)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT),
        (∀ r : Icc (c - T) c,
          vectorAdjointCompactGeneratorContract ((S.family.metric r).restrictOpen V.val)
            (F.ricciBound r r.property) (F.scalarBound r r.property)) ∧
        vectorAdjointCompactGeneratorFamilyContract ((S.family.metric c).restrictOpen V.val)
          (fun r => (S.family.metric r).restrictOpen V.val)
          F.metricBound F.connectionBound F.ricciBound F.scalarBound)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      ∀ (V : O) (r : Icc (c - T) c),
        tensorRoughLaplacianLeibnizContract ((S.family.metric r).restrictOpen V.val) ∧
        vectorAdjointGeneratorLeibnizContract ((S.family.metric r).restrictOpen V.val))) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      ∀ (V : O) (a : V.val) (U : TopologicalSpace.Opens V.val), a ∈ U →
        DifferentialGeometry.Geometry.compactChartDifferentialsContract (I := I) a U)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      ∀ (V : O) (a : V.val) (U : TopologicalSpace.Opens V.val), a ∈ U →
        DifferentialGeometry.Geometry.compactChartVectorReconstructionContract (I := I) a U)) ∧
    (let P := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : P, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : P) (α : V.val) (O : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
        (hO : IsOpen O) (hOc : IsCompact (closure O))
        (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
        (lo hi : ℝ), lo < hi → Icc lo hi ⊆ Icc (0 : ℝ) T →
        ∀ (a b : ℝ), lo < a → b < hi →
        ∀ O₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
          IsOpen O₀ → closure O₀ ⊆ O →
          nativeMetricWeakInteriorRegularityContract ((S.family.metric c).restrictOpen V.val)
            (fun r => (S.family.metric (c - r)).restrictOpen V.val)
            lo hi α hO hOc hOs a b O₀)) ∧
    (∀ (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT),
      nativeCanonicalVectorWeakEquationContract S k hT ht →
        nativeCanonicalVectorScalarH1Contract S k hT ht)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (t : Icc (c - T) c) (r s : ℕ)
        (A : SmoothCcTensor ((S.family.metric t).restrictOpen V.val) r s),
        compactTensorL2ContractionContract ((S.family.metric t).restrictOpen V.val) r s A)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (t : Icc (c - T) c)
        (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := V.val)),
        compactVectorFirstOrderForcingContract ((S.family.metric t).restrictOpen V.val) Γ A)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ V : O,
        movingCovariantFieldRegularityContract
          (fun t => (S.family.metric t).restrictOpen V.val) D ∧
        inverseMassCovariantRegularityContract ((S.family.metric c).restrictOpen V.val)
          (fun t => (S.family.metric t).restrictOpen V.val) D)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ V : O,
        let q := (S.family.metric c).restrictOpen V.val
        let g := fun t => (S.family.metric t).restrictOpen V.val
        movingVectorSecondOrderContract g D ∧ compactMovingVectorRoughContract g D ∧
        ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
          ∃ Γ L : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
            (∀ t x, (Γ t).val x = Pro.MovingMass.vecCoefficient (g t) q x (X.val x)) ∧
            (∀ t, tsupport ((Γ t).val : ∀ x, TangentSpace I x) =
              tsupport (X.val : ∀ x, TangentSpace I x)) ∧
            (∀ t, compactTangentTensorEquiv (g t) (L t) =
              vectorWeakConnectionCoreOutput (g t) (compactTangentTensorEquiv (g t) (Γ t))) ∧
            (∀ t x, (L t).val x = -TensorMetric.vectorReconstructionAt x
              (DifferentialGeometry.Geometry.Connection.rawTensorConnLap (g t) 1 0
                (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x)) ∧
            (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
              (fun p : ℝ × V.val => (⟨p.2, (L p.1).val p.2⟩ : TangentBundle I V.val))
              (D.regular ×ˢ (univ : Set V.val))) ∧
            ∀ J : Set ℝ, IsCompact J → J ⊆ D.regular →
              ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J, ∀ x : V.val,
                (g t).inner x ((L t).val x) ((L t).val x) ≤ C)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ V : O,
        let q := (S.family.metric c).restrictOpen V.val
        let g := fun t => (S.family.metric t).restrictOpen V.val
        movingRicciCoefficientContract g D ∧ compactMovingVectorGeneratorContract g D ∧
        ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
          ∃ Γ G : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
            (∀ t x, (Γ t).val x = Pro.MovingMass.vecCoefficient (g t) q x (X.val x)) ∧
            (∀ t, tsupport ((Γ t).val : ∀ x, TangentSpace I x) =
              tsupport (X.val : ∀ x, TangentSpace I x)) ∧
            (∀ t x, (G t).val x = -TensorMetric.vectorReconstructionAt x
              (DifferentialGeometry.Geometry.Connection.rawTensorConnLap (g t) 1 0
                (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x) +
              ricciSharp (g t) x ((Γ t).val x) + metricScalarAt (g t) x • (Γ t).val x) ∧
            (∀ t, tsupport ((G t).val : ∀ x, TangentSpace I x) ⊆
              tsupport ((Γ t).val : ∀ x, TangentSpace I x)) ∧
            (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
              (fun p : ℝ × V.val => (⟨p.2, (G p.1).val p.2⟩ : TangentBundle I V.val))
              (D.regular ×ˢ (univ : Set V.val))) ∧
            (∀ J : Set ℝ, IsCompact J → J ⊆ D.regular →
              ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J, ∀ x : V.val,
                (g t).inner x ((G t).val x) ((G t).val x) ≤ C) ∧
            ∀ (t KR KS : ℝ)
              (hR : ∀ (x : V.val) (v : TangentSpace I x),
                |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
              (hSc : ∀ x : V.val, |metricScalarAt (g t) x| ≤ KS)
              (a : TensorH1Compl (g t) 1 0),
              vectorH1AdjointForm (g t) hR hSc a
                (smoothToTensorH1Compl (g t) 1 0 ⟨compactTangentTensorEquiv (g t) (Γ t)⟩) =
                ⟪TensorH1ComplToTensorL2 (g t) 1 0 a,
                  (compactTangentTensorEquiv (g t) (G t) : TensorL2 1 0 (g t))⟫_ℝ)) ∧
    (∀ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      nativeCanonicalVectorWeakEquationContract S k hT ht → forcingApplication S k hT ht)) ∧
    (∀ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      nativeCanonicalVectorWeakEquationContract S k hT ht →
        normalizedComponentApplication S k hT ht) := by
  intro hki hkm
  refine ⟨original_unit_sources_moving_forcing S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm, ?_⟩
  intro ht hw
  exact normalization_on_canonical_row S hS k hT hreg ht hw

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_scalar_normalization))
end MovingForcingConsumers
