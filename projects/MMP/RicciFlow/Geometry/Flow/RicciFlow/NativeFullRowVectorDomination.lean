/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowComparison
import RicciFlow.Geometry.Metric.Family.CompactSlabConnections
import RicciFlow.Analysis.Sobolev.NativeWeightedSourceDomination
import DifferentialGeometry.Geometry.Metric.Family.CovariantDerivativeBounds

/-! # Moving-vector domination by the original full conjugate row -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped BigOperators
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩


omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma coordinate_metric_pair {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    (x₀ : M) (i j : CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2
        (coordinateFrameAt (I := I) x₀ i p.2) (coordinateFrameAt (I := I) x₀ j p.2))
      (D.regular ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  have hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.regular ×ˢ chartLeviCivitaGoodSet (I := I) x₀) :=
    fun _ hp => (hg.metricCLMSmoothAt
      (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hsnd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd : ℝ × M → M)
      (D.regular ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := contMDiffOn_snd
  have hf (k : CoordinateIdx (𝕜 := ℝ) E) :=
    ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn k).comp
      hsnd
      (fun _ hp => chartLeviCivitaGoodSet_mem_baseSet hp.2)
  have happ := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (E₃ := Bundle.Trivial M ℝ) (b := fun p : ℝ × M => p.2) hmetric (hf i) (hf j)
  intro p hp
  have h := happ p hp
  rw [Bundle.contMDiffWithinAt_totalSpace] at h
  exact h.2

omit [SigmaCompactSpace M] [T2Space M] in
private lemma difference_components {D : RealTimeInterval}
    {g h : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) (hh : MetricFamilySmoothOn D h)
    (x₀ : M) (n : Fin 3 → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => connectionDifferenceLowAt (g p.1) (h p.1) p.2
        (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
      (D.regular ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have gram {f : ℝ → SmoothRiemannianMetric I M} (hf : MetricFamilySmoothOn D f) :=
    chartGramMatrix_joint_contMDiffOn f D.regular
      (fun _ hp => (hf.metricCLMSmoothAt
        (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt)
  let frame := coordinateFrameAt (I := I) x₀
  let hf := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∑ l : CoordinateIdx (𝕜 := ℝ) E,
        (christoffelSymbolInFrame (leviCivitaConnectionOfMetric (g p.1)) frame hf p.2
            (n 0) (n 1) l -
          christoffelSymbolInFrame (leviCivitaConnectionOfMetric (h p.1)) frame hf p.2
            (n 0) (n 1) l) * (g p.1).inner p.2 (frame l p.2) (frame (n 2) p.2))
      (D.regular ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    intro p hp
    refine ContMDiffWithinAt.sum fun l _ => ?_
    exact (((connectionComponents_contMDiffOn g D.regular (gram hg)
      D.regular_isOpen.uniqueDiffOn x₀ (n 0) (n 1) l p hp).sub
      (connectionComponents_contMDiffOn h D.regular (gram hh)
        D.regular_isOpen.uniqueDiffOn x₀ (n 0) (n 1) l p hp)).mul
      (coordinate_metric_pair hg x₀ l (n 2) p hp))
  apply hs.congr
  intro p hp
  have hx := chartLeviCivitaGoodSet_mem_baseSet hp.2
  have hmd := ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
    (coordinateFrameSet_open (I := I) x₀) hx (n 1)).mdifferentiableAt (by simp)
  change Tensor0SSpace.eval (connectionDifferenceLowAt (g p.1) (h p.1) p.2)
    (fun a => frame (n a) p.2) = _
  rw [connectionDifferenceLowAt_apply]
  change (g p.1).inner p.2
    (CovariantDerivative.difference (leviCivitaConnectionOfMetric (g p.1))
      (leviCivitaConnectionOfMetric (h p.1)) p.2 (frame (n 1) p.2) (frame (n 0) p.2))
    (frame (n 2) p.2) = _
  rw [christoffelSymbolDifference_expansion _ _ frame hf hx, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul,
    christoffelSymbolDifferenceInFrame_eq_sub _ _ frame hf (n 0) (n 1) l hmd]

omit [SigmaCompactSpace M] [T2Space M] in
private lemma native_difference_sq_continuous {D : RealTimeInterval}
    {g h : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) (hh : MetricFamilySmoothOn D h) :
    ContinuousOn (fun p : ℝ × M => connectionDifferenceSq (g p.1) (h p.1) p.2)
      (D.regular ×ˢ (univ : Set M)) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have gram := chartGramMatrix_joint_contMDiffOn g D.regular
    (fun _ hp => (hg.metricCLMSmoothAt
      (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt)
  have smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => connectionDifferenceSq (g p.1) (h p.1) p.2)
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    let u := chartLeviCivitaGoodSet (I := I) p.2
    let frame := coordinateFrameAt (I := I) p.2
    let inv := fun q : ℝ × M => fun i j : CoordinateIdx (𝕜 := ℝ) E =>
      inverseMetricFlatModelInChartComponent (g q.1) p.2 i j (extChartAt I p.2 q.2)
    let comp := fun q : ℝ × M => fun n : Fin 3 → CoordinateIdx (𝕜 := ℝ) E =>
      connectionDifferenceLowAt (g q.1) (h q.1) q.2 (frameTuple frame q.2 n)
    have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => ∑ ns : Fin 3 → CoordinateIdx (𝕜 := ℝ) E,
          ∑ ms : Fin 3 → CoordinateIdx (𝕜 := ℝ) E,
            (∏ i : Fin 3, inv q (ns i) (ms i)) * comp q ns * comp q ms)
        (D.regular ×ˢ u) := by
      intro q hq
      refine ContMDiffWithinAt.sum fun ns _ => ContMDiffWithinAt.sum fun ms _ => ?_
      exact ((ContMDiffWithinAt.prod fun i _ =>
        inverseComponents_contMDiffOn g D.regular gram p.2 (ns i) (ms i) q hq).mul
          (difference_components hg hh p.2 ns q hq)).mul
          (difference_components hg hh p.2 ms q hq)
    have hn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => connectionDifferenceSq (g q.1) (h q.1) q.2)
        (D.regular ×ˢ u) := by
      apply hs.congr
      intro q hq
      have hx := chartLeviCivitaGoodSet_mem_baseSet hq.2
      rw [connectionDifferenceSq_def, normSq0S_eq_coord (g q.1) q.2 3
        (coordinateFrameAtBasis (I := I) p.2 hx) (inv q) (gInvBasisAt (g q.1) p.2 hx)]
      have hb (slots : Fin 3 → CoordinateIdx (𝕜 := ℝ) E) :
          (fun j => coordinateFrameAtBasis (I := I) p.2 hx (slots j)) =
            frameTuple frame q.2 slots := by
        funext j
        exact coordinateFrameAt_basis_apply (I := I) p.2 hx (slots j)
      simp only [coordInner0S, tensor0SComponent_apply, hb]
      rfl
    have hx : p.2 ∈ u := self_mem_chartLeviCivitaGoodSet (I := I) p.2
    apply (hn p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
    have hu : {q : ℝ × M | q.2 ∈ u} ∈ 𝓝 p :=
      ((chartLeviCivitaGoodSet_isOpen (I := I) p.2).preimage continuous_snd).mem_nhds hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with q hq hqu
    exact ⟨hq.1, hqu⟩
  exact smooth.continuousOn

variable {D : RealTimeInterval} {g h : ℝ → SmoothRiemannianMetric I M}

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem native_difference_restrictOpen (q r : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (x : U) (v w : TangentSpace I x) :
    CovariantDerivative.difference (LeviCivita (q.restrictOpen U))
        (LeviCivita (r.restrictOpen U)) x v w =
      CovariantDerivative.difference (LeviCivita q) (LeviCivita r) (x : M) v w := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) (x : M) v
  have hYU : restrictOpenTangentField U (fun y => Y y) x = v := by
    simpa only [restrictOpenTangentField_apply] using! hY
  conv_lhs => rw [← hYU]
  conv_rhs => rw [← hY]
  unfold CovariantDerivative.difference
  rw [IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x)
    (mdiffAt_restrictOpen_section U Y x),
    IsCovariantDerivativeOn.difference_apply _ _ (mem_univ (x : M)) Y.mdifferentiableAt]
  simp only [sub_apply]
  exact congrArg₂ (· - ·) (metricCov_restrictOpen_globalSection q U Y x w)
    (metricCov_restrictOpen_globalSection r U Y x w)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem difference_reverse (q r : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    CovariantDerivative.difference (LeviCivita q) (LeviCivita r) x v w =
      -CovariantDerivative.difference (LeviCivita r) (LeviCivita q) x v w := by
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x v
  rw [← hY]
  unfold CovariantDerivative.difference
  rw [IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x) Y.mdifferentiableAt,
    IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x) Y.mdifferentiableAt]
  simp only [sub_apply]
  abel

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem difference_bound (q r : SmoothRiemannianMetric I M)
    (x : M) (B : ℝ) (hB : 0 ≤ B) (hb : Real.sqrt (connectionDifferenceSq q r x) ≤ B)
    (v w : TangentSpace I x) :
    let A := CovariantDerivative.difference (LeviCivita q) (LeviCivita r) x v w
    q.inner x A A ≤ B ^ 2 * q.inner x v v * q.inner x w w := by
  dsimp only
  have hh := (connectionDifferenceVec_le q r x w v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hh
  rw [Real.sq_sqrt (metric_inner_self_nonneg q x _), mul_pow, mul_pow,
    Real.sq_sqrt (metric_inner_self_nonneg q x w),
    Real.sq_sqrt (metric_inner_self_nonneg q x v)] at hs
  simpa only [metricCov, LeviCivita, mul_right_comm] using hs

omit [SigmaCompactSpace M] in
private theorem native_compact_connection_bounds
    (hg : MetricFamilySmoothOn D g) (hh : MetricFamilySmoothOn D h)
    {J : Set ℝ} (hJ : IsCompact J) (hJD : J ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ J, ∀ x ∈ K, ∀ v w : TangentSpace I x,
      let A := CovariantDerivative.difference (LeviCivita (h t)) (LeviCivita (g t)) x v w
      (g t).inner x A A ≤ B ^ 2 * (g t).inner x v v * (g t).inner x w w ∧
        (h t).inner x A A ≤ B ^ 2 * (h t).inner x v v * (h t).inner x w w := by
  obtain ⟨R, hR⟩ := (hJ.prod hK).exists_bound_of_continuousOn
    (((native_difference_sq_continuous hg hh).sqrt).mono (prod_mono hJD (subset_univ K)))
  obtain ⟨S, hS⟩ := (hJ.prod hK).exists_bound_of_continuousOn
    (((native_difference_sq_continuous hh hg).sqrt).mono (prod_mono hJD (subset_univ K)))
  let B := max 0 (max R S)
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨B, hB, fun t ht x hx v w => ?_⟩
  dsimp only
  constructor
  · rw [difference_reverse (h t) (g t)]
    simp only [map_neg, neg_apply, neg_neg]
    apply difference_bound (g t) (h t) x B hB
    have hr := hR (t, x) ⟨ht, hx⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hr
    exact hr.trans ((le_max_left R S).trans (le_max_right 0 _))
  · apply difference_bound (h t) (g t) x B hB
    have hs := hS (t, x) ⟨ht, hx⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hs
    exact hs.trans ((le_max_right R S).trans (le_max_right 0 _))

omit [SigmaCompactSpace M] in
private theorem native_uniform_open_vector_bounds
    (hg : MetricFamilySmoothOn D g)
    {J : Set ℝ} (hJ : IsCompact J) (hJD : J ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) (q : SmoothRiemannianMetric I M) :
    ∃ C B : ℝ, 1 ≤ C ∧ 0 ≤ B ∧
      ∀ U : TopologicalSpace.Opens M, (U : Set M) ⊆ K → ∀ t ∈ J,
        MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U)
          ((g t).restrictOpen U) C ∧
        VectorConnectionBound (q.restrictOpen U) ((g t).restrictOpen U) B := by
  obtain ⟨C, hC, hbC⟩ := hg.exists_uniform_open_metric_curvature_bounds hJ hJD hK q
  obtain ⟨B, hB, hbB⟩ :=
    native_compact_connection_bounds (metricFamilySmoothOn_stationary q D) hg hJ hJD hK
  refine ⟨C, B, hC, hB, fun U hU t ht => ⟨?_, hB, ?_⟩⟩
  · exact ⟨hC, fun x _ v => (hbC U hU t ht x).1 v⟩
  · intro x v w
    dsimp only
    rw [native_difference_restrictOpen]
    simpa only [SmoothRiemannianMetric.restrictOpen_inner] using! hbB t ht x.val
      (hU x.property) v w


private lemma finite_open_volume (g : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) [SigmaCompactSpace U] :
    IsFiniteMeasure (riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsFiniteMeasure ((riemannianVolumeMeasure I M g).restrict U) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
  have hm := map_riemannianVolumeMeasure_restrictOpen g U
  let : IsFiniteMeasure (Measure.map (Subtype.val : U → M)
      (riemannianVolumeMeasure I U (g.restrictOpen U))) := hm.symm ▸ inferInstance
  exact Measure.isFiniteMeasure_of_map continuous_subtype_val.measurable.aemeasurable


private lemma precompact_scalar_l2 (q₀ : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) {K : Set M} (hK : IsCompact K)
    (U : TopologicalSpace.Opens M) (hUK : (U : Set M) ⊆ K) [SigmaCompactSpace U] :
    ∃ b : Lp ℝ 2 (riemannianVolumeMeasure I U (q₀.restrictOpen U)),
      b =ᵐ[riemannianVolumeMeasure I U (q₀.restrictOpen U)] (fun x : U => f (x : M)) := by
  let μ := riemannianVolumeMeasure I U (q₀.restrictOpen U)
  let : IsFiniteMeasure μ := finite_open_volume q₀ hK U hUK
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn f.contMDiff.continuous.continuousOn
  have ha (x : U) : |f (x : M)| ≤ A := by
    simpa only [Real.norm_eq_abs] using hA (x : M) (hUK x.property)
  let B : BoundedContinuousFunction U ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : U => f (x : M), f.contMDiff.continuous.comp continuous_subtype_val⟩
      (2 * A) (fun x y => by
        change |f (x : M) - f (y : M)| ≤ 2 * A
        exact (abs_sub _ _).trans (by linarith [ha x, ha y]))
  exact ⟨BoundedContinuousFunction.toLp 2 μ ℝ B,
    BoundedContinuousFunction.coeFn_toLp 2 μ ℝ B⟩

private lemma scalar_forms_independent (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C C' : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hb' : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C') :
    scalarMetricFamilyMass q g hb = scalarMetricFamilyMass q g hb' ∧
    scalarMetricFamilyEnergy q g hb = scalarMetricFamilyEnergy q g hb' := by
  constructor <;> funext t
  · unfold scalarMetricFamilyMass
    rw [scalarH1MetricEquiv_independent q (g t) (hb t t.property) (hb' t t.property)]
  · unfold scalarMetricFamilyEnergy
    rw [scalarH1MetricEquiv_independent q (g t) (hb t t.property) (hb' t t.property)]

private lemma project_mass_dual
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ}
    (mv fv : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (ms es : ℝ → Y →L[ℝ] Y →L[ℝ] ℝ)
    (V : ℝ → X) (U : ℝ → Y) (W : ℝ → X × Y)
    (hW : W =ᵐ[timeMeasure T] fun t => (V t, U t)) (iv₀ : X →L[ℝ] ℝ) (is₀ : Y →L[ℝ] ℝ)
    (p : timeH1 ((X × Y) →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T] fun t =>
      ((mv t).bilinearComp (ContinuousLinearMap.fst ℝ X Y) (ContinuousLinearMap.fst ℝ X Y) +
        (ms t).bilinearComp (ContinuousLinearMap.snd ℝ X Y) (ContinuousLinearMap.snd ℝ X Y))
          (W t))
    (hd : p.deriv =ᵐ[timeMeasure T] fun t =>
      ((fv t).bilinearComp (ContinuousLinearMap.fst ℝ X Y) (ContinuousLinearMap.fst ℝ X Y) -
        (es t).bilinearComp (ContinuousLinearMap.snd ℝ X Y) (ContinuousLinearMap.snd ℝ X Y))
          (W t))
    (h0 : p.initial = iv₀.comp (ContinuousLinearMap.fst ℝ X Y) +
      is₀.comp (ContinuousLinearMap.snd ℝ X Y)) :
    ∃ (pv : timeH1 (X →L[ℝ] ℝ) T) (ps : timeH1 (Y →L[ℝ] ℝ) T),
      (pv.toFun =ᵐ[timeMeasure T] fun t => mv t (V t)) ∧
      (pv.deriv =ᵐ[timeMeasure T] fun t => fv t (V t)) ∧ pv.initial = iv₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ a, pv.toFun t a = p.toFun t (a, 0)) ∧
      (ps.toFun =ᵐ[timeMeasure T] fun t => ms t (U t)) ∧
      (ps.deriv =ᵐ[timeMeasure T] fun t => -es t (U t)) ∧ ps.initial = is₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ a, ps.toFun t a = p.toFun t (0, a)) := by
  let Lv := (ContinuousLinearMap.compL ℝ X (X × Y) ℝ).flip (ContinuousLinearMap.inl ℝ X Y)
  let Ls := (ContinuousLinearMap.compL ℝ Y (X × Y) ℝ).flip (ContinuousLinearMap.inr ℝ X Y)
  obtain ⟨pv, hv0, hvt, hvd⟩ := exists_timeH1_comp_clm Lv p
  obtain ⟨ps, hs0, hst, hsd⟩ := exists_timeH1_comp_clm Ls p
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T := ae_restrict_mem measurableSet_Icc
  refine ⟨pv, ps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hp, ht, hW] with t hpt htK hwt
    rw [hvt t htK, hpt, hwt]
    ext a
    simp [Lv]
  · filter_upwards [hd, hvd, hW] with t hdt hvdt hwt
    rw [hvdt, hdt, hwt]
    ext a
    simp [Lv]
  · rw [hv0, h0]
    ext a
    simp [Lv]
  · intro t htK a
    rw [hvt t htK]
    rfl
  · filter_upwards [hp, ht, hW] with t hpt htK hwt
    rw [hst t htK, hpt, hwt]
    ext a
    simp [Ls]
  · filter_upwards [hd, hsd, hW] with t hdt hsdt hwt
    rw [hsdt, hdt, hwt]
    ext a
    simp [Ls]
  · rw [hs0, h0]
    ext a
    simp [Ls]
  · intro t htK a
    rw [hst t htK]
    rfl

private lemma scalar_comparison_for_any_bound {D : RealTimeInterval}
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
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let g := fun t => (S.family.metric (c - t)).restrictOpen U
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ (C : ℝ) (hb : ∀ t ∈ Icc 0 T,
      MetricUniformEquivalentOn (univ : Set U) q (g t) C),
      ∀ (V : timeL2 (TensorH1Compl q 0 0) T)
        (p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T),
        (p.toFun =ᵐ[timeMeasure T] fun t => scalarMetricFamilyMass q g hb (pt t) (V t)) →
        (p.deriv =ᵐ[timeMeasure T] fun t => -scalarMetricFamilyEnergy q g hb (pt t) (V t)) →
        ∀ v : Icc 0 T → Lp ℝ 2 (riemannianVolumeMeasure I U q),
          Continuous v →
          ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => scalarH1ToL2 q (V t)) →
          (∀ᵐ x ∂riemannianVolumeMeasure I U q, v ⟨0, le_rfl, hT.le⟩ x ≤ k c (x : M)) →
          ∀ t : Icc 0 T,
            (∀ᵐ x ∂riemannianVolumeMeasure I U q, v t x ≤ k (c - t) (x : M)) ∧
            (∀ᵐ x ∂riemannianVolumeMeasure I U (g t), v t x ≤ k (c - t) (x : M)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q g pt C hb V p hp hd v hv hva h0
  obtain ⟨C', hb', hcompare⟩ :=
    exists_native_open_full_row_comparison S hS k hk hpos hheat hK U hUK hT hreg
  have he := scalar_forms_independent q g hb hb'
  apply hcompare V p (by simpa only [he.1] using hp)
    (by simpa only [he.2] using hd) v hv hva
  change ∀ᵐ x ∂riemannianVolumeMeasure I U q, v ⟨0, le_rfl, hT.le⟩ x ≤ k (c - 0) (x : M)
  simpa only [sub_zero] using h0

private lemma first_mass_pair
    {X Y A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (Jv : A →L[ℝ] A →L[ℝ] ℝ) (Js : B →L[ℝ] B →L[ℝ] ℝ)
    (i : X →L[ℝ] A) (j : Y →L[ℝ] B) (v : A) (s : B) (p : X × Y →L[ℝ] ℝ)
    (hp : ∀ a b, p (a, b) = Jv v (i a) + Js s (j b)) (a : X) :
    Jv v (i a) = p (a, 0) := by
  simpa only [map_zero, add_zero] using (hp a 0).symm

private lemma full_row_vector_with_bounds {D : RealTimeInterval}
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
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let gf := fun t => (S.family.metric t).restrictOpen U
    let g := fun t => gf (c - t)
    let J := Icc (c - T) c
    let σ : Icc (0 : ℝ) T → J := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : J := ⟨c, sub_le_self c hT.le, le_rfl⟩
    let pt := projIcc 0 T hT.le
    ∀ (C B : ℝ) (_hC : 1 ≤ C) (_hB : 0 ≤ B),
    ∀ hb : ∀ s ∈ J, MetricUniformEquivalentOn (univ : Set U) q (gf s) C,
    ∀ hA : ∀ s ∈ J, VectorConnectionBound q (gf s) B,
    ∀ hR : ∀ s ∈ J, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (gf s) x v v| ≤ C * (gf s).inner x v v,
    ∀ _hSc : ∀ s ∈ J, ∀ x : U, |metricScalarAt (gf s) x| ≤ C,
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ J from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let i := TensorH1ComplToTensorL2 q 1 0
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let Jv := vectorL2FamilyMass q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    ∃ N : ∀ s : J, TensorL2 1 0 (gf s) → Lp ℝ 2 (riemannianVolumeMeasure I U (gf s)),
      (∀ s, LipschitzWith 1 (N s) ∧ ∀ a : SmoothCcTensor (gf s) 1 0,
        N s (a : TensorL2 1 0 (gf s)) =ᵐ[riemannianVolumeMeasure I U (gf s)]
          (fun x => Real.sqrt ((gf s).inner x (reconstructVectorField (gf s) a x)
            (reconstructVectorField (gf s) a x)))) ∧
      (∀ (s : J) (u : TensorL2 1 0 (gf s)), ‖N s u‖ = ‖u‖ ∧
        ∀ᵐ x ∂riemannianVolumeMeasure I U (gf s), 0 ≤ N s u x) ∧
      ∀ u : TensorL2 1 0 q,
        (∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ k c (x : M)) →
        ∃ (V : timeL2 (TensorH1Compl q 1 0) T)
          (p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T)
          (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q)),
          (p.toFun =ᵐ[timeMeasure T] fun t => mv (pt t) (V t)) ∧
          (p.deriv =ᵐ[timeMeasure T] fun t => fv (pt t) (V t)) ∧
          p.initial = (innerSL ℝ u).comp i ∧
          v ⟨0, le_rfl, hT.le⟩ = u ∧
          ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => i (V t)) ∧
          (∀ t a, Jv t (v t) (i a) = p.toFun t a) ∧
          ∀ t : Icc (0 : ℝ) T,
            (∀ᵐ x ∂riemannianVolumeMeasure I U q,
              N (σ t) (Ft t (v t)) x ≤ k (c - t) (x : M)) ∧
            (∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
              N (σ t) (Ft t (v t)) x ≤ k (c - t) (x : M)) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q gf g J σ tc pt
  have hJD : J ⊆ D.regular := by
    intro s hs
    have ht : c - s ∈ Icc (0 : ℝ) T := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    simpa only [sub_sub_cancel] using hreg (c - s) ht
  intro C B hC _hB hb hA hR hSc hf hbRev hARev hRRev i mv fv Jv Ft
  have hnative := exists_native_dominated_vector_scalar_pair (solutionOnRestrictOpen S U)
    (isSolutionOn_restrictOpen S hS U) hT (zero_le_one.trans hC) hJD hb hA hR hSc
  dsimp only [solutionOnRestrictOpen, SolutionOn.family] at hnative
  obtain ⟨N, hN, hNnorm, _A, _hA, hevol⟩ := hnative
  obtain ⟨b, hbval⟩ := precompact_scalar_l2 (S.family.metric c) (k c) hK U hUK
  refine ⟨N, hN, hNnorm, ?_⟩
  intro u hu
  have hub : ∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ b x := by
    filter_upwards [hu, hbval] with x hx hb₀
    exact hx.trans_eq hb₀.symm
  obtain ⟨V, Vs, cv, cs, _hVN, _hSN, hcva, hcsa, hcv0, hcs0, _hposcs, _hposVs,
    _hIdV, _hIdS, _hEv, _hEs, W, hW, _hWpos, p, hp, hpd, hp0, hpair, hdomq, hdomg⟩ :=
    hevol u b hub
  have hWt : W =ᵐ[timeMeasure T] (fun t => (V t, Vs t)) := by
    filter_upwards [ae_restrict_of_ae hW,
      ae_restrict_mem measurableSet_Icc] with t ht htK
    simpa only [indicator_of_mem htK] using ht
  obtain ⟨pv, ps, hpv, hpdv, hpv0, hpvt, hps, hpds, _hps0, _hpst⟩ :=
    project_mass_dual _ _ _ _ V Vs W hWt _ _ p hp hpd hp0
  have hcsdom := scalar_comparison_for_any_bound S hS k hk hpos hheat hK U hUK hT hreg
    C hbRev Vs ps hps hpds cs cs.continuous hcsa (by
      filter_upwards [hbval] with x hx
      simpa only [hcs0] using hx.le)
  refine ⟨V, pv, cv, hpv, hpdv, hpv0, hcv0, hcva, ?_, ?_⟩
  · intro t a
    have hm := first_mass_pair _ _ _ _ _ _ _ (hpair t) a
    have ht := hpvt t t.property a
    exact hm.trans ht.symm
  · intro t
    constructor
    · filter_upwards [hdomq t, (hcsdom t).1] with x hx hsx
      exact hx.trans hsx
    · filter_upwards [hdomg t, (hcsdom t).2] with x hx hsx
      exact hx.trans hsx

theorem exists_native_open_full_row_dominated_vector {D : RealTimeInterval}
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
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let gf := fun t => (S.family.metric t).restrictOpen U
    let g := fun t => gf (c - t)
    let J := Icc (c - T) c
    let σ : Icc (0 : ℝ) T → J := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : J := ⟨c, sub_le_self c hT.le, le_rfl⟩
    let pt := projIcc 0 T hT.le
    ∃ C B : ℝ, ∃ _hC : 1 ≤ C, ∃ _hB : 0 ≤ B,
    ∃ hb : ∀ s ∈ J, MetricUniformEquivalentOn (univ : Set U) q (gf s) C,
    ∃ hA : ∀ s ∈ J, VectorConnectionBound q (gf s) B,
    ∃ hR : ∀ s ∈ J, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (gf s) x v v| ≤ C * (gf s).inner x v v,
    ∃ _hSc : ∀ s ∈ J, ∀ x : U, |metricScalarAt (gf s) x| ≤ C,
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ J from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let i := TensorH1ComplToTensorL2 q 1 0
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let Jv := vectorL2FamilyMass q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    ∃ N : ∀ s : J, TensorL2 1 0 (gf s) → Lp ℝ 2 (riemannianVolumeMeasure I U (gf s)),
      (∀ s, LipschitzWith 1 (N s) ∧ ∀ a : SmoothCcTensor (gf s) 1 0,
        N s (a : TensorL2 1 0 (gf s)) =ᵐ[riemannianVolumeMeasure I U (gf s)]
          (fun x => Real.sqrt ((gf s).inner x (reconstructVectorField (gf s) a x)
            (reconstructVectorField (gf s) a x)))) ∧
      (∀ (s : J) (u : TensorL2 1 0 (gf s)), ‖N s u‖ = ‖u‖ ∧
        ∀ᵐ x ∂riemannianVolumeMeasure I U (gf s), 0 ≤ N s u x) ∧
      ∀ u : TensorL2 1 0 q,
        (∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ k c (x : M)) →
        ∃ (V : timeL2 (TensorH1Compl q 1 0) T)
          (p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T)
          (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q)),
          (p.toFun =ᵐ[timeMeasure T] fun t => mv (pt t) (V t)) ∧
          (p.deriv =ᵐ[timeMeasure T] fun t => fv (pt t) (V t)) ∧
          p.initial = (innerSL ℝ u).comp i ∧
          v ⟨0, le_rfl, hT.le⟩ = u ∧
          ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => i (V t)) ∧
          (∀ t a, Jv t (v t) (i a) = p.toFun t a) ∧
          ∀ t : Icc (0 : ℝ) T,
            (∀ᵐ x ∂riemannianVolumeMeasure I U q,
              N (σ t) (Ft t (v t)) x ≤ k (c - t) (x : M)) ∧
            (∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
              N (σ t) (Ft t (v t)) x ≤ k (c - t) (x : M)) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q gf g J σ tc pt
  have hJD : J ⊆ D.regular := by
    intro s hs
    have ht : c - s ∈ Icc (0 : ℝ) T := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    simpa only [sub_sub_cancel] using hreg (c - s) ht
  obtain ⟨C, hC, hcurv⟩ := hS.smoothMetric.exists_uniform_open_metric_curvature_bounds
    isCompact_Icc hJD hK (S.family.metric c)
  have hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set U) q (gf t) C :=
    fun t ht => ⟨hC, fun x _ v => (hcurv U hUK t ht x).1 v⟩
  have hR : ∀ t ∈ J, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (gf t) x v v| ≤ C * (gf t).inner x v v :=
    fun t ht x v => (hcurv U hUK t ht x).2.1 v
  have hSc : ∀ t ∈ J, ∀ x : U, |metricScalarAt (gf t) x| ≤ C :=
    fun t ht x => (hcurv U hUK t ht x).2.2
  obtain ⟨_, B, _, hB, hconn⟩ := native_uniform_open_vector_bounds hS.smoothMetric
    isCompact_Icc hJD hK (S.family.metric c)
  have hA : ∀ t ∈ J, VectorConnectionBound q (gf t) B :=
    fun t ht => (hconn U hUK t ht).2
  exact ⟨C, B, hC, hB, hb, hA, hR, hSc,
    full_row_vector_with_bounds S hS k hk hpos hheat hK U hUK hT hreg
      C B hC hB hb hA hR hSc⟩

end DifferentialGeometry.PDE.RicciFlow
