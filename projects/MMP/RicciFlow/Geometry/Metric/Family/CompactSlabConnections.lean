/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.CompactSlabGeometry
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifferenceBounds

/-! # Actual connection bounds on compact regular slabs -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {g h : ℝ → SmoothRiemannianMetric I M}

omit [I.Boundaryless] in
theorem leviCivita_difference_restrictOpen (q r : SmoothRiemannianMetric I M)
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

omit [I.Boundaryless] in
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

private theorem difference_sq_continuousOn (hg : MetricFamilySmoothOn D g)
    (hh : MetricFamilySmoothOn D h) :
    ContinuousOn (fun p : ℝ × M => connectionDifferenceSq (g p.1) (h p.1) p.2)
      (D.regular ×ˢ (univ : Set M)) := by
  have gram {f : ℝ → SmoothRiemannianMetric I M} (hf : MetricFamilySmoothOn D f) :=
    chartGramMatrix_joint_contMDiffOn f D.regular
      (fun _ hp => (hf.metricCLMSmoothAt
        (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt)
  exact (connectionDifferenceSq_jointContMDiffOn g h (gram hg) (gram hh)).continuousOn

omit [I.Boundaryless] [T2Space M] in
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

theorem MetricFamilySmoothOn.exists_compact_connection_bounds
    (hg : MetricFamilySmoothOn D g) (hh : MetricFamilySmoothOn D h)
    {J : Set ℝ} (hJ : IsCompact J) (hJD : J ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ J, ∀ x ∈ K, ∀ v w : TangentSpace I x,
      let A := CovariantDerivative.difference (LeviCivita (h t)) (LeviCivita (g t)) x v w
      (g t).inner x A A ≤ B ^ 2 * (g t).inner x v v * (g t).inner x w w ∧
        (h t).inner x A A ≤ B ^ 2 * (h t).inner x v v * (h t).inner x w w := by
  obtain ⟨R, hR⟩ := (hJ.prod hK).exists_bound_of_continuousOn
    (((difference_sq_continuousOn hg hh).sqrt).mono (prod_mono hJD (subset_univ K)))
  obtain ⟨S, hS⟩ := (hJ.prod hK).exists_bound_of_continuousOn
    (((difference_sq_continuousOn hh hg).sqrt).mono (prod_mono hJD (subset_univ K)))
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

theorem MetricFamilySmoothOn.exists_uniform_open_vector_bounds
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
    (metricFamilySmoothOn_stationary q D).exists_compact_connection_bounds hg hJ hJD hK
  refine ⟨C, B, hC, hB, fun U hU t ht => ⟨?_, hB, ?_⟩⟩
  · exact ⟨hC, fun x _ v => (hbC U hU t ht x).1 v⟩
  · intro x v w
    dsimp only
    rw [leviCivita_difference_restrictOpen]
    simpa only [SmoothRiemannianMetric.restrictOpen_inner] using! hbB t ht x.val
      (hU x.property) v w

end DifferentialGeometry.Geometry.Curvature
