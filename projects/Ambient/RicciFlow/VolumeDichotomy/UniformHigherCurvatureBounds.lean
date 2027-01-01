/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalCurvatureRows
import DifferentialGeometry.Geometry.Curvature.Bounds.MetricDerivatives
import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm
import DifferentialGeometry.Geometry.Operator.JetComparison
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Curvature.RiemannPerturbation
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar

/-! Uniform actual curvature transfer from fixed-reference metric jets. -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [BoundarylessManifold I M] in
/-- Finite collections of actual model curvature norms have one compact bound. -/
theorem exists_compact_curvature_tower_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C) (p : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc a b, ∀ x ∈ C, ∀ k ≤ p,
      curvDerivNorm k (g t) x ≤ A := by
  choose B hB hb using fun k => exists_compact_curvature_bound g isCompact_Icc hg hC k
  let A := ∑ k ∈ Finset.range (p+1), B k
  refine ⟨A,Finset.sum_nonneg (fun k _ => hB k),?_⟩
  intro t ht x hx k hk
  exact (hb k t ht x hx).trans (Finset.single_le_sum (fun r _ => hB r)
    (Finset.mem_range.mpr (by omega : k < p+1)))

/-- Uniform actual intrinsic curvature derivative bounds of any fixed order
follow from the original compact metric jets through two orders higher. -/
theorem exists_eventually_uniform_curvature_derivative_bound
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C) (p : ℕ)
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn C (p+2) (G j t) (g t) R < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      curvDerivNorm p (G j t) x ≤ B := by
  obtain ⟨A,hA,hmodel⟩ := exists_compact_curvature_tower_bound g hg hC p
  let J : ℝ := Real.sqrt (Module.finrank ℝ E : ℝ)+1
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  obtain ⟨B,hB,hbound⟩ := exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets
    (I := I) (M := M) p 2 J A (by norm_num) hJ hA
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_relative_metric_jets_lt R g G hab hg hC (p+2) hconv
    (by norm_num : (0 : ℝ) < 1/2)] with j hj
  intro t ht x hx
  have heq := metricUniformEquivalentOn_of_metricDerivNorm_le_half C (g t) (G j t)
    (fun y hy => (hj t ht y hy 0 (by omega)).le)
  have hcov (r : ℕ) (hr : r ≤ p+2) : metricCovDerivNorm r (G j t) (g t) x ≤ J := by
    have hh := covNorm_le_add r (G j t) (g t) (g t) x
    have hself : metricCovDerivNorm r (g t) (g t) x ≤
        Real.sqrt (Module.finrank ℝ E : ℝ) := by
      cases r with
      | zero => rw [DifferentialGeometry.Geometry.Metric.metricCovDerivNorm_self_zero]
      | succ r => rw [covNorm_self_succ]; exact Real.sqrt_nonneg _
    have hd := hj t ht x hx r hr
    dsimp [J]
    linarith
  have hR (r : ℕ) (hr : r ≤ p) :
      Real.sqrt (normSq0S (g t) x (4+r) (iterCov (g t) 4 (metricRm04 (g t)) r x)) ≤ A := by
    have hh := hmodel t ht x hx r hr
    rwa [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq] at hh
  have hb := hbound (g t) (G j t) x (heq.2 x hx) hcov hR
  simpa only [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq] using hb
end RicciFlow.VolumeDichotomy
