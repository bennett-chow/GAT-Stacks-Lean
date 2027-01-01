/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.UniformHigherCurvatureBounds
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

/-! The bound is chosen before the approximating family. This quantifier order
allows every normalized dyadic strip to use the same model constant. -/
theorem closedMovingBall_exists_uniform_metric_jet_curvature_bound
    (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C) (p : ℕ)
    : ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc a b, ∀ x ∈ C,
      ∀ h : SmoothRiemannianMetric I M,
        (∀ r ≤ p+2, metricDerivNorm r h (g t) (g t) x ≤ 1/2) →
        curvDerivNorm p h x ≤ B := by
  obtain ⟨A,hA,hmodel⟩ := exists_compact_curvature_tower_bound g hg hC p
  let J : ℝ := Real.sqrt (Module.finrank ℝ E : ℝ)+1
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  obtain ⟨B,hB,hbound⟩ := exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets
    (I := I) (M := M) p 2 J A (by norm_num) hJ hA
  refine ⟨B,hB,?_⟩
  intro t ht x hx h hjet
  have heq := metricUniformEquivalentOn_of_metricDerivNorm_le_half {x} (g t) h
    (fun y hy => by simpa only [Set.mem_singleton_iff.mp hy] using hjet 0 (by omega))
  have hcov (r : ℕ) (hr : r ≤ p+2) : metricCovDerivNorm r h (g t) x ≤ J := by
    have hh := covNorm_le_add r h (g t) (g t) x
    have hself : metricCovDerivNorm r (g t) (g t) x ≤
        Real.sqrt (Module.finrank ℝ E : ℝ) := by
      cases r with
      | zero => rw [DifferentialGeometry.Geometry.Metric.metricCovDerivNorm_self_zero]
      | succ r => rw [covNorm_self_succ]; exact Real.sqrt_nonneg _
    have hd := hjet r hr
    dsimp [J]
    linarith
  have hR (r : ℕ) (hr : r ≤ p) :
      Real.sqrt (normSq0S (g t) x (4+r) (iterCov (g t) 4 (metricRm04 (g t)) r x)) ≤ A := by
    have hh := hmodel t ht x hx r hr
    rwa [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq] at hh
  have hb := hbound (g t) h x (heq.2 x (Set.mem_singleton x)) hcov hR
  simpa only [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq] using hb

end RicciFlow.VolumeDichotomy
