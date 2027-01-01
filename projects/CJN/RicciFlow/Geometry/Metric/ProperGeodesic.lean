/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.Geometry.Metric.CompletenessCompatibility
import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
Properness and metric geodesics for the supplied compatible complete Riemannian metric.
-/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A complete compatible ambient metric is proper for the same metric. -/
theorem properSpace_of_compatible_complete_metric
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) : ProperSpace M := by
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  apply ProperSpace.of_isCompact_closedBall_of_le 0
  intro p R hR
  have heq : Metric.closedBall p R = riemannianClosedBallOf g p R := by
    ext x
    change dist x p ≤ R ↔ riemannianEDistOf g p x ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.ofReal_le_ofReal_iff hR, dist_comm]
  rw [heq]
  exact hg.closedEBall_isCompact p R
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual minimizing Riemannian curves give constant-speed metric paths
in the supplied complete compatible metric, including coincident endpoints. -/
theorem exists_metric_geodesic_path_of_compatible_complete_metric
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (p q : M) :
    ∃ γ : Path p q, ∀ s t, dist (γ s) (γ t) = dist s t * dist p q := by
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hedist (x y : M) : riemannianEDistOf g x y = edist x y := by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, ← IsRiemannianManifold.out (I := I)]
  have hlt : riemannianEDistOf g p q < ENNReal.ofReal (dist p q + 1) := by
    rw [hedist, edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
  obtain ⟨γ, hzero, hend, hsmooth, hmin⟩ :=
    exists_distance_parametrized_minimizer_of_isCompact_riemannianClosedBall
      g p q hlt (hg.closedEBall_isCompact p (dist p q + 1))
  have hL : (riemannianEDistOf g p q).toReal = dist p q := by
    rw [hedist, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  rw [hL] at hend hsmooth hmin
  have hmap (t : unitInterval) : (t : ℝ) * dist p q ∈ Icc 0 (dist p q) :=
    ⟨mul_nonneg t.property.1 dist_nonneg,
      (mul_le_mul_of_nonneg_right t.property.2 dist_nonneg).trans_eq (one_mul _)⟩
  let path : Path p q := {
    toFun := fun t => γ ((t : ℝ) * dist p q)
    continuous_toFun := hsmooth.continuousOn.comp_continuous
      (continuous_subtype_val.mul_const _) hmap
    source' := by simpa using hzero
    target' := by simpa using hend }
  refine ⟨path, ?_⟩
  intro s t
  have hh := hmin ((s : ℝ) * dist p q) (hmap s) ((t : ℝ) * dist p q) (hmap t)
  rw [hedist, edist_dist] at hh
  have hdist := congrArg ENNReal.toReal hh
  simp only [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal (abs_nonneg _)] at hdist
  change dist (γ ((s : ℝ) * dist p q)) (γ ((t : ℝ) * dist p q)) = _
  rw [hdist, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
  rfl
end DifferentialGeometry.Geometry.Riemannian
