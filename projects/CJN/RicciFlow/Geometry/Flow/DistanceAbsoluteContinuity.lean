/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Flow.Speed
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! A bounded-speed actual flow is Lipschitz in time, so the distance
between two flow trajectories is absolutely continuous. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Bounded actual field speed gives a time-Lipschitz flow in the compatible
ambient metric, without a metric-completeness assumption. -/
theorem lipschitzWith_curveAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (fun y => X y))
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L) (x : M) :
    LipschitzWith (Real.toNNReal L) (fun t => curveAt (fun y => X y) hc x t) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h := riemannianEDistOf_curveAt_le g X hc hL hbound x s t
  rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
    ← IsRiemannianManifold.out (I := I), edist_dist] at h
  have hd := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (abs_nonneg (t - s)))).mp h
  simpa only [Real.coe_toNNReal _ hL, Real.dist_eq, abs_sub_comm] using hd

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual distance between two flow trajectories is absolutely
continuous in time; its Lipschitz bound is derived from field speed. -/
theorem absolutelyContinuousOnInterval_dist_curveAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (fun y => X y))
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L)
    (x y : M) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => dist (curveAt (fun z => X z) hc x t)
      (curveAt (fun z => X z) hc y t)) a b := by
  exact (LipschitzWith.dist.comp
    ((lipschitzWith_curveAt g hEnorm X hc hL hbound x).prodMk
      (lipschitzWith_curveAt g hEnorm X hc hL hbound y)))
    |>.lipschitzOnWith.absolutelyContinuousOnInterval
end DifferentialGeometry.Analysis.ODE
