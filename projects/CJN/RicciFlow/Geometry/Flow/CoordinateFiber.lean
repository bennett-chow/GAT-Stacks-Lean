/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.CoordinateLevel
import RicciFlow.Geometry.Flow.DistanceAbsoluteContinuity

/-! Actual flow points on exact coordinate fibers. The hitting time,
full Euclidean coordinate displacement and ambient metric displacement
are retained; no fiber projection or product structure is assumed. -/

noncomputable section
namespace RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set WithLp
open scoped Manifold ContDiff ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A buffered approximate coordinate translation along the actual flow
hits an exact coordinate fiber. The original coordinate array and the
actual metric displacement of the hitting point are controlled. -/
theorem exists_coordinate_fiber_point_along_flow
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (fun y => X y))
    {L T ε c : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hbound : ∀ z, Real.sqrt (g.inner z (X z) (X z)) ≤ L)
    {k : ℕ} (u : M → EuclideanSpace ℝ (Fin k)) (j : Fin k) {U : Set M}
    (hu : ContinuousOn (fun z => u z j) U) (x : M)
    (hpath : MapsTo (fun t => curveAt (fun y => X y) hc x t) (Icc (-T) T) U)
    (hlevel : |c - u x j| ≤ T - ε)
    (herror : ∀ t ∈ Icc (-T) T,
      ‖u (curveAt (fun y => X y) hc x t) -
        u x - t • PiLp.single 2 j 1‖ ≤ ε) :
    ∃ t ∈ Icc (-T) T, u (curveAt (fun y => X y) hc x t) j = c ∧
      |t - (c - u x j)| ≤ ε ∧
      ‖u (curveAt (fun y => X y) hc x t) -
        u x - (c - u x j) • PiLp.single 2 j 1‖ ≤ 2 * ε ∧
      dist (curveAt (fun y => X y) hc x t) x ≤ L * (|c - u x j| + ε) := by
  have hcont : ContinuousOn (fun t => u (curveAt (fun y => X y) hc x t) j) (Icc (-T) T) :=
    hu.comp (lipschitzWith_curveAt g hEnorm X hc hL hbound x).continuous.continuousOn hpath
  obtain ⟨t, ht, heq, htime, hcoord⟩ := exists_coordinate_level_of_uniform_translation
    (v := fun t => u (curveAt (fun y => X y) hc x t))
    (v₀ := u x) j hT hlevel hcont herror
  change |t - (c - u x j)| ≤ ε at htime
  refine ⟨t, ht, heq, htime, hcoord, ?_⟩
  have hd := (lipschitzWith_curveAt g hEnorm X hc hL hbound x).dist_le_mul t 0
  simp only [curveAt_zero, Real.coe_toNNReal _ hL, Real.dist_eq, sub_zero] at hd
  apply hd.trans
  apply mul_le_mul_of_nonneg_left _ hL
  have hh := abs_add_le (t - (c - u x j)) (c - u x j)
  rw [sub_add_cancel] at hh
  linarith
end RicciFlow.Geometry
