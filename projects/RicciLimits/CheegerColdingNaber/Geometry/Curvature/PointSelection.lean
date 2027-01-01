/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointSelection
import CheegerColdingNaber.Geometry.Curvature.Scaling
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity

/-!
# Curvature selection on a complete Riemannian manifold

The norm is computed from the metric's actual Levi–Civita curvature. Properness
is deduced from metric completeness by the upstream Hopf–Rinow theorem; it is
not an additional assumption. Distances in the conclusion come from this same
metric. The source is Chow, *Lectures on Differential Geometry*, Chapter 7,
`chow-lecture07.tex`, label `hopfrinow thm v11`, and CFSZ, Section 2.1.
-/

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

-- Select the norm installed by the actual metric, avoiding the upstream model-norm instance.
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Escaping curvature values give separated selected points with the factor-four
bound at the curvature scale, on a complete connected Riemannian manifold. -/
theorem exists_separated_curvature_selection
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (y : ℕ → M)
    (hy : ∀ n, 0 < Real.sqrt (normSq0S g (y n) 4 (metricRm04 g (y n))))
    (hlim : Tendsto (fun n => Real.sqrt (normSq0S g (y n) 4 (metricRm04 g (y n))))
      atTop atTop) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    let f : M → ℝ := fun x => Real.sqrt (normSq0S g x 4 (metricRm04 g x))
    ∃ (φ : ℕ → ℕ) (x : ℕ → M), StrictMono φ ∧
      Pairwise (fun i j => R < (riemannianEDistOf g (x i) (x j)).toReal) ∧
      Tendsto (fun n => f (x n)) atTop atTop ∧
      ∀ n, (riemannianEDistOf g (x n) (y (φ n))).toReal < r ∧
        f (y (φ n)) ≤ f (x n) ∧
        ∀ z, (riemannianEDistOf g (x n) z).toReal ≤
          r * Real.sqrt (f (y (φ n))) / (2 * Real.sqrt (f (x n))) →
          f z ≤ 4 * f (x n) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  let : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g hg
  let f : M → ℝ := fun x => Real.sqrt (normSq0S g x 4 (metricRm04 g x))
  have hf : Continuous f := (normSq0S_cont g (metricRm04 g)).sqrt
  have hd (a b : M) : dist a b = (riemannianEDistOf g a b).toReal :=
    HopfRinow.riemMetric_dist_eq (I := I) a b
  obtain ⟨φ, x, hφ, hsep, hdiv, hsel⟩ :=
    Metric.exists_separated_point_selection_sequence hf hy hlim hr R
  refine ⟨φ, x, hφ, ?_, hdiv, ?_⟩
  · intro i j hij
    rw [← hd]
    exact hsep hij
  · intro n
    obtain ⟨hx, hval, hbound⟩ := hsel n
    refine ⟨?_, hval, ?_⟩
    · rwa [Metric.mem_ball, hd] at hx
    · intro z hz
      apply hbound z
      rw [Metric.mem_closedBall, dist_comm, hd]
      exact hz

end DifferentialGeometry.Geometry.Curvature
