/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportCompact
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Solution

/-! # A uniform actual Ricci bound on the one normalized model strip -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The constant is chosen on [-1,0] and a fixed base-metric ball. It has no
backward scale or strip index, and controls the full actual Ricci tensor norm. -/
theorem closedMovingBall_exists_normalized_strip_ricci_bound
    (hn : normalizedGradientRicciSoliton g f) [NeZero (Module.finrank ℝ E)]
    (p : M) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Icc (-1 : ℝ) 0,
      ∀ x ∈ riemannianClosedBallOf g p R,
        Real.sqrt (normSq0S (canonicalMetricFamily g f 1 hn.1 hn.2.1 s) x 2
          (metricRicciAt (canonicalMetricFamily g f 1 hn.1 hn.2.1 s) x)) ≤ B := by
  let D := RealTimeInterval.closed (-1) 0 (by norm_num)
  have hD : D.carrier ⊆ canonicalTimeDomain 1 := by
    intro s hs
    have hs0 : s ≤ 0 := hs.2
    change 0 < 1 - 1 * s
    linarith
  let S := canonicalSolutionOn g f 1 hn.1 hn.2.1 D
  have hS := canonicalSolutionOn_isSolutionOn g f 1 hn.1 hn.2.1 D hD
  obtain ⟨C, hC⟩ := exists_normSq0S_le_of_isCompact S.base.metric S.ricciAt
    hS.smoothMetric.metricTensor_cont hS.ricciCont
    (show IsCompact D.carrier from isCompact_Icc)
    (closedMovingBall_model_closed_ball_compact hn p R)
  refine ⟨Real.sqrt (max 0 C) + 1, by positivity, ?_⟩
  intro s hs x hx
  have hh := (hC s hs x hx).trans (le_max_right 0 C)
  have hb := Real.sqrt_le_sqrt hh
  exact hb.trans (by linarith)

end RicciFlow.VolumeDichotomy
