/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Metric.SetDistance
import Mathlib.Topology.Order.Compact

/-! # A genuine compact closure pair for physical set separation -/
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- Nonempty sets on a compact smooth slice have a pair in their actual closures
whose physical distance is no larger than the original set separation. Thus
open localization balls introduce no artificial distance approximation error. -/
theorem exists_closure_pair_le_riemannianSetDist
    (g : SmoothRiemannianMetric I M) {A B : Set M} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x ∈ closure A, ∃ y ∈ closure B,
      (riemannianEDistOf g x y).toReal ≤ riemannianSetDist g A B := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hk : IsCompact (closure A ×ˢ closure B) :=
    isClosed_closure.isCompact.prod isClosed_closure.isCompact
  obtain ⟨p, hp, hmin⟩ := hk.exists_isMinOn
    ((hA.mono subset_closure).prod (hB.mono subset_closure))
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨p.1, hp.1, p.2, hp.2, le_riemannianSetDist g hA hB ?_⟩
  intro x hx y hy
  exact hmin (show (x, y) ∈ closure A ×ˢ closure B from
    ⟨subset_closure hx, subset_closure hy⟩)

end RicciFlow.VolumeDichotomy
