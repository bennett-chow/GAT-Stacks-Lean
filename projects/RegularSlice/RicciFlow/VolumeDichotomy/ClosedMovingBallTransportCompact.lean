/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalMovingBallMoment

/-! # Compact model buffers before extinction -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- Properness of the shrinker potential supplies compact closed metric balls. -/
theorem closedMovingBall_model_closed_ball_compact
    (hn : normalizedGradientRicciSoliton g f) [NeZero (Module.finrank ℝ E)]
    (p : M) (r : ℝ) :
    IsCompact (riemannianClosedBallOf g p r) := by
  obtain ⟨A, _, hball⟩ := ball_subset_potential_sublevel hn p
  let R := max 1 (r + 1)
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp
    ((normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn).eventually_gt_atTop
      (A * R ^ 2))
  apply hK.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf g p r)
  intro x hx
  by_contra hnot
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hrR : r < R := lt_of_lt_of_le (by linarith : r < r + 1) (le_max_right _ _)
  have hxR : x ∈ riemannianBallOf g p R :=
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR)
  have hfx : f x ≤ A * R ^ 2 := hball R (le_max_left _ _) hxR
  exact (not_lt_of_ge hfx) (hout hnot)

end RicciFlow.VolumeDichotomy
