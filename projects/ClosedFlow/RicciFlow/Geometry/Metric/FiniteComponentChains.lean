/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.FiniteIntrinsicChains
import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
import DifferentialGeometry.Topology.Manifold.ConnectedComponent

/-! # Actual short chains without connectedness of the whole regular fiber

A finite intrinsic ball lies in the canonical connected component of its
center. The actual open-component metric has exactly the original distance.
The compact connected component supplies minimizing geodesic chains; the
returned points and distances live on the unchanged original manifold.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Metric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- Short intrinsic chains on a closed possibly disconnected manifold.
Only the finite intrinsic ball condition is required. No component witness,
component metric comparison or path is supplied by the caller. -/
theorem exists_short_intrinsic_chain_in_component
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q z : M)
    {D R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hz : riemannianEDistOf g q z < ENNReal.ofReal (D * R))
    (m : ℕ) (hm : 20 * D < (m : ℝ)) :
    ∃ x : ℕ → M, x 0 = q ∧ x m = z ∧
      ∀ k < m, riemannianEDistOf g (x k) (x (k + 1)) < ENNReal.ofReal (R / 20) := by
  let C := connectedComponentOpen (I := 𝓘(ℝ, E)) q
  let _ : CompactSpace C := connectedComponentOpen_compactSpace (I := 𝓘(ℝ, E)) q
  let _ : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := 𝓘(ℝ, E)) q
  let qC : C := ⟨q, mem_connectedComponent⟩
  let zC : C := ⟨z, DifferentialGeometry.Geometry.Metric.edistOf_ball_subset_connCompOpen
    g q (D * R) hz⟩
  have hdist : riemannianEDistOf (g.restrictOpen C) qC zC < ENNReal.ofReal (D * R) := by
    rw [DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen]
    exact hz
  obtain ⟨x, hx0, hxm, hhop⟩ := exists_short_intrinsic_chain
    (g.restrictOpen C) qC zC hD hR hdist m hm
  refine ⟨fun k => (x k : M), congrArg Subtype.val hx0, congrArg Subtype.val hxm, ?_⟩
  intro k hk
  have hh := hhop k hk
  rw [DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen] at hh
  exact hh

end RicciFlow.Geometry.Metric
