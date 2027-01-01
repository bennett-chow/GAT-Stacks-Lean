/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.MovingCoordinateMetric

/-! # Exact parabolic operator in a genuine moving coordinate chart -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
namespace RicciFlow.Geometry.Manifold
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] {Y : (ℝ × M) × F → M}

/-- The full heat operator with arbitrary potential pulls back to the actual
slice metric and the signed drift. Both differential identities are derived
from the chart, and no operator-compatibility hypothesis is used. -/
theorem MovingCoordinateChart.parabolic_operator
    (d : MovingCoordinateChart (I := I) Y) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ × M → ℝ) (ψ : ℝ × (M × M) → ℝ) (p : ℝ × M)
    (v : d.sliceDomain p)
    (hψ : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ ψ
      (p.1, p.2, Y (p, v))) :
    deriv (fun t => ψ (t, p.2, Y (p, v))) p.1 -
        laplacian (LeviCivita (g p.1)) (g p.1) (fun x => ψ (p.1, p.2, x)) (Y (p, v)) +
        Q (p.1, Y (p, v)) * ψ (p.1, p.2, Y (p, v)) =
      deriv (fun t => ψ (t, p.2, Y ((t, p.2), v))) p.1 -
        fderiv ℝ (fun w => ψ (p.1, p.2, Y (p, w))) v (d.drift (p, v)) -
        laplacian (LeviCivita (d.sliceMetric (g p.1) p)) (d.sliceMetric (g p.1) p)
          (fun w : d.sliceDomain p => ψ (p.1, p.2, Y (p, w))) v +
        Q (p.1, Y (p, v)) * ψ (p.1, p.2, Y (p, v)) := by
  have hq : (p, (v : F)) ∈ d.graph.source := v.property
  have hc := d.time_chain_rule hq (by simpa only [d.graph_eq] using hψ)
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun x => ψ (p.1, p.2, x)) (Y (p, v)) :=
    (hψ.comp (Y (p, v)) (contMDiffAt_const.prodMk
      (contMDiffAt_const.prodMk contMDiffAt_id))).of_le (by decide)
  have hl := d.sliceMetric_laplacian (g p.1) p v hs
  simp only [Function.comp_apply, d.graph_eq] at hc
  rw [hc, hl]

end RicciFlow.Geometry.Manifold
