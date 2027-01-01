/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalInnerGeometry
import RicciFlow.VolumeDichotomy.CanonicalInnerRescale

/-! # Exact alignment of the old canonical and positive-pole closed rows

Adding the two finite offsets gives one cofinal original source index. Thus
old-slab metric convergence and the positive-pole source kernel construction
refer to exactly the same closed metric, rather than independent rows.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {B : ClosedBlowupSource (E := E) (N := N)} {n k : ℕ}

/-- The doubly rescaled positive-pole row is the exact q/2 rescaling of the
old canonical row at time -1+2s/q, at the same original source index. -/
theorem scalarRecanonicalMetric_eq_old_row
    (U : BlowupSlabTail B n) (V : ClosedPoleSlabTail B (2 * k + 1) 1 zero_le_one)
    (j : ℕ) {q : ℝ} (hq : 0 < q) (s : ℝ) :
    V.scalarRecanonicalMetric (U.offset + j) hq s =
      scaleMetric (q / 2) (half_pos hq)
        (((U.pointedSeq.term (V.offset + j)).S.base.metric) (-1 + 2 * (s / q))) := by
  have hidx : V.offset + (U.offset + j) = U.offset + (V.offset + j) := by omega
  unfold ClosedPoleSlabTail.scalarRecanonicalMetric
  rw [V.scalar_source_time_eq (U.offset + j) hq s]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  change (q * (B.scale (V.offset + (U.offset + j)) / 2)) *
      (B.flow.family.metric (B.time (V.offset + (U.offset + j)) +
        (2 * s / q - 1) / B.scale (V.offset + (U.offset + j)))).inner x v w =
    (q / 2) * (B.scale (U.offset + (V.offset + j)) *
      (B.flow.family.metric (B.time (U.offset + (V.offset + j)) +
        (-1 + 2 * (s / q)) / B.scale (U.offset + (V.offset + j)))).inner x v w)
  rw [hidx, show -1 + 2 * (s / q) = 2 * s / q - 1 by ring]
  ring

end RicciFlow.VolumeDichotomy
