import Continuation.DiracCompactSpinor.CompactCharts
import Continuation.DiracGaussianIteration.HermitianRegularity
import Smoothability.LinearAlgebra.SpinorEnergyComparison
import Mathlib.Analysis.Real.Sqrt

/-! Compact disks for the original Hermitian pairing and original spinor total space. -/

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift

open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)

private local instance compactSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas

/-- Every sublevel disk of the original Hermitian self-pairing is compact in the
original total-space topology over a compact Hausdorff base. No coordinate norm replaces
that pairing, and the level may be any real number. -/
theorem isCompact_spinorHermitianFiber_sublevel (r : ℝ) :
    IsCompact {z : Bundle.TotalSpace S s.spinorCore.Fiber |
      (s.spinorHermitianFiber z.proj z.2 z.2).re ≤ r} := by
  have hc : Continuous (fun z : Bundle.TotalSpace S s.spinorCore.Fiber =>
      (s.spinorHermitianFiber z.proj z.2 z.2).re) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact Complex.continuous_re.continuousAt.comp
      (s.contMDiffAt_spinorHermitianFiber_totalSpace
        (n := ∞) contMDiffAt_id contMDiffAt_id).continuousAt
  apply (isClosed_le hc continuous_const).isCompact_of_trivialization_compact_bounds
    s.spinorConnectionChart (fun a => s.smoothFrameLiftCover.mem_cover a)
    (fun _ => Metric.closedBall (0 : S) (Real.sqrt r))
    (fun _ => isCompact_closedBall _ _)
  intro a z hz hza
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  calc
    ‖(s.spinorConnectionChart a z).2‖ ^ 2 ≤
        (spinorHermitian (s.spinorConnectionChart a z).2
          (s.spinorConnectionChart a z).2).re := norm_sq_le_spinorHermitian_self _
    _ = (s.spinorHermitianFiber z.proj z.2 z.2).re :=
      congrArg Complex.re (s.spinorHermitianFiber_connectionChart a z.proj hza z.2 z.2)
    _ ≤ r := hz

end Smoothability.TangentSpinLift
