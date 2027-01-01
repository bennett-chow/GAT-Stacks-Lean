import Continuation.DeterminantCurvature.Curvature.Parallel
import Continuation.DeterminantCurvature.Donor.SuppliedCurvatureValue
import Continuation.SpinCCompatibility.DeterminantRegularity
import Continuation.SpinCCompatibility.FrameRegularity

/-! # Curvature vanishing for the actual induced Spin determinant connection -/

noncomputable section
open Bundle DifferentialGeometry
open scoped Manifold ContDiff Topology
open IndexTheory.Index IndexTheory.Index.Spin4
open DifferentialGeometry.Geometry.Curvature

namespace Smoothability.SpinSpinCCompatibility
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

local instance (x : M) : IsTopologicalAddGroup ((spinCCocycle c).determinantCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup ℂ)
local instance (x : M) : ContinuousSMul ℝ ((spinCCocycle c).determinantCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ ℂ)

/-- The exact bundled curvature vanishes on the genuine parallel unit. -/
theorem determinantCurvature_unit_eq_zero (x : M) (X Y : TangentSpace I x) :
    let := determinantCovariantDerivative_contMDiff c
    riemannOp (spinCConnectionForms c).determinantCovariantDerivative x X Y
      (show (spinCCocycle c).determinantCore.Fiber x from (1 : ℂ)) = 0 := by
  let := determinantCovariantDerivative_contMDiff c
  exact riemannOp_apply_eq_zero_of_parallel _ (determinant_unit_smooth c)
    (determinant_unit_parallel c) x X Y

/-- Vanishing of the donor's literal supplied curvature value, on the actual Spin geometry. -/
theorem suppliedCurvatureValue_eq_zero (x : M) (X Y : TangentSpace I x) :
    IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer.suppliedCurvatureValue
      s.metric (metricCoframe c) (spinCConnectionForms c) (spinCFrameRegularity c) x X Y = 0 := by
  exact determinantCurvature_unit_eq_zero c x X Y

end Smoothability.SpinSpinCCompatibility
