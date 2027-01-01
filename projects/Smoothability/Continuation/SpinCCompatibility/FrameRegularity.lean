import Continuation.SpinCCompatibility.LeviCivitaCompatibility
import Continuation.SpinCCompatibility.Donor.FrameRegularity4
import Smoothability.Topology.TangentFrameConnectionSmooth

/-! # Geometric regularity for the actual constructed SpinC connection -/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology Matrix
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "RMat" => Matrix (Fin 4) (Fin 4) ℝ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness of the actual original matrix in each actual frame direction. -/
theorem contMDiffOn_frameConnectionMatrix (a : M) (k : Fin 4) :
    ContMDiffOn I 𝓘(ℝ, RMat) ∞
      (fun x => c.frameConnectionMatrix a x (c.frameColumn a k x)) (c.cover a) := by
  intro x hx
  apply contMDiffWithinAt_pi_module_iff.mpr
  intro i
  apply contMDiffWithinAt_pi_module_iff.mpr
  intro j
  exact c.contMDiffOn_frameConnectionMatrix_entry a k i j x hx

/-- All three geometric fields in the donor's regularity contract are proved. -/
theorem spinCFrameRegularity :
    Spin4.SpinCFrameRegularity4 (spinCConnectionForms c) s.metric (metricCoframe c) where
  frame_smooth a k := contMDiffOn_metricCoframe_symm c a (EuclideanSpace.single k 1)
  tangent_smooth a k := by
    have h := tangentMatrix.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_frameConnectionMatrix c a k)
    apply h.congr
    intro x hx
    change tangentForm c a x
      (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm
        (EuclideanSpace.single k 1)) = _
    rw [metricCoframe_symm_single c a x hx]
    rfl
  determinant_smooth _ _ := by
    exact contMDiffOn_const

end Smoothability.SpinSpinCCompatibility
