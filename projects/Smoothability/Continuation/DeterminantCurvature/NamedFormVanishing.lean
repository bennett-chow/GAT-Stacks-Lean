import Continuation.DeterminantCurvature.Donor.SuppliedFirstChernForm
import Continuation.DeterminantCurvature.CurvatureVanishing
import Continuation.DeterminantCurvature.PerturbationFlat

/-! # Vanishing of the original named smooth Chern forms on induced Spin geometry -/

noncomputable section
open Bundle DifferentialGeometry
open scoped Manifold ContDiff Topology
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.DeterminantCurvatureVariation4
open IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open IndexTheory.SpinCIndex.ProPublishedChernFormConsumer

namespace Smoothability.SpinSpinCCompatibility
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The original smooth curvature section vanishes at the actual supplied perturbation. -/
theorem suppliedCurvatureSection_eq_zero :
    curvatureSection s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
      (contMDiffOn_metricCoframe_symm c)
      (suppliedPerturbation s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
        (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c)
        (spinCFrameRegularity c)) = 0 := by
  apply ContMDiffSection.ext
  intro x
  ext v
  change curvatureValue s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
    (contMDiffOn_metricCoframe_symm c) _ x (v 0) (v 1) = 0
  exact (IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer.suppliedCurvatureValue_eq_constructed
    s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
    (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c) (spinCFrameRegularity c)
    x (v 0) (v 1)).symm.trans (suppliedCurvatureValue_eq_zero c x (v 0) (v 1))

/-- The unchanged named normalized form of the actual supplied determinant connection is zero. -/
theorem suppliedFirstChernForm_eq_zero :
    suppliedFirstChernForm s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
      (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c) (spinCFrameRegularity c) = 0 := by
  apply ContMDiffSection.ext
  intro x
  ext v
  change suppliedFirstChernForm s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
    (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c) (spinCFrameRegularity c) x v = 0
  have h := suppliedFirstChernForm_apply s.metric (metricCoframe c)
    (spinCCocycle_matchesCoframes c) (contMDiffOn_metricCoframe_symm c)
    (spinCConnectionForms c) (spinCFrameRegularity c) x v
  rw [suppliedCurvatureValue_eq_zero, Complex.zero_im, mul_zero] at h
  exact h

/-- The original reference member is zero; its connection and curvature definitions are retained. -/
theorem referenceFirstChernForm_eq_zero :
    actualFirstChernForm s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
      (contMDiffOn_metricCoframe_symm c) 0 = 0 := by
  have h := suppliedFirstChernForm_eq_zero c
  unfold suppliedFirstChernForm at h
  rw [suppliedPerturbation_eq_zero] at h
  exact h

end Smoothability.SpinSpinCCompatibility
