import Continuation.DeterminantCurvature.Donor.SuppliedPerturbation
import Continuation.DeterminantCurvature.ReferenceFlat
import Continuation.SpinCCompatibility.FrameRegularity

/-! # The original supplied perturbation vanishes on the actual induced Spin geometry -/

noncomputable section
open Bundle DifferentialGeometry
open scoped Manifold ContDiff Topology
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer

namespace Smoothability.SpinSpinCCompatibility
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The generic original assembly uses the already proved actual reference coefficient. -/
theorem geometricDeterminantForm_eq_zero (a x : M) :
    (BundleDiracComposition4.geometricForms s.metric (metricCoframe c)
      (spinCCocycle_matchesCoframes c)
      (contMDiffOn_metricCoframe_symm c)).determinantForm a x = 0 :=
  referenceDeterminantForm_eq_zero c a x

/-- The donor's real difference section is zero, with both original connections retained. -/
theorem suppliedPerturbation_eq_zero :
    suppliedPerturbation s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
      (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c) (spinCFrameRegularity c) = 0 := by
  ext x X
  change ((spinCConnectionForms c).determinantForm _ x X -
    (BundleDiracComposition4.geometricForms s.metric (metricCoframe c)
      (spinCCocycle_matchesCoframes c)
      (contMDiffOn_metricCoframe_symm c)).determinantForm _ x X).im = 0
  rw [geometricDeterminantForm_eq_zero]
  change ((0 : ℂ) - 0).im = 0
  simp only [sub_self, Complex.zero_im]

end Smoothability.SpinSpinCCompatibility
