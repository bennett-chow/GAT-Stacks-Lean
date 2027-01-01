import Continuation.DeterminantTransgression.Donor.PrimaryConnectionRegularity
import Continuation.SpinCCompatibility.LeviCivitaCompatibility
import Continuation.SpinCCompatibility.DeterminantRegularity

/-! The actual Spin connection supplies the original numerical theorem's geometric hypotheses. -/

noncomputable section
open IndexTheory.Index IndexTheory.Index.Spin4
open scoped Manifold ContDiff

namespace Smoothability.SpinSpinCCompatibility
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The original supplied tangent coefficient equals the original geometric LC coefficient. -/
theorem spinCConnectionForms_tangent_eq_geometricForms (a x : M)
    (hx : x ∈ (spinCCocycle c).baseSet a) :
    (spinCConnectionForms c).tangentForm a x =
      (BundleDiracComposition4.geometricForms s.metric (metricCoframe c)
        (spinCCocycle_matchesCoframes c) (contMDiffOn_metricCoframe_symm c)).tangentForm a x :=
  spinCConnectionForms_leviCivita c a x hx

end Smoothability.SpinSpinCCompatibility
