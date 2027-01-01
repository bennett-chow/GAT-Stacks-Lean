import Continuation.DeterminantThom.Donor.SpinCDeterminantAssociatedHomeomorph4
import Continuation.SpinCCompatibility.DeterminantIntegralVanishing

/-! Independent consumer of the actual determinant associated bundle on a Spin lift. -/
noncomputable section
open Bundle Set
open IndexTheory.Index IndexTheory.Index.Spin4
open Smoothability Smoothability.SpinSpinCCompatibility
open DeterminantCircle4 DeterminantOrbitBase4 DeterminantAssociatedFiber4
open DeterminantAssociatedHomeomorph4 OrbitPrincipalFiber OrbitAssociatedLine
open scoped Manifold ContDiff Topology

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

example (a : TotalSpace ℂ (Line (X := (circleCore (spinCCocycle c)).TotalSpace) (-1))) :
    (totalHomeomorph (spinCCocycle c) a).proj =
      baseHomeomorph (spinCCocycle c) a.proj :=
  totalHomeomorph_proj (spinCCocycle c) a

example (p : (spinCCocycle c).determinantCore.TotalSpace) :
    totalHomeomorph (spinCCocycle c) ((totalHomeomorph (spinCCocycle c)).symm p) = p :=
  (totalHomeomorph (spinCCocycle c)).apply_symm_apply p

example (q : QuotientBase (X := (circleCore (spinCCocycle c)).TotalSpace))
    (a : Line (-1) q) : fiberEquiv (spinCCocycle c) q a ≠ 0 ↔ a ≠ 0 :=
  fiberEquiv_ne_zero_iff (spinCCocycle c) q a

example [CompactSpace M] :
    CompactSpace (QuotientBase (X := (circleCore (spinCCocycle c)).TotalSpace)) :=
  inferInstance
