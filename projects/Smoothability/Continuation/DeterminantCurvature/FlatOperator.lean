import Continuation.DeterminantCurvature.CurvatureVanishing

/-! # Vanishing of the full actual determinant curvature endomorphism -/

noncomputable section
open Bundle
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

omit [T2Space M] [BoundarylessManifold I M] in
/-- Every constant scalar section is parallel in the genuine determinant trivialization. -/
theorem determinant_constant_parallel (z : ℂ) (x : M) :
    (spinCConnectionForms c).determinantCovariantDerivative (fun _ => z) x = 0 := by
  ext X
  have h := determinantCovariantDerivative_eq c (fun _ => z) x X
  change (id (α := ℂ) ((spinCConnectionForms c).determinantCovariantDerivative
    (fun _ => z) x X)) = 0
  simpa only [id_eq, mvfderiv_const, zero_apply] using h

/-- The full original curvature tensor is zero, on every actual determinant fiber. -/
theorem determinantCurvature_eq_zero (x : M) :
    let := determinantCovariantDerivative_contMDiff c
    riemannOp (spinCConnectionForms c).determinantCovariantDerivative x = 0 := by
  let := determinantCovariantDerivative_contMDiff c
  ext X Y z
  exact riemannOp_apply_eq_zero_of_parallel _
    ((determinantSection_contMDiff_iff c (fun _ => (show ℂ from z))).mpr contMDiff_const)
    (determinant_constant_parallel c (show ℂ from z)) x X Y

end Smoothability.SpinSpinCCompatibility
