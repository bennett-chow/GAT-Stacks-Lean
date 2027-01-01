/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantLowerOrder
import RicciFlow.Geometry.Hodge.RicciCoefficient

/-!
# The one-form Hodge operator on a fixed Sobolev scale

The actual Ricci action supplies a bounded zero-order potential. Subtracting
it from the connection correction produces the lower-order part of the Hodge
operator. The smooth-core identity below uses the exterior definition of the
Hodge Laplacian, not a separately assumed Weitzenböck identity.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2 DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Hodge
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The lower-order part of the one-form Hodge Laplacian, with the negative
Ricci potential and the entire first-order connection correction. -/
def hodgeOneFormLowerOrderHs (g0 g1 : SmoothRiemannianMetric I M) (n : ℕ) :
    TensorHs g0 0 1 ((n : ℝ) + 1) →L[ℝ] TensorHs g0 0 1 (n : ℝ) :=
  covariantLowerOrderHs g0 g1 1 n -
    (appHs g0 1 1 n (ricciCovectorCoefficient g0 g1)).comp
      (tensorHsInclusion (by linarith : (n : ℝ) ≤ (n : ℝ) + 1))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The constructed zero-order coefficient acts as the actual smooth Ricci
covector field under the canonical compact tensor representation. -/
theorem ricciCovectorCoefficient_apply_compactCovariantTensor
    (g0 g1 : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 1) :
    operatorFieldApply g0 1 1 (ricciCovectorCoefficient g0 g1)
      (compactCovariantTensor g0 A) =
        compactCovariantTensor g0 (ricciCovectorField g1 A) := by
  apply smoothCcTensor_ext_of_unitModel g0
  intro x
  change Tensor0SSpace.toModel
    ((ricciCovectorCoefficient g0 g1).toSection x
      ((compactCovariantTensor g0 A).toSection x (unitZeroSec (I := I) x))) =
    Tensor0SSpace.toModel
      ((compactCovariantTensor g0 (ricciCovectorField g1 A)).toSection x
        (unitZeroSec (I := I) x))
  rw [compactCovariantTensor_apply_unit, compactCovariantTensor_apply_unit,
    ricciCovectorField_apply]
  rfl

/-- The constructed Sobolev principal and lower-order operators recover the
actual exterior Hodge Laplacian on every smooth one-form. -/
theorem hodgeLaplacianOne_sobolev_decomposition
    (g0 g1 : SmoothRiemannianMetric I M) (n : ℕ)
    (alpha : DifferentialForm I M 1) :
    let A : Tensor0SField (I := I) (M := M) ∞ 1 := AlternatingSection.toMultilinearSection
      (F := E) (E := (TangentSpace I : M → Type _)) alpha
    covariantPrincipalPartHs g0 g1 1 n
        (ccTensorToHs g0 1 ((n : ℝ) + 2) (compactCovariantTensor g0 A)) +
      hodgeOneFormLowerOrderHs g0 g1 n
        (ccTensorToHs g0 1 ((n : ℝ) + 1) (compactCovariantTensor g0 A)) =
      ccTensorToHs g0 1 (n : ℝ) (compactCovariantTensor g0
        (AlternatingSection.toMultilinearSection
          (F := E) (E := (TangentSpace I : M → Type _)) (hodgeLaplacianOne g1 alpha))) := by
  intro A
  rw [hodgeOneFormLowerOrderHs, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    tensorHsInclusion_ccTensorToHs, appHs_apply_ccTensorToHs,
    ricciCovectorCoefficient_apply_compactCovariantTensor, ← add_sub_assoc,
    roughLaplacian_sobolev_decomposition,
    hodgeLaplacianOne_tensor_eq_rough_sub_ricciCovectorField]
  change ccToHsLin g0 1 (n : ℝ) _ - ccToHsLin g0 1 (n : ℝ) _ =
    ccToHsLin g0 1 (n : ℝ) _
  rw [← map_sub]
  congr 1
  apply smoothCcTensor_ext_of_unitModel g0
  intro x
  rw [unitModel_sub]
  change Tensor0SSpace.toModel
      ((compactCovariantTensor g0 (roughLap0SField g1 A)).toSection x
        (unitZeroSec (I := I) x)) -
    Tensor0SSpace.toModel
      ((compactCovariantTensor g0 (ricciCovectorField g1 A)).toSection x
        (unitZeroSec (I := I) x)) =
    Tensor0SSpace.toModel
      ((compactCovariantTensor g0 (roughLap0SField g1 A - ricciCovectorField g1 A)).toSection x
        (unitZeroSec (I := I) x))
  simp only [compactCovariantTensor_apply_unit, ContMDiffSection.coe_sub, Pi.sub_apply,
    Tensor0SSpace.toModel_sub]

end RicciFlow.Analysis.Sobolev
