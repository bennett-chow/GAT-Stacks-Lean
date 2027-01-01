/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InverseDifferential

/-! # The actual differential of inversion at the identity -/

noncomputable section
open Manifold
open scoped ContDiff Manifold
namespace LieGroup
variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Inversion has the negative identity as its actual differential at the
identity, in the existing tangent model. -/
theorem mfderiv_inv_one :
    mfderiv I I (fun g : G => g⁻¹) 1 = -ContinuousLinearMap.id ℝ (GroupLieAlgebra I G) := by
  have hl : leftTranslateTangentEquiv (I := I) (1 : G) =
      ContinuousLinearEquiv.refl ℝ (GroupLieAlgebra I G) := by
    ext v
    exact mulInvariantVectorField_one v
  have h := leftTrivializedDifferential_inv (I := I) (J := I)
    (f := id) (x := (1 : G)) mdifferentiableAt_id
  simp only [leftTrivializedDifferential, id_eq] at h
  rw [inv_one, hl, adjointContinuous_one, mfderiv_id] at h
  change (ContinuousLinearMap.id ℝ _).comp (mfderiv I I (fun g : G => g⁻¹) 1) =
    -((ContinuousLinearMap.id ℝ _).comp
      ((ContinuousLinearMap.id ℝ _).comp (ContinuousLinearMap.id ℝ _))) at h
  simpa only [ContinuousLinearMap.id_comp] using h

end LieGroup
