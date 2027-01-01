/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InvariantTangent
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Actual invariant fields in global smooth coordinates

An actual coordinate diffeomorphism transports left-invariant fields to a
smooth family of linear maps. Compact coordinate balls bound that family and
its actual derivative before any coefficient form is chosen.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped Manifold ContDiff NNReal
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The actual differential of the inverse coordinate map applied to the actual
left-invariant frame, in the original model and coordinate norms. -/
def coordinateInvariantFrame (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (z : Q) : E →L[ℝ] Q :=
  (show E →L[ℝ] Q from mfderiv I 𝓘(ℝ, Q) c.symm (c z)).comp
    (show E →L[ℝ] E from (leftTranslateTangentEquiv (I := I) (c z)).toContinuousLinearMap)

@[simp] theorem coordinateInvariantFrame_apply (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G)
    (z : Q) (v : E) : coordinateInvariantFrame c z v =
      mfderiv I 𝓘(ℝ, Q) c.symm (c z)
        (mulInvariantVectorField (I := I) (show GroupLieAlgebra I G from v) (c z)) := rfl

/-- Coordinate velocities really push forward to the prescribed invariant field. -/
theorem mfderiv_coordinateInvariantFrame (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (z : Q) (v : E) :
    mfderiv 𝓘(ℝ, Q) I c z (coordinateInvariantFrame c z v) =
      mulInvariantVectorField (I := I) (show GroupLieAlgebra I G from v) (c z) := by
  have hc := mfderiv_comp (I' := 𝓘(ℝ, Q)) (c z)
    (c.contMDiff.mdifferentiableAt (by simp)) (c.symm.contMDiff.mdifferentiableAt (by simp))
  have he : (c ∘ c.symm : G → G) = id := funext c.apply_symm_apply
  rw [he, mfderiv_id, c.symm_apply_apply] at hc
  exact (congrArg (fun A => A
    (mulInvariantVectorField (I := I) (show GroupLieAlgebra I G from v) (c z))) hc).symm

/-- Smoothness of the actual coordinate invariant field on each fixed vector. -/
theorem contDiff_coordinateInvariantFrame_apply
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (v : E) :
    ContDiff ℝ ∞ (fun z => coordinateInvariantFrame c z v) := by
  have hV := (contMDiff_mulInvariantVectorField_smooth
    (I := I) (show GroupLieAlgebra I G from v)).comp c.contMDiff
  have hd := (c.symm.contMDiff.contMDiff_tangentMap (show ∞ + 1 ≤ ∞ by simp)).comp hV
  have hsection : ContMDiff 𝓘(ℝ, Q) (𝓘(ℝ, Q)).tangent ∞
      (fun z => (⟨z, coordinateInvariantFrame c z v⟩ : TangentBundle 𝓘(ℝ, Q) Q)) := by
    convert hd using 1
    funext z
    dsimp only [Function.comp_apply, tangentMap]
    apply Bundle.TotalSpace.ext (c.symm_apply_apply z).symm
    rfl
  exact contMDiff_vectorSpace_iff_contDiff.mp hsection

variable [FiniteDimensional ℝ E]

/-- The entire family of actual coordinate frame operators is smooth. -/
theorem contDiff_coordinateInvariantFrame (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) :
    ContDiff ℝ ∞ (coordinateInvariantFrame c) :=
  contDiff_clm_apply_iff.mpr (contDiff_coordinateInvariantFrame_apply c)

variable [FiniteDimensional ℝ Q]

/-- Compact coordinate balls bound the actual frame and its derivative, with
constants chosen before any coefficient form or approximating family. -/
theorem exists_coordinateInvariantFrame_bounds
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (z₀ : Q) (R : ℝ) :
    ∃ C D : ℝ≥0, (∀ z ∈ closedBall z₀ R, ‖coordinateInvariantFrame c z‖ ≤ C) ∧
      (∀ z ∈ closedBall z₀ R, ‖fderiv ℝ (coordinateInvariantFrame c) z‖ ≤ D) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
    (contDiff_coordinateInvariantFrame c).continuous.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
    ((contDiff_coordinateInvariantFrame c).continuous_fderiv (by simp)).continuousOn
  exact ⟨⟨max C 0, le_max_right _ _⟩, ⟨max D 0, le_max_right _ _⟩,
    fun z hz => (hC z hz).trans (le_max_left _ _),
    fun z hz => (hD z hz).trans (le_max_left _ _)⟩

end LieGroup
