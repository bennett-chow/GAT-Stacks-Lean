/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted specialization of Peng Lu's complex-point surjectivity argument.
-/
import AmbientAtlasMorphism
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgrading
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPoints

/-! # The outgoing marking on ordinary complex points

Use the given projective embeddings for continuity and properness. The
surjectivity argument for a composite applies to the outgoing morphism
followed by the identity on the common target.
-/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- The point map used to mark the proper outgoing completions is continuous
and onto. A nonempty isomorphism open suffices, including for the identity. -/
theorem outgoing_morph {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) (s : Y ⟶ Sℂ) {m n : ℕ}
    (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ projectiveBase m = π ≫ s) (hj : j ≫ projectiveBase n = s)
    (ho : ∃ U : Y.Opens, Nonempty U ∧ IsIso (π ∣_ U)) :
    letI := ordinaryTopology (π ≫ s)
    letI := ordinaryTopology s
    Continuous (complexPointMap (π ≫ s) s π rfl) ∧
      Function.Surjective (complexPointMap (π ≫ s) s π rfl) := by
  let := ordinaryTopology (π ≫ s)
  let := ordinaryTopology s
  refine ⟨ordinary_projective_morphism (π ≫ s) s π rfl i j hi hj, ?_⟩
  obtain ⟨U, hU, hπ⟩ := ho
  have : IsProper (projectiveBase m) := (native_disc_marking_pointgrading m).2.2.2.2.1
  have : IsProper (projectiveBase n) := (native_disc_marking_pointgrading n).2.2.2.2.1
  have : IsProper s := by rw [← hj]; infer_instance
  have : IsProper ((π ≫ 𝟙 Y) ≫ s) := by rw [Category.comp_id, ← hi]; infer_instance
  have hY : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, by simp⟩⟩
  let R := fun f : X ⟶ Y => Function.Surjective (complexPointMap (f ≫ s) s f rfl)
  change R π
  suffices h : R (π ≫ 𝟙 Y) by rwa [Category.comp_id] at h
  exact (native_disc_marking_points π (𝟙 Y) U ⊤ hU hπ hY inferInstance
    (fun x : OverPoint ((π ≫ 𝟙 Y) ≫ s) => x.val (IsLocalRing.closedPoint ℂ)) s
    (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)).1

end MMPCheck.Projective
