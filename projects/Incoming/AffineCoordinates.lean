/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted audit of the affine charts in the Chow–Lu incoming proof.
-/
import AffinePointAnalyticTopology
import Mathlib.RingTheory.Polynomial.Basic

/-! # A presentation using the specified generators, with its closed coordinate map -/

open AlgebraicGeometry.AffineComplexCoordinates Topology MvPolynomial

namespace MMPCheck.Projective

variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}

/-- On the affine topology defined by a presentation, evaluation on the
given generators is a closed embedding into the whole coordinate space. -/
theorem affine_coordinates {r : ℕ}
    (P : Algebra.Presentation ℂ A (Fin n) (Fin r)) :
    letI := affineTopology P
    IsClosedEmbedding (fun a : Point A => fun i => pointAlgEquiv A a (P.val i)) := by
  let := affineTopology P
  let := coordinateTopology P.relation
  have hclosed : IsClosed {z : Fin n → ℂ | ∀ j, aeval z (P.relation j) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq
      (MvPolynomial.continuous_eval (P.relation j)) (continuous_const (y := (0 : ℂ)))
  have hsub : IsClosedEmbedding (Subtype.val : ZeroLocus P.relation → Fin n → ℂ) :=
    hclosed.isClosedEmbedding_subtypeVal
  have he : (fun a : Point A => fun i => pointAlgEquiv A a (P.val i)) =
      Subtype.val ∘ (affineHomeomorph P) := by
    funext a i
    exact (presentation_coordinate P a i).symm
  rw [he]
  exact hsub.comp (affineHomeomorph P).isClosedEmbedding

/-- Apply this to the images of the n+1 normalized coordinates in a quotient
chart. The relation ideal may include the equation fixing a coordinate to one. -/
theorem present_coordinates (z : Fin n → A)
    (hz : Function.Surjective (aeval (R := ℂ) z)) :
    ∃ (r : ℕ) (P : Algebra.Presentation ℂ A (Fin n) (Fin r)),
      P.val = z ∧
      letI := affineTopology P
      IsClosedEmbedding (fun a : Point A => fun i => pointAlgEquiv A a (z i)) := by
  let π := aeval (R := ℂ) z
  have hfg : (RingHom.ker π).FG := IsNoetherian.noetherian _
  obtain ⟨r, F, hF⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  let P := presentationOfSurjection π F hz hF
  have he : P.val = z := by
    funext i
    change aeval (R := ℂ) z (X i) = z i
    rw [aeval_X]
  refine ⟨r, P, he, ?_⟩
  have h := affine_coordinates P
  rw [he] at h
  exact h

end MMPCheck.Projective
