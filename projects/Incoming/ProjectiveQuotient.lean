/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted specialization of the affine quotient square for the Chow–Lu proof.
-/
import AffinePullback
import RatioGeneration
import ProjectiveComplexPoints

/-! # The standard projective charts of a given closed immersion over ℂ -/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.ProjectiveComplexPoints

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra ratioAlgebra
local notation "S" => Spec (CommRingCat.of ℂ)

variable {n : ℕ} {M : Scheme.{0}}

/-- The variable as a member of the specified degree-one submodule. -/
theorem variable_degree (b : Fin (n + 1)) : X b ∈ grading n 1 :=
  isHomogeneous_X ℂ b

/-- On the proposed projective scheme use the original affine immersion. -/
abbrev standardOpen (b : Fin (n + 1)) :
    Spec (CommRingCat.of (RatioRing b)) ⟶ Proj (grading n) :=
  Proj.awayι (grading n) (X b) (variable_degree b) Nat.one_pos

/-- The proposed structure morphism restricts to the scalar map used by
quotient_ratio_surjective. This checks the direction of both spectrum maps. -/
theorem standardOpen_over (b : Fin (n + 1)) :
    standardOpen b ≫ projectiveBase n = Spec.algebraMap ℂ (RatioRing b) := by
  let C₀ := CommRingCat.ofHom (degreeZeroConstants n)
  let l := CommRingCat.ofHom (algebraMap (grading n 0) (RatioRing b))
  exact (Proj.awayι_toSpecZero_assoc (grading n) (X b) (variable_degree b) Nat.one_pos
    (Spec.map C₀)).trans (Spec.map_comp C₀ l).symm

/-- The square and scheme-point range are retained for subsequent tests.
The equation over the specified base supplies the affine point inclusion. -/
theorem projective_quotient_chart (s : M ⟶ S) (j : M ⟶ Proj (grading n))
    [IsClosedImmersion j] (hj : j ≫ projectiveBase n = s) (b : Fin (n + 1)) :
    ∃ (I : Ideal (RatioRing b)) (k : Spec (CommRingCat.of (RatioRing b ⧸ I)) ⟶ M),
      IsOpenImmersion k ∧ Set.range k = (j ⁻¹ᵁ Proj.basicOpen (grading n) (X b) : M.Opens) ∧
      k ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ standardOpen b ∧
      k ≫ s = Spec.algebraMap ℂ (RatioRing b ⧸ I) := by
  have : IsOpenImmersion (standardOpen b) :=
    inferInstanceAs (IsOpenImmersion
      (Proj.awayι (grading n) (X b) (variable_degree b) Nat.one_pos))
  obtain ⟨I, k, hk, hr, he⟩ := quotient_chart j (standardOpen b)
  refine ⟨I, k, hk, ?_, he, ?_⟩
  · have hu : (standardOpen b).opensRange = Proj.basicOpen (grading n) (X b) :=
      Proj.opensRange_awayι (grading n) (X b) (variable_degree b) Nat.one_pos
    rw [hr, hu]
  · rw [← hj, ← Category.assoc, he, Category.assoc, standardOpen_over]
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap ℂ (RatioRing b)))
      (CommRingCat.ofHom (Ideal.Quotient.mk I))).symm

/-- The range equality gives a cover of all scheme points, as required
by ordinary_eq_family. No complex points have been selected yet. -/
theorem quotient_charts_cover (j : M ⟶ Proj (grading n))
    (I : ∀ b : Fin (n + 1), Ideal (RatioRing b))
    (k : ∀ b, Spec (CommRingCat.of (RatioRing b ⧸ I b)) ⟶ M)
    (hr : ∀ b, Set.range (k b) = (j ⁻¹ᵁ Proj.basicOpen (grading n) (X b) : M.Opens)) :
    ∀ x : M, ∃ b, x ∈ Set.range (k b) := by
  intro x
  have hc : ∃ b : Fin (n + 1), j x ∈ Proj.basicOpen (grading n) (X b) := by
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [Proj.iSup_basicOpen_eq_top' (grading n) X
      (fun i => ⟨1, isHomogeneous_X ℂ i⟩) (variables_generate n)]
    exact trivial
  obtain ⟨b, hb⟩ := hc
  exact ⟨b, by rw [hr]; exact hb⟩

end MMPCheck.Projective
end
