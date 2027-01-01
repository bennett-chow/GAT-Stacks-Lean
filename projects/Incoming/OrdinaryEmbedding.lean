/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted assembly of the projective point step in the Chow–Lu proof.
-/
import ProjectiveAtlas
import ProjectiveGluing

/-! # Closed projective embedding on the original over-base point subtype -/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The topology, the point carrier, the projective map and the homogeneous
prime are fixed before choosing a projective representative. -/
theorem ordinary_compact_embedding {M : Scheme.{0}} (s : M ⟶ Spec (CommRingCat.of ℂ))
    (n : ℕ) (j : M ⟶ Proj (grading n)) [IsClosedImmersion j]
    (hj : j ≫ projectiveBase n = s) :
    letI := ordinaryTopology s
    CompactSpace (OverPoint s) ∧
      ∃ e : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ), IsClosedEmbedding e ∧
        ∀ (y : OverPoint s) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
          (g ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
            eval (e y).rep g = 0) := by
  let := ordinaryTopology s
  let P := fun y : OverPoint s =>
    (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal.toIdeal
  have hc (y : OverPoint s) : ∃ b, X b ∉ P y := by
    change ∃ b : Fin (n + 1), j (y.val (IsLocalRing.closedPoint ℂ)) ∈
      Proj.basicOpen (grading n) (X b)
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [Proj.iSup_basicOpen_eq_top' (grading n) X
      (fun i => ⟨1, isHomogeneous_X ℂ i⟩) (variables_generate n)]
    exact trivial
  obtain ⟨e, he, ht⟩ := glue_projective_lines P hc (ordinary_ratio_charts s j hj)
  let := compact_complex_lines n
  exact ⟨he.compactSpace, e, he, ht⟩

end MMPCheck.Projective
end
