/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import AmbientAtlasGerms
import OrdinaryEmbedding

/-! # The projective charts of the over-base complex points -/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open private normalize_cont normalized_embedding from ProjectiveGluing

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A closed immersion determines the projective chart topology on the
original arrows over the base. The denominator is chosen once, independently
of the potential, and is extended to the other arrows. -/
theorem ordinary_atlas_base {M : Scheme.{0}} (s : M ⟶ S)
    (n : ℕ) (j : M ⟶ Proj (grading n)) [IsClosedImmersion j]
    (hj : j ≫ projectiveBase n = s) :
    letI := ordinaryTopology s
    ∃ (e : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
      (a : (S ⟶ M) → Fin (n + 1)), IsClosedEmbedding e ∧
      (∀ (y : OverPoint s) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
        (g ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          eval (e y).rep g = 0)) ∧ RatioPatches (fun y => (e y).rep) ∧
      ∀ y, (e y).rep (a y.val) ≠ 0 := by
  let := ordinaryTopology s
  obtain ⟨-, e, he, hl⟩ := ordinary_compact_embedding s n j hj
  have hex (u : S ⟶ M) : ∃ b, ∀ h : u ≫ s = 𝟙 _, (e ⟨u, h⟩).rep b ≠ 0 := by
    by_cases h : u ≫ s = 𝟙 _
    · obtain ⟨b, hb⟩ := Function.ne_iff.mp (e ⟨u, h⟩).rep_nonzero
      exact ⟨b, fun _ => hb⟩
    exact ⟨0, fun hu => (h hu).elim⟩
  choose a ha using hex
  refine ⟨e, a, he, hl, ?_, fun y => ha y.val y.property⟩
  intro b
  refine ⟨(normalize_cont b).1.preimage he.continuous, ?_⟩
  exact normalized_embedding
    (fun t : {y // (e y).rep b ≠ 0} => e t.val) (he.isEmbedding.comp .subtypeVal)
    b (fun t => t.property)

end MMPCheck.Projective
end
