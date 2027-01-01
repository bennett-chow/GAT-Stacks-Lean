/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted audit consumer for the exact incoming #2176 interface.
-/
import OrdinaryEmbedding
import CompactInput

/-! # Instantiate the original compact linear point hypothesis -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ProjectiveComplexPoints
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The proposed structure map uses literally the constants from the
incoming scheme embedding. -/
theorem projective_base_eq (n : ℕ) :
    projectiveBase n =
      Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)) :=
  rfl

/-- Use #2176's own definition on the ordinary topology. No chart or
topology premise is supplied by the caller. -/
theorem ordinary_compact_lines : nativeDiscPointCompactLines (@ordinaryTopology) := by
  intro M _ s n j _ hj
  have hs : j ≫ projectiveBase n = s := by rw [projective_base_eq]; exact hj
  let := ordinaryTopology s
  obtain ⟨hc, e, he, ht⟩ := ordinary_compact_embedding s n j hs
  exact ⟨hc, e, he.isEmbedding, ht⟩

end MMPCheck.Projective
