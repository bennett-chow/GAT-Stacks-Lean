/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted specialization to the fiber of the Cartier line.
-/
import CartierGenerator
import FiberGenerator
import LineNorm

/-! # Squared lengths in the complex fiber of the Cartier line

Use the stalk map of the complex point itself as the scalar map.
There is no regularity assumption on its image in X.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory TensorProduct DifferentialGeometry.PDE.RicciFlow
namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

/-- At a complex point q the line is the base change of the fractional
ideal at x along q. For a locally principal divisor this is a complex
vector space of dimension one. -/
def CartierNorm (v : X → ℤ) (q : Sℂ ⟶ X) : Type :=
  let x := q (IsLocalRing.closedPoint ℂ)
  letI : Algebra (X.presheaf.stalk x) ℂ := (nativeDiscPointEvaluation q).toAlgebra
  LineNorm (ℂ ⊗[X.presheaf.stalk x] (cartierStalk v x))

/-- The squared length of the image of 1/d, extended by zero when it
does not belong to the stalk. Only frame values are used. -/
def cartierNormValue {v : X → ℤ} {q : Sℂ ⟶ X} (h : CartierNorm v q)
    (d : X.functionField) : ℝ := by
  classical
  let x := q (IsLocalRing.closedPoint ℂ)
  letI : Algebra (X.presheaf.stalk x) ℂ := (nativeDiscPointEvaluation q).toAlgebra
  exact if hd : d⁻¹ ∈ cartierStalk v x then
    h.val ((1 : ℂ) ⊗ₜ[X.presheaf.stalk x] (⟨d⁻¹, hd⟩ : cartierStalk v x)) else 0

/-- The image of the inverse local equation generates the fiber. -/
theorem cartier_norm_basis [CompactSpace X] (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : X → ℤ) (q : Sℂ ⟶ X) (d : X.functionField) :
    let x := q (IsLocalRing.closedPoint ℂ)
    letI : Algebra (X.presheaf.stalk x) ℂ := (nativeDiscPointEvaluation q).toAlgebra
    LocalEquation v x d →
    ∃ b : ℂ ≃ₗ[ℂ] (ℂ ⊗[X.presheaf.stalk x] (cartierStalk v x)),
      ∀ h : CartierNorm v q, cartierNormValue h d = h.val (b 1) := by
  intro x hd
  let : Algebra (X.presheaf.stalk x) ℂ := (nativeDiscPointEvaluation q).toAlgebra
  obtain ⟨e, he⟩ := stalk_basis hn v x d hd
  obtain ⟨b, hb⟩ := fiber_generator e
  refine ⟨b, ?_⟩
  intro h
  have hm : d⁻¹ ∈ cartierStalk v x := he ▸ (e 1).property
  have hgen : (⟨d⁻¹, hm⟩ : cartierStalk v x) = e 1 := Subtype.ext he.symm
  unfold cartierNormValue
  dsimp only
  rw [dite_eq_left hm, hb, hgen]

/-- Every positive squared length of a generator determines a unique
Hermitian squared norm on the actual fiber. -/
theorem cartier_norm_of_weight [CompactSpace X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : X → ℤ) (q : Sℂ ⟶ X) (d : X.functionField)
    (hd : LocalEquation v (q (IsLocalRing.closedPoint ℂ)) d)
    (H : ℝ) (hH : 0 < H) :
    ∃! h : CartierNorm v q, cartierNormValue h d = H := by
  let x := q (IsLocalRing.closedPoint ℂ)
  let : Algebra (X.presheaf.stalk x) ℂ := (nativeDiscPointEvaluation q).toAlgebra
  obtain ⟨b, hb⟩ := cartier_norm_basis hn v q d hd
  simp only [hb]
  exact line_norm_of_weight b H hH

end MMPCheck.Projective
end
