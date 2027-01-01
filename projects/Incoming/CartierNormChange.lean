/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted computation of the norm in two Cartier frames.
-/
import CartierFiber

/-! # Evaluating a change of generator in a single fiber -/

noncomputable section
open AlgebraicGeometry CategoryTheory TensorProduct DifferentialGeometry.PDE.RicciFlow
namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

/-- Positivity in any frame follows from the basis of the complex fiber. -/
theorem cartier_norm_pos [CompactSpace X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : X → ℤ) (q : Sℂ ⟶ X) (d : X.functionField)
    (hd : LocalEquation v (q (IsLocalRing.closedPoint ℂ)) d)
    (h : CartierNorm v q) : 0 < cartierNormValue h d := by
  let x := q (IsLocalRing.closedPoint ℂ)
  let : Algebra (X.presheaf.stalk x) ℂ := (nativeDiscPointEvaluation q).toAlgebra
  obtain ⟨b, hb⟩ := cartier_norm_basis hn v q d hd
  rw [hb h]
  exact (line_norm_in_basis h b).1

/-- The unit changes the frame in the fractional ideal. Its value at
the given point changes the frame in the fiber. -/
theorem cartier_norm_change [CompactSpace X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : X → ℤ) (q : Sℂ ⟶ X) (d d' : X.functionField) (h : CartierNorm v q) :
    let x := q (IsLocalRing.closedPoint ℂ)
    LocalEquation v x d → LocalEquation v x d' →
    ∀ a : X.presheaf.stalk x, d = algebraMap (X.presheaf.stalk x) X.functionField a * d' →
    cartierNormValue h d' = ‖nativeDiscPointEvaluation q a‖ ^ 2 * cartierNormValue h d := by
  intro x hd hd' a ha
  let : Algebra (X.presheaf.stalk x) ℂ := (nativeDiscPointEvaluation q).toAlgebra
  have hm : d⁻¹ ∈ cartierStalk v x := by
    rw [cartier_stalk_eq hn v x d hd]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hm' : d'⁻¹ ∈ cartierStalk v x := by
    rw [cartier_stalk_eq hn v x d' hd']
    exact Submodule.subset_span (Set.mem_singleton _)
  let f : cartierStalk v x := ⟨d⁻¹, hm⟩
  let g : cartierStalk v x := ⟨d'⁻¹, hm'⟩
  have he : g = a • f := stalk_basis_change hd.1 hd'.1 rfl rfl a ha
  unfold cartierNormValue
  dsimp only
  rw [dite_eq_left hm', dite_eq_left hm]
  change h.val ((1 : ℂ) ⊗ₜ[X.presheaf.stalk x] g) =
    ‖nativeDiscPointEvaluation q a‖ ^ 2 * h.val ((1 : ℂ) ⊗ₜ[X.presheaf.stalk x] f)
  rw [he, fiber_smul]
  exact h.property.2 (nativeDiscPointEvaluation q a) _

end MMPCheck.Projective
end
