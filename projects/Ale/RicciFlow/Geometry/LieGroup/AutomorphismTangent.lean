/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.HomMetric
import DifferentialGeometry.Bundle.VectorField.LieBracket
import Mathlib.RepresentationTheory.Basic

/-! # Differentiating smooth group automorphisms

The identity differential of a smooth group automorphism preserves the actual
tangent Lie bracket. Its invertibility comes from the smooth inverse, rather
than from an assumed Lie-algebra action.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

private def mulEquivDiffeomorph (e : G ≃* G)
    (he : ContMDiff I I ∞ e) (hi : ContMDiff I I ∞ e.symm) : G ≃ₘ⟮I, I⟯ G where
  toEquiv := e.toEquiv
  contMDiff_toFun := he
  contMDiff_invFun := hi

/-- The derivative of an actual smooth group automorphism preserves the
canonical tangent Lie bracket. -/
theorem homTangentMap_mulEquiv_map_lie (e : G ≃* G)
    (he : ContMDiff I I ∞ e) (hi : ContMDiff I I ∞ e.symm)
    (x y : GroupLieAlgebra I G) :
    homTangentMap (I := I) (I' := I) e.toMonoidHom ⁅x, y⁆ =
      ⁅homTangentMap (I := I) (I' := I) e.toMonoidHom x,
        homTangentMap (I := I) (I' := I) e.toMonoidHom y⁆ := by
  let Φ := mulEquivDiffeomorph e he hi
  have hpf (v : GroupLieAlgebra I G) :
      Diffeomorph.pushforward Φ (mulInvariantVectorField v) =
        mulInvariantVectorField (homTangentMap (I := I) (I' := I) e.toMonoidHom v) := by
    funext g
    obtain ⟨p, rfl⟩ := Φ.surjective g
    change Diffeomorph.pushforward Φ (mulInvariantVectorField v) (Φ p) =
      mulInvariantVectorField (homTangentMap (I := I) (I' := I) e.toMonoidHom v) (Φ p)
    rw [Diffeomorph.pushforward_image]
    exact mfderiv_hom_mulInvariantVectorField e.toMonoidHom he p v
  have hbr := Diffeomorph.pushforward_mlieBracket Φ
    (mulInvariantVectorField x) (mulInvariantVectorField y) 1
    ((contMDiff_mulInvariantVectorField_smooth x).mdifferentiableAt (by simp))
    ((contMDiff_mulInvariantVectorField_smooth y).mdifferentiableAt (by simp))
  have hb (u v : GroupLieAlgebra I G) :
      VectorField.mlieBracket I (mulInvariantVectorField u) (mulInvariantVectorField v) =
        mulInvariantVectorField ⁅u, v⁆ := (mulInvariantVector_mlieBracket u v).symm
  rw [hpf, hpf, hb, hb, hpf] at hbr
  simpa only [mulInvariantVectorField_one] using hbr.symm

variable {Γ : Type*} [Group Γ]

/-- Differentiating an actual smooth action by group automorphisms gives a
representation on the tangent Lie algebra. The group action is not assumed on
the Lie algebra; its laws are obtained from the chain rule. -/
def mulAutTangentRepresentation (ρ : Γ →* MulAut G)
    (hρ : ∀ a, ContMDiff I I ∞ (ρ a)) : Representation ℝ Γ (GroupLieAlgebra I G) where
  toFun a := (homTangentMap (I := I) (I' := I) (ρ a).toMonoidHom).toLinearMap
  map_one' := by
    rw [map_one]
    change (homTangentMap (I := I) (I' := I) (MonoidHom.id G)).toLinearMap = 1
    rw [homTangentMap_id]
    rfl
  map_mul' a b := by
    have he : (ρ (a * b)).toMonoidHom = (ρ a).toMonoidHom.comp (ρ b).toMonoidHom := by
      ext g
      exact congrArg (fun u : MulAut G => u g) (ρ.map_mul a b)
    rw [he, homTangentMap_comp _ _ (hρ b) (hρ a)]
    rfl

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
@[simp]
theorem mulAutTangentRepresentation_apply (ρ : Γ →* MulAut G)
    (hρ : ∀ a, ContMDiff I I ∞ (ρ a)) (a : Γ) (v : GroupLieAlgebra I G) :
    mulAutTangentRepresentation ρ hρ a v =
      homTangentMap (I := I) (I' := I) (ρ a).toMonoidHom v := rfl

/-- The differentiated action preserves the actual tangent Lie bracket. -/
theorem mulAutTangentRepresentation_map_lie (ρ : Γ →* MulAut G)
    (hρ : ∀ a, ContMDiff I I ∞ (ρ a)) (a : Γ) (v w : GroupLieAlgebra I G) :
    mulAutTangentRepresentation ρ hρ a ⁅v, w⁆ =
      ⁅mulAutTangentRepresentation ρ hρ a v, mulAutTangentRepresentation ρ hρ a w⁆ := by
  apply homTangentMap_mulEquiv_map_lie (ρ a) (hρ a)
  change ContMDiff I I ∞ ((ρ a)⁻¹ : MulAut G)
  simpa only [map_inv] using hρ a⁻¹

end LieGroup
