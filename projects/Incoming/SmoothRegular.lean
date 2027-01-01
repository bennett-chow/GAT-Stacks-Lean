/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of regular stalks on the resolution.
-/
import SmoothDimension
import SmoothStalk
import RationalRank
import ResolutionDimension

/-! # Regularity of closed stalks from smoothness over the complex numbers -/

open AlgebraicGeometry CategoryTheory IsLocalRing DifferentialGeometry.PDE.RicciFlow
open private height_dimension from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
namespace MMPCheck.Projective

/-- Smoothness bounds the cotangent dimension by the rank of the rational
differentials. At closed points the height theorem gives equality. -/
theorem smooth_closed_regular {M : Scheme.{0}} [IsIntegral M]
    (s : M ⟶ Spec (CommRingCat.of ℂ)) [AlgebraicGeometry.Smooth s]
    (x : M) (hx : IsClosed {x}) : IsRegularLocalRing (M.presheaf.stalk x) := by
  have := LocallyOfFiniteType.isLocallyNoetherian s
  let : Algebra ℂ (M.presheaf.stalk x) :=
    ((M.presheaf.germ ⊤ x (by simp)).hom.comp (baseSection s)).toAlgebra
  let : Algebra ℂ M.functionField :=
    ((M.presheaf.germ ⊤ (genericPoint M) (by simp)).hom.comp (baseSection s)).toAlgebra
  have : IsScalarTower ℂ (M.presheaf.stalk x) M.functionField := by
    have : Nonempty (⊤ : M.Opens) := ⟨⟨x, by simp⟩⟩
    apply IsScalarTower.of_algebraMap_eq
    intro z
    exact (M.algebraMap_germ_eq_germToFunctionField
      (show x ∈ (⊤ : M.Opens) by simp) (baseSection s z)).symm
  obtain ⟨hs, hf⟩ := smooth_stalk s x
  obtain ⟨n, hn⟩ := finite_height_of_finite_type s
  have hr := (rational_rank s n (height_dimension s n hn)).2
  have he := (native_disc_marking_pointheight s n hn).1 x hx
  have hle := smooth_dimension (M.presheaf.stalk x) M.functionField
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, he]
  exact_mod_cast hle.trans_eq hr

end MMPCheck.Projective
