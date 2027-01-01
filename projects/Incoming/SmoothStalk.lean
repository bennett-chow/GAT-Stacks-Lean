/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted specialization of smoothness to a local algebra.
The scalar factorization follows essentially_finite_stalk in CanonicalOrder.
-/
import CanonicalOrder
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Smoothness with respect to the prescribed complex scalars -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace MMPCheck.Projective

/-- Pass through the stalk of the base at its unique point. This gives
the same complex algebra as the germ of the constant global sections. -/
theorem smooth_stalk {M : Scheme.{0}} (s : M ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.Smooth s] (x : M) :
    letI : Algebra ℂ (M.presheaf.stalk x) :=
      ((M.presheaf.germ ⊤ x (by simp)).hom.comp (baseSection s)).toAlgebra
    Algebra.FormallySmooth ℂ (M.presheaf.stalk x) ∧
      Algebra.EssFiniteType ℂ (M.presheaf.stalk x) := by
  let R := CommRingCat.of ℂ
  let u := ((Spec R).presheaf.germ ⊤ (s x) trivial).hom.comp (Scheme.ΓSpecIso R).inv.hom
  have h : (M.presheaf.germ ⊤ x (by simp)).hom.comp (baseSection s) =
      (s.stalkMap x).hom.comp u := by
    apply RingHom.ext
    intro z
    exact (s.germ_stalkMap_apply ⊤ x trivial ((Scheme.ΓSpecIso R).inv z)).symm
  have hu : Function.Surjective u := by
    have he : s x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    unfold u
    rw [he]
    intro y
    refine ⟨(stalkClosedPointIso R).hom y, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso R).hom).injective
    change ((Spec R).presheaf.germ ⊤ (IsLocalRing.closedPoint ℂ) trivial ≫
      (stalkClosedPointIso R).hom) ((Scheme.ΓSpecIso R).inv _) = _
    rw [germ_stalkClosedPointIso_hom]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id _
  have hs : (s.stalkMap x).hom.FormallySmooth := by
    rw [← Scheme.Hom.mem_smoothLocus, s.smoothLocus_eq_top]
    exact TopologicalSpace.Opens.mem_top x
  rw [h]
  exact ⟨(RingHom.FormallySmooth.of_bijective (f := u) ⟨u.injective, hu⟩).comp hs,
    (RingHom.FiniteType.of_surjective u hu).essFiniteType.comp
      (LocallyOfFiniteType.stalkMap s x)⟩

end MMPCheck.Projective
end
