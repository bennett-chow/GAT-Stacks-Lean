/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdimension

/-! # Canonical germ values for the given resolution points -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

/-- Evaluate by the actual Spec ℂ morphism supplied by the parametrization. -/
def nativeDiscPointEvaluation {M : Scheme.{0}} (f : Spec (CommRingCat.of ℂ) ⟶ M) :
    M.presheaf.stalk (f (IsLocalRing.closedPoint ℂ)) →+* ℂ :=
  (Scheme.stalkClosedPointTo f).hom

/-- The evaluation above the given base fixes complex scalars and is the unique
local map doing so. It is compatible with the germ pullback of every morphism. -/
def nativeDiscMarkingPointevaluationContract : Prop :=
  ∀ {M X : Scheme.{0}} (p : M ⟶ X) (s : X ⟶ Spec (CommRingCat.of ℂ))
    (f : Spec (CommRingCat.of ℂ) ⟶ M), f ≫ p ≫ s = 𝟙 _ →
    let x := f (IsLocalRing.closedPoint ℂ)
    let c := fun a => M.presheaf.germ (p ⁻¹ᵁ ⊤) x (by simp)
      (p.app ⊤ (nativeDiscPointScalars s a))
    IsLocalHom (nativeDiscPointEvaluation f) ∧
    (∀ a, nativeDiscPointEvaluation f (c a) = a) ∧
    (∀ e : M.presheaf.stalk x →+* ℂ, IsLocalHom e → (∀ a, e (c a) = a) →
      e = nativeDiscPointEvaluation f) ∧
    ∀ {Z : Scheme.{0}} (g : M ⟶ Z) (a : Z.presheaf.stalk (g x)),
      nativeDiscPointEvaluation f (g.stalkMap x a) = nativeDiscPointEvaluation (f ≫ g) a

private lemma eval_scalar {M : Scheme.{0}} (s : M ⟶ Spec (CommRingCat.of ℂ))
    (f : Spec (CommRingCat.of ℂ) ⟶ M) (hf : f ≫ s = 𝟙 _) (a : ℂ) :
    nativeDiscPointEvaluation f (M.presheaf.germ ⊤ (f (IsLocalRing.closedPoint ℂ))
      (by simp) (nativeDiscPointScalars s a)) = a := by
  let R := CommRingCat.of ℂ
  let u := (Scheme.ΓSpecIso R).inv a
  have he : f.appTop (s.appTop u) = u := by
    change (f ≫ s).appTop u = u
    rw [hf]
    rfl
  change (stalkClosedPointIso R).hom (f.stalkMap (IsLocalRing.closedPoint ℂ)
    (M.presheaf.germ ⊤ _ (by simp) (s.appTop u))) = a
  refine (congrArg (stalkClosedPointIso R).hom
    (f.germ_stalkMap_apply ⊤ (IsLocalRing.closedPoint ℂ) trivial (s.appTop u))).trans ?_
  change ((Spec R).presheaf.germ ⊤ (IsLocalRing.closedPoint ℂ) trivial ≫
    (stalkClosedPointIso R).hom) (f.appTop (s.appTop u)) = a
  rw [he, germ_stalkClosedPointIso_hom]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id a

private lemma local_unique {R : Type} [CommRing R] (e d : R →+* ℂ)
    [IsLocalHom e] [IsLocalHom d] (c : ℂ → R) (he : ∀ a, e (c a) = a)
    (hd : ∀ a, d (c a) = a) : e = d := by
  ext a
  have hn : ¬ IsUnit (a - c (d a)) := by
    rw [← isUnit_map_iff d, map_sub, hd, sub_self]
    exact not_isUnit_zero
  rw [← isUnit_map_iff e, map_sub, he, isUnit_iff_ne_zero, not_ne_iff, sub_eq_zero] at hn
  exact hn

/-- Evaluate scalars through the composite structure morphism. Compare two local
evaluations by their common nonunits and evaluate pullbacks by functoriality. -/
theorem native_disc_marking_pointevaluation : nativeDiscMarkingPointevaluationContract := by
  intro M X p s f hf x c
  have hloc : IsLocalHom (nativeDiscPointEvaluation f) :=
    Scheme.isLocalHom_stalkClosedPointTo' f
  have he (a : ℂ) : nativeDiscPointEvaluation f (c a) = a :=
    eval_scalar (p ≫ s) f hf a
  refine ⟨hloc, he, fun e _ h => local_unique e _ c h he, ?_⟩
  intro Z g a
  exact (ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp f g) a).symm

end DifferentialGeometry.PDE.RicciFlow
end
