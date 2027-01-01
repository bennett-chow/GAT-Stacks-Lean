/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted audit of the field witness in LinearContract. The scalar
calculation follows Peng Lu's height_transfer in NativeDiscMarkingPointheight.
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Analysis.Complex.Basic

/-! # Identify the field witness of the resolution with the actual pullback -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace MMPCheck.Projective

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X] (p : M ⟶ X)

/-- The exact compatibility required immediately after the atlas inputs.
Use every stalk, including the ones above the exceptional locus. -/
def respects_stalks (e : X.functionField ≃+* M.functionField) : Prop :=
  ∀ x : M, ∀ a : X.presheaf.stalk (p x),
    e (algebraMap (X.presheaf.stalk (p x)) X.functionField a) =
      algebraMap (M.presheaf.stalk x) M.functionField (p.stalkMap x a)

/-- In particular the existential field witness cannot be replaced by a
different automorphism. The fraction field of just one stalk suffices. -/
theorem field_pullback_unique (e f : X.functionField ≃+* M.functionField)
    (he : respects_stalks p e) (hf : respects_stalks p f) : e = f := by
  let x := genericPoint M
  apply RingEquiv.ext
  intro z
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (X.presheaf.stalk (p x)) z
  rw [map_div₀, map_div₀, he x a, he x b, hf x a, hf x b]

/-- Section of the constant function on the actual base. The definition
agrees with nativeDiscPointScalars, here without the analytic imports. -/
def baseSection {Z : Scheme.{0}} (s : Z ⟶ Spec (CommRingCat.of ℂ)) :
    ℂ →+* Γ(Z, ⊤) :=
  s.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom

/-- The ring isomorphism is complex linear for precisely the base actions
used by the transcendence degree and differential calculations. -/
theorem field_pullback_constants (s : X ⟶ Spec (CommRingCat.of ℂ))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e) (c : ℂ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    letI : Algebra ℂ M.functionField :=
      ((M.presheaf.germ ⊤ (genericPoint M) (by simp)).hom.comp (baseSection (p ≫ s))).toAlgebra
    e (algebraMap ℂ X.functionField c) = algebraMap ℂ M.functionField c := by
  let b := baseSection s
  let a := baseSection (p ≫ s)
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, by simp⟩⟩
  have : Nonempty (⊤ : M.Opens) := ⟨⟨genericPoint M, by simp⟩⟩
  have : Nonempty (p ⁻¹ᵁ ⊤) := ⟨⟨genericPoint M, by simp⟩⟩
  have h := he (genericPoint M) (X.presheaf.germ ⊤ _ (by simp) (b c))
  rw [X.algebraMap_germ_eq_germToFunctionField, p.germ_stalkMap_apply] at h
  have ha : a c = p.appTop (b c) := by
    unfold a b baseSection
    rw [Scheme.Hom.comp_appTop]
    rfl
  change e (X.germToFunctionField ⊤ (b c)) = M.germToFunctionField ⊤ (a c)
  rw [ha]
  exact h.trans (M.algebraMap_germ_eq_germToFunctionField (U := p ⁻¹ᵁ ⊤)
    (x := genericPoint M) (by simp) (p.app ⊤ (b c)))

end MMPCheck.Projective
end
