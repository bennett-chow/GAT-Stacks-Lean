/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import SectionReading

/-! # The same regular coordinate coefficient on two isomorphism opens -/

noncomputable section
open AlgebraicGeometry CategoryTheory DifferentialGeometry.PDE.RicciFlow
namespace MMPCheck.Projective
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

/-- The value of a rational function which is regular at the given label. -/
def SectionValue (y : Sℂ ⟶ Y) (t : Y.functionField) (c : ℂ) : Prop :=
  ∃ w : Y.presheaf.stalk (y (IsLocalRing.closedPoint ℂ)),
    algebraMap _ Y.functionField w = t ∧ nativeDiscPointEvaluation y w = c

/-- One value is obtained regardless of the chosen model. -/
theorem SectionValue.unique {y : Sℂ ⟶ Y} {t : Y.functionField} {c c' : ℂ}
    (h : SectionValue y t c) (h' : SectionValue y t c') : c = c' := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  exact congrArg _ (IsFractionRing.injective _ Y.functionField (hw.trans hw'.symm))

/-- Only the frame coefficient is inverted in the local ring. Neither
the section nor the rational Jacobian has to be regular separately. -/
theorem section_coefficient (p : X ⟶ Y) (e : Y.functionField ≃+* X.functionField)
    (he : respects_stalks p e) (P : Sℂ ⟶ X) (s Δ : Y.functionField) (hΔ : Δ ≠ 0)
    (ℓ k : ℕ) (d : X.functionField) :
    let x := P (IsLocalRing.closedPoint ℂ)
    ∀ a b : X.presheaf.stalk x, IsUnit b →
    algebraMap _ X.functionField b = (e Δ)⁻¹ ^ ℓ / d →
    algebraMap _ X.functionField a = e s / d ^ k →
    Function.Surjective (p.stalkMap x) →
    ∃ c : ℂ, SectionValue (P ≫ p) (s * Δ ^ (ℓ * k)) c ∧
      nativeDiscPointEvaluation P a = c * nativeDiscPointEvaluation P b ^ k := by
  intro x a b hunit hb ha hsur
  obtain ⟨w, hw⟩ := hsur (a * (↑hunit.unit⁻¹ : X.presheaf.stalk x) ^ k)
  have hprod : p.stalkMap x w * b ^ k = a := by
    rw [hw, mul_assoc, ← mul_pow, hunit.val_inv_mul, one_pow, mul_one]
  have hh : algebraMap (Y.presheaf.stalk (p x)) Y.functionField w = s * Δ ^ (ℓ * k) := by
    apply e.injective
    have hn := (hunit.map (algebraMap _ X.functionField)).ne_zero
    apply mul_right_cancel₀ (pow_ne_zero k hn)
    rw [he, ← map_pow, ← map_mul, hprod, ha]
    have hd := (map_ne_zero_iff e e.injective).mpr hΔ
    rw [map_mul, map_pow, pow_mul, map_pow, hb, div_pow, ← pow_mul,
      ← pow_mul, inv_pow, ← mul_div_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd), mul_one]
  refine ⟨nativeDiscPointEvaluation (P ≫ p) w, ⟨w, hh, rfl⟩, ?_⟩
  have ev : nativeDiscPointEvaluation (P ≫ p) w =
      nativeDiscPointEvaluation P (p.stalkMap x w) :=
    ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp P p) w
  rw [ev, ← map_pow, ← map_mul, hprod]

end MMPCheck.Projective
end
