/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.PartialConjugation

/-! # Actual half-period translations on the singular and regular torus quotients -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

variable (a : Torus) (ha : -a = a)

/-- The permutation of the sixteen original centres induced by actual torus translation. -/
@[expose] def torusFixedTranslation : TorusFixedIndex ≃ TorusFixedIndex :=
  torusFixedEquiv.trans
    (((Homeomorph.addLeft a).subtype (fun x => by
      change (-x = x) ↔ -(a + x) = a + x
      rw [neg_add, ha, add_left_cancel_iff])).toEquiv.trans torusFixedEquiv.symm)

theorem torusFixedPoint_translation (i : TorusFixedIndex) :
    torusFixedPoint (torusFixedTranslation a ha i) = a + torusFixedPoint i :=
  congrArg Subtype.val (torusFixedEquiv.apply_symm_apply _)

theorem torusFixedTranslation_involutive : Function.Involutive (torusFixedTranslation a ha) := by
  intro i
  apply torusFixedPoint_injective
  rw [torusFixedPoint_translation, torusFixedPoint_translation, ← add_assoc,
    show a + a = 0 by simpa only [ha] using neg_add_cancel a, zero_add]

/-- Translation by a two-torsion point descends through the original sign quotient. -/
@[expose] def quotientHalfTranslation : TorusQuotient ≃ₜ TorusQuotient :=
  Homeomorph.Quotient.congr (Homeomorph.addLeft a) fun x y => by
    rw [torus_orbitRel_iff, torus_orbitRel_iff]
    change (x = y ∨ x = -y) ↔ (a + x = a + y ∨ a + x = -(a + y))
    rw [neg_add, ha, add_left_cancel_iff, add_left_cancel_iff]

@[simp]
theorem quotientHalfTranslation_mk (x : Torus) :
    quotientHalfTranslation a ha (torusQuotientMk x) = torusQuotientMk (a + x) := rfl

theorem quotientHalfTranslation_involutive :
    Function.Involutive (quotientHalfTranslation a ha) := by
  intro x
  induction x using Quotient.inductionOn with
  | h x =>
    change quotientHalfTranslation a ha (quotientHalfTranslation a ha
      (torusQuotientMk x)) = torusQuotientMk x
    rw [quotientHalfTranslation_mk, quotientHalfTranslation_mk, ← add_assoc,
      show a + a = 0 by simpa only [ha] using neg_add_cancel a, zero_add]

theorem quotientHalfTranslation_singular (i : TorusFixedIndex) :
    quotientHalfTranslation a ha (torusSingularPoint i) =
      torusSingularPoint (torusFixedTranslation a ha i) := by
  change torusQuotientMk (a + torusFixedPoint i) =
    torusQuotientMk (torusFixedPoint (torusFixedTranslation a ha i))
  rw [torusFixedPoint_translation]

/-- Translation moves the centre and preserves the original local resolution coordinates. -/
theorem quotientHalfTranslation_localChart (i : TorusFixedIndex) (x : AntipodalQuotient) :
    quotientHalfTranslation a ha (localTorusQuotientMap i x) =
      localTorusQuotientMap (torusFixedTranslation a ha i) x := by
  induction x using Quotient.inductionOn with
  | h z =>
    change torusQuotientMk (a + (torusFixedPoint i + torusProjection z)) =
      torusQuotientMk (torusFixedPoint (torusFixedTranslation a ha i) + torusProjection z)
    rw [torusFixedPoint_translation, add_assoc]

/-- Half-period translation on the actual regular quotient. -/
@[expose] def regularHalfTranslation : FreeTorusQuotient ≃ₜ FreeTorusQuotient :=
  freeTorusQuotientHomeomorph.trans
    (((quotientHalfTranslation a ha).subtype (fun x => by
      change x ∉ range torusSingularPoint ↔
        quotientHalfTranslation a ha x ∉ range torusSingularPoint
      constructor
      · intro hx ⟨i, hi⟩
        exact hx ⟨torusFixedTranslation a ha i, by
          rw [← quotientHalfTranslation_singular, hi, quotientHalfTranslation_involutive]⟩
      · intro hx ⟨i, hi⟩
        exact hx ⟨torusFixedTranslation a ha i, by
          rw [← quotientHalfTranslation_singular, hi]⟩)).trans
      freeTorusQuotientHomeomorph.symm)

theorem regularHalfTranslation_inclusion (x : FreeTorusQuotient) :
    freeTorusQuotientInclusion (regularHalfTranslation a ha x) =
      quotientHalfTranslation a ha (freeTorusQuotientInclusion x) :=
  congrArg Subtype.val (freeTorusQuotientHomeomorph.apply_symm_apply _)

theorem regularHalfTranslation_involutive : Function.Involutive (regularHalfTranslation a ha) := by
  intro x
  apply freeTorusQuotientInclusion_injective
  rw [regularHalfTranslation_inclusion, regularHalfTranslation_inclusion,
    quotientHalfTranslation_involutive]

/-- Translation is compatible with every original punctured singular chart. -/
theorem regularHalfTranslation_singularRegularChart (i : TorusFixedIndex)
    (x : singularModelRegular) :
    regularHalfTranslation a ha (singularRegularChart i x) =
      singularRegularChart (torusFixedTranslation a ha i) x := by
  apply freeTorusQuotientInclusion_injective
  rw [regularHalfTranslation_inclusion, freeTorusQuotientInclusion_singularRegularChart,
    freeTorusQuotientInclusion_singularRegularChart]
  exact quotientHalfTranslation_localChart a ha i x.1.1

end Smoothability.Kummer
