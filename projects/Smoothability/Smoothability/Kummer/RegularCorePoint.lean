/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.PartialConjugation

/-! # An actual fixed core point of the regular relative symmetry -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- A quarter-period point of the original torus, outside every open attachment ball. -/
@[expose] def regularCoreTorusPoint : Torus := (((1 / 4 : ℝ), 0), (0, 0))

/-- This point belongs to the actual free locus of the sign action. -/
theorem regularCoreTorusPoint_free : regularCoreTorusPoint ∈ TauCeti.freeLocus ℤˣ Torus := by
  apply (mem_freeTorus_iff _).mpr
  intro h
  have he := congrArg (fun x : Torus => x.1.1) h
  change -((1 / 4 : ℝ) : PeriodCircle) = ((1 / 4 : ℝ) : PeriodCircle) at he
  rw [← AddCircle.coe_neg] at he
  have hz := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ))
    (show -(1 / 4 : ℝ) ∈ Ico (-(1 / 4 : ℝ)) (-(1 / 4 : ℝ) + 1) by norm_num)
    (show (1 / 4 : ℝ) ∈ Ico (-(1 / 4 : ℝ)) (-(1 / 4 : ℝ) + 1) by norm_num)).mp he
  norm_num at hz

/-- The corresponding point of the actual free quotient. -/
@[expose] def regularCorePoint : FreeTorusQuotient :=
  Quotient.mk _ ⟨regularCoreTorusPoint, regularCoreTorusPoint_free⟩

/-- No quarter-unit open vector ball about a two-torsion centre contains this point. -/
theorem fixed_translate_ne_regularCoreTorusPoint (i : TorusFixedIndex) (z : ℂ × ℂ)
    (hz : ‖z‖ < 1 / 4) : torusFixedPoint i + torusProjection z ≠ regularCoreTorusPoint := by
  intro h
  have he := congrArg (fun x : Torus => x.1.1) h
  change periodFixedPoint i.1.1 + (z.1.re : PeriodCircle) = ((1 / 4 : ℝ) : PeriodCircle) at he
  rw [periodFixedPoint, ← AddCircle.coe_add] at he
  have hre : |z.1.re| < 1 / 4 :=
    lt_of_le_of_lt ((Complex.abs_re_le_norm z.1).trans (norm_fst_le z)) hz
  have hi0 : (0 : ℝ) ≤ i.1.1.val := Nat.cast_nonneg _
  have hi1 : (i.1.1.val : ℝ) ≤ 1 := by exact_mod_cast (show i.1.1.val ≤ 1 by omega)
  have hbounds : (i.1.1.val : ℝ) / 2 + z.1.re ∈
      Ico (-(1 / 4 : ℝ)) (-(1 / 4 : ℝ) + 1) := by
    constructor <;> linarith [(abs_lt.mp hre).1, (abs_lt.mp hre).2]
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) hbounds
    (show (1 / 4 : ℝ) ∈ Ico (-(1 / 4 : ℝ)) (-(1 / 4 : ℝ) + 1) by norm_num)).mp he
  have hi : i.1.1.val = 0 ∨ i.1.1.val = 1 := by omega
  rcases hi with hi | hi
  · simp only [hi, Nat.cast_zero, zero_div, zero_add] at heq
    linarith [(abs_lt.mp hre).2]
  · simp only [hi, Nat.cast_one] at heq
    linarith [(abs_lt.mp hre).1]

/-- The point lies in the core of the original regular relative pair. -/
theorem regularCorePoint_not_mem_overlap : regularCorePoint ∉ freeAttachmentOpen := by
  intro h
  obtain ⟨i, x, hx⟩ := (mem_freeAttachmentOpen_iff regularCorePoint).mp h
  obtain ⟨z, hz⟩ := Quotient.exists_rep x.1.1
  have hnorm : ‖z‖ < 1 / 4 := by
    change antipodalNorm (Quotient.mk _ z) < 1 / 4
    rw [hz]
    exact x.1.property
  have he := congrArg freeTorusQuotientInclusion hx
  rw [freeTorusQuotientInclusion_singularRegularChart] at he
  change localTorusQuotientMap i x.1.1 = torusQuotientMk regularCoreTorusPoint at he
  rw [← hz] at he
  change torusQuotientMk (torusFixedPoint i + torusProjection z) =
    torusQuotientMk regularCoreTorusPoint at he
  rcases (torusQuotientMk_eq_iff _ _).mp he with he | he
  · exact fixed_translate_ne_regularCoreTorusPoint i z hnorm he
  · apply fixed_translate_ne_regularCoreTorusPoint i (-z) (by simpa only [norm_neg] using hnorm)
    simpa only [neg_add, torusFixedPoint_fixed, map_neg, neg_neg] using congrArg Neg.neg he

/-- The actual relative symmetry fixes this core point. -/
theorem regularPartialConjugation_corePoint : regularPartialConjugation regularCorePoint =
    regularCorePoint := by
  apply freeTorusQuotientInclusion_injective
  rw [regularPartialConjugation_inclusion]
  change torusQuotientMk (torusPartialConjugation regularCoreTorusPoint) =
    torusQuotientMk regularCoreTorusPoint
  congr 1
  simp [regularCoreTorusPoint, torusPartialConjugation]

end Smoothability.Kummer
