/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionAntipodal

/-! # Norm balls in the actual antipodal quotient -/

public section
noncomputable section

open Set Topology TopologicalSpace Metric

namespace Smoothability.Kummer

/-- The original norm, constant on each antipodal orbit. -/
@[expose] def antipodalNorm : C(AntipodalQuotient, ℝ) where
  toFun := Quotient.lift norm (by
    intro z w h
    rcases (antipodal_orbitRel_iff z w).mp h with rfl | rfl
    · rfl
    · exact norm_neg w)
  continuous_toFun := continuous_norm.quotient_lift _

@[simp]
theorem antipodalNorm_mk (z : ℂ × ℂ) : antipodalNorm (Quotient.mk _ z) = ‖z‖ := rfl

@[simp]
theorem antipodalNorm_vertex : antipodalNorm antipodalVertex = 0 := by
  change ‖(0 : ℂ × ℂ)‖ = 0
  exact norm_zero

theorem antipodalNorm_nonneg (x : AntipodalQuotient) : 0 ≤ antipodalNorm x := by
  induction x using Quotient.inductionOn with
  | h z => exact norm_nonneg z

@[simp]
theorem antipodalNorm_eq_zero_iff (x : AntipodalQuotient) :
    antipodalNorm x = 0 ↔ x = antipodalVertex := by
  induction x using Quotient.inductionOn with
  | h z =>
    change ‖z‖ = 0 ↔ Quotient.mk _ z = Quotient.mk _ 0
    rw [norm_eq_zero, Quotient.eq, antipodal_orbitRel_iff, neg_zero, or_self]

/-- The open radius-`r` ball in the genuine antipodal orbit space. -/
@[expose] def antipodalBall (r : ℝ) : Opens AntipodalQuotient :=
  ⟨{x | antipodalNorm x < r}, isOpen_lt antipodalNorm.continuous continuous_const⟩

/-- Closed quotient balls are compact as images of the original compact balls. -/
theorem isCompact_antipodalClosedBall (r : ℝ) :
    IsCompact {x : AntipodalQuotient | antipodalNorm x ≤ r} := by
  have he : {x : AntipodalQuotient | antipodalNorm x ≤ r} =
      Quotient.mk (MulAction.orbitRel ℤˣ (ℂ × ℂ)) '' closedBall 0 r := by
    ext x
    constructor
    · induction x using Quotient.inductionOn with
      | h z =>
        intro hz
        change ‖z‖ ≤ r at hz
        exact ⟨z, by simpa only [mem_closedBall, dist_zero_right] using hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      change ‖z‖ ≤ r
      simpa only [mem_closedBall, dist_zero_right] using hz
  rw [he]
  exact (isCompact_closedBall (0 : ℂ × ℂ) r).image continuous_quotient_mk'

end Smoothability.Kummer
