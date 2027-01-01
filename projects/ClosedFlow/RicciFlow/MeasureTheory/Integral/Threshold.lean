/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.Hinge
import Mathlib.Tactic.Linarith

/-!
# Localization by an integral threshold
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ENNReal NNReal

namespace MeasureTheory

/-- A localized integral is bounded by a mass threshold and the global positive excess. -/
theorem setIntegral_le_threshold_add_hinge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (A : Set Ω) (c : ℝ) :
    (∫ x in A, f x ∂μ) ≤ c * μ.real A + ∫ x, max (f x - c) 0 ∂μ := by
  have hi := integrable_hinge hf c
  calc
    _ ≤ ∫ x in A, c + max (f x - c) 0 ∂μ := by
      apply integral_mono hf.integrableOn ((integrable_const c).add hi.integrableOn)
      intro x
      dsimp only [Pi.add_apply]
      linarith [le_max_left (f x-c) 0]
    _ = c * μ.real A + ∫ x in A, max (f x-c) 0 ∂μ := by
      rw [integral_add (integrable_const c) hi.integrableOn, integral_const]
      simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
    _ ≤ _ := add_le_add le_rfl
      (setIntegral_le_integral hi (ae_of_all _ (fun x => le_max_right _ _)))

end MeasureTheory
