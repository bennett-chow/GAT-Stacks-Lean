/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

/-! # The actual affine spacetime equivalence for parabolic rescaling -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Analysis.Parabolic

/-- Positive parabolic rescaling fixes spatial points and changes time
by t ↦ c * (t - t₀). The inverse is part of the public object. -/
def parabolicSpacetimeEquiv {M : Type*} (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    (M × ℝ) ≃ (M × ℝ) where
  toFun x := (x.1, c * (x.2 - t₀))
  invFun x := (x.1, t₀ + x.2 / c)
  left_inv x := by
    refine Prod.ext rfl ?_
    change t₀ + c * (x.2 - t₀) / c = x.2
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  right_inv x := by
    refine Prod.ext rfl ?_
    change c * (t₀ + x.2 / c - t₀) = x.2
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']

@[simp] theorem parabolicSpacetimeEquiv_apply {M : Type*}
    (c : ℝ) (hc : 0 < c) (t₀ : ℝ) (x : M × ℝ) :
    parabolicSpacetimeEquiv c hc t₀ x = (x.1, c * (x.2 - t₀)) := rfl

@[simp] theorem parabolicSpacetimeEquiv_symm_apply {M : Type*}
    (c : ℝ) (hc : 0 < c) (t₀ : ℝ) (x : M × ℝ) :
    (parabolicSpacetimeEquiv c hc t₀).symm x = (x.1, t₀ + x.2 / c) := rfl

end RicciFlow.Analysis.Parabolic
