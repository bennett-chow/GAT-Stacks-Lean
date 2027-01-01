/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The squared L2 norm for arbitrary normed-group-valued functions -/

public section

namespace MeasureTheory.MemLp

/-- The squared norm of the original `Lp` class is the integral of the squared
original pointwise norm; no inner product or completeness of the target is needed. -/
theorem norm_toLp_sq_integral {α Y : Type*} [MeasurableSpace α]
    [NormedAddCommGroup Y] {μ : Measure α} {f : α → Y} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg ‖f x‖)
  rw [Lp.norm_toLp f hf,
    MemLp.eLpNorm_eq_integral_rpow_norm (by simp) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)]
  exact Real.rpow_inv_natCast_pow hnonneg (by decide : (2 : ℕ) ≠ 0)

end MeasureTheory.MemLp
