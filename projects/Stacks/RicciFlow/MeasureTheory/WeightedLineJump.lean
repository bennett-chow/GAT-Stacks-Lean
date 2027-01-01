/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.WeightedLineVariation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # The jump atom of a weighted straight line

Source: Differential Geometry Stacks Project, *Geometric measure theory*, page
`weighted-line.html`, section `#jump`.

Let `a, c` be real numbers and let `θ_c` be the jump weight of
`RicciFlow.MeasureTheory.WeightedLineVariation`: `θ_c(x) = e^{a x}` for `x < 0` and
`θ_c(x) = c e^{a x}` for `x ≥ 0` (`RicciFlow.MeasureTheory.WeightedLine.jumpWeight a c`).
For a `C¹` function `f : ℝ → ℝ` with compact support we prove

  `∫ θ_c f′ = −a ∫ θ_c f + (1 − c) f(0)`   (`integral_jumpWeight_mul_deriv`).

Read as a distribution in `f`, the first variation `f ↦ ∫ θ_c f′` of the jump weight has an
absolutely continuous part `−a ∫ θ_c f` (density `−a` against the measure `θ_c dx`) and an
atom `(1 − c) f(0)` at the jump point `0`. The proof adds `c` times the whole-line identity
`∫ e^{a x} f′ = −a ∫ e^{a x} f` and `(1 − c)` times the left half-line identity
`∫_{(−∞, 0]} e^{a x} f′ = f(0) − a ∫_{(−∞, 0]} e^{a x} f`; only the left half line produces a
boundary term, and it is the atom.

For the integer weight `1 | 2` (`a = 0`, `c = 2`) the absolutely continuous part vanishes
and the atom is `−f(0)`; a bump with `f(0) = 1` gives the value `−1`
(`exists_jump_one_two_atom`). So integer multiplicity alone does not remove the atom.

What is not proved here: the identification of `f ↦ ∫ θ_c f′` with the first variation `δV`
of the weighted line varifold in `ℝⁿ` (the reduction `δV(X) = ∫ θ ∂ₓX₁(x, 0) dx` of the
page). This file only proves the one-variable integral identity.

History. This is a follow-up to the parent the related development (the project notes),
which defines `jumpWeight` and proves the whole-line and half-line identities used here.
the related development had frozen a statement of this identity written without parentheses,
`-a * ∫ x, θ_c x * f x + (1 - c) * f 0`; Lean parses the `+ (1 - c) * f 0` inside the
integral, so that statement was false (for `a = 0` its right side is `0`), and #441 withdrew
it. The present statement, with parentheses, was proved in scratch before it was frozen
here; the proof text below was drafted before this freeze.
-/

open MeasureTheory

namespace RicciFlow.MeasureTheory.WeightedLineJump

open RicciFlow.MeasureTheory.WeightedLine

/-- **The jump atom.** Let `θ_c = jumpWeight a c` (`e^{a x}` for `x < 0`, `c e^{a x}` for
`x ≥ 0`). If `f : ℝ → ℝ` is `C¹` (`hf`) with compact support (`hfc`), then
`∫ θ_c f′ = −a ∫ θ_c f + (1 − c) f(0)`.

The first variation `f ↦ ∫ θ_c f′` thus has the absolutely continuous part `−a ∫ θ_c f` and
the atom `(1 − c) f(0)` at the jump. `hf` and `hfc` make `e^{a x} f` and `e^{a x} f′`
integrable and kill the boundary terms at `±∞`. Proof: split `∫ θ_c g` as
`c ∫ e^{a x} g + (1 − c) ∫_{(−∞, 0]} e^{a x} g` for `g = f′` and `g = f`, then use the
whole-line identity (no boundary term) and the left half-line identity (boundary term
`f(0)`). The identification with the varifold first variation is not proved here. -/
theorem integral_jumpWeight_mul_deriv (a c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    (∫ x, jumpWeight a c x * deriv f x)
      = -a * (∫ x, jumpWeight a c x * f x) + (1 - c) * f 0 := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hec : Continuous fun x => Real.exp (a * x) := by fun_prop
  rw [integral_jumpWeight_mul (c := c) (g := deriv f)
      (integrable_mul_of_hasCompactSupport hec hf' hfc.deriv),
    integral_jumpWeight_mul (c := c) (g := f)
      (integrable_mul_of_hasCompactSupport hec hfd.continuous hfc),
    integral_exp_mul_deriv a hf hfc, integral_Iic_exp_mul_deriv a hf hfc]
  ring

/-- **The atom of the integer weight `1 | 2` is nonzero.** For `a = 0`, `c = 2` the jump
weight is `1` on `x < 0` and `2` on `x ≥ 0`. There is a `C¹` compactly supported `f` with
`f(0) = 1` and `∫ θ f′ = −1`, so the first variation of this integer weight is not zero:
it is `−δ₀` by `integral_jumpWeight_mul_deriv`. The witness is a smooth bump equal to `1`
on `[−1, 1]` and supported in `[−2, 2]`. -/
theorem exists_jump_one_two_atom :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ f 0 = 1 ∧
      (∫ x, jumpWeight 0 2 x * deriv f x) = -1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  refine ⟨b, b.contDiff, b.hasCompactSupport, hb0, ?_⟩
  rw [integral_jumpWeight_mul_deriv 0 2 b.contDiff b.hasCompactSupport, hb0]
  norm_num

end RicciFlow.MeasureTheory.WeightedLineJump
