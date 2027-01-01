/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The two derivative tests for `2 log w + log F` in Yau's gradient estimate

Source: Geometric Analysis, *Harmonic functions*, lesson "The Cheng–Yau estimate and Yau's
Liouville theorem" (`harmonic-functions/yau.html`, section `#calculation`).

**Setting.** In Yau's gradient estimate, `F = |∇ log u|²` is the squared relative slope of a
positive harmonic function `u`, and `w` is a positive barrier weight. At the contact point `x`
the product `w² F` has a local maximum. Since `w, F > 0` there, so does
`G = 2 log w + log F`. The page then says:

* the **first derivative test** gives `∇F / F = -2 ∇w / w`;
* the **second derivative test** and the chain rule give
  `0 ≥ ΔF/F - |∇F|²/F² + 2Δw/w - 2|∇w|²/w² = ΔF/F + 2Δw/w - 6|∇w|²/w²`.

The constant `6` is right: the chain rule `Δ log v = Δv/v - |∇v|²/v²` gives the two terms
`-|∇F|²/F²` and `-2|∇w|²/w²`, and the first test turns the first into `-4|∇w|²/w²`.

**What is proved here.**

1. `first_order_test`: for functions `w F : V → ℝ` on a complete real inner product space with
   gradients `gw`, `gF` at `x`, positive values at `x`, and `G` with a local maximum at `x`,
   `gF = -(2F(x)/w(x)) gw`. This is derived from the vanishing of the derivative at a local
   maximum and the chain rule for `log`; nothing is assumed about `G` except the maximum.
2. `second_order_test`: at a single point, with gradients `gw, gF` and Laplacians `Δw, ΔF` given
   as a vector and a real number, the first-order condition `(2/w) gw + (1/F) gF = 0` (the
   gradient of `G`) and the second-order condition `ΔG ≤ 0`, written by the chain rule as
   `2(Δw/w - |gw|²/w²) + (ΔF/F - |gF|²/F²) ≤ 0`, give
   `ΔF/F + 2Δw/w - 6|gw|²/w² ≤ 0`.

The Laplacian is kept as an abstract number: the fact that `ΔG ≤ 0` at an interior maximum and
the chain rule for `Δ log` are inputs of the second test, not proved here. The two conclusions
are exactly the hypotheses `hfirst` and `hsecond` of `RicciFlow.Analysis.YauContact`.
-/

namespace RicciFlow.Analysis.YauSecondOrder

/-- **The first-order condition, solved for `∇F`.** If `w ≠ 0 ≠ F` (here `w, F > 0`) and the
gradient of `G = 2 log w + log F` vanishes, i.e. `(2/w) gw + (1/F) gF = 0`, then
`gF = -(2F/w) gw`. Multiplying the condition by `F` uses `F ≠ 0`. -/
theorem gradient_of_first_test {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F w : ℝ} {gw gF : V} (hF : 0 < F) (hgrad : (2 / w) • gw + (1 / F) • gF = 0) :
    gF = -(2 * F / w) • gw := by
  have hsolve : (1 / F) • gF = -((2 / w) • gw) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hgrad
  calc gF = F • ((1 / F) • gF) := by rw [smul_smul, mul_one_div_cancel hF.ne', one_smul]
    _ = F • -((2 / w) • gw) := by rw [hsolve]
    _ = -(2 * F / w) • gw := by
      rw [smul_neg, smul_smul, ← neg_smul]
      congr 1
      ring

/-- **The first derivative test for `2 log w + log F`** (page `yau.html#calculation`).
Let `w, F : V → ℝ` have gradients `gw`, `gF` at `x` in a complete real inner product space, with
`w(x) > 0` and `F(x) > 0`. If `G = 2 log w + log F` has a local maximum at `x`, then
`gF = -(2F(x)/w(x)) gw`, i.e. `∇F/F = -2∇w/w`. Positivity makes `log` differentiable at `w(x)`
and `F(x)` (chain rule `∇ log v = ∇v / v`), and the local maximum makes `∇G(x) = 0`. -/
theorem first_order_test {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {w F : V → ℝ} {x gw gF : V} (hw : 0 < w x) (hF : 0 < F x)
    (hgw : HasGradientAt w gw x) (hgF : HasGradientAt F gF x)
    (hmax : IsLocalMax (fun y => 2 * Real.log (w y) + Real.log (F y)) x) :
    gF = -(2 * F x / w x) • gw := by
  -- The chain rule for `log`: the derivative of `G` at `x` is `(2/w) dw + (1/F) dF`.
  have hG : HasFDerivAt (fun y => 2 * Real.log (w y) + Real.log (F y))
      (InnerProductSpace.toDual ℝ V ((2 / w x) • gw + (1 / F x) • gF)) x := by
    have h1 := (hgw.hasFDerivAt.log hw.ne').const_mul 2
    have h2 := hgF.hasFDerivAt.log hF.ne'
    convert h1.add h2 using 1
    ext v
    simp only [map_add, map_smulₛₗ, add_apply,
      smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
      starRingEnd_apply, star_trivial]
    ring
  -- At a local maximum the derivative vanishes; `toDual` is injective.
  have h0 := hmax.hasFDerivAt_eq_zero hG
  rw [LinearIsometryEquiv.map_eq_zero_iff] at h0
  exact gradient_of_first_test hF h0

/-- **The squared gradient ratio.** Under the first test `gF = -(2F/w) gw` with `F, w > 0`,
`|gF|²/F² = 4|gw|²/w²`. The positivity of `F` and `w` gives `|2F/w| = 2F/w`. -/
theorem norm_sq_ratio {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F w : ℝ} {gw gF : V} (hF : 0 < F) (hw : 0 < w) (hfirst : gF = -(2 * F / w) • gw) :
    ‖gF‖ ^ 2 / F ^ 2 = 4 * ‖gw‖ ^ 2 / w ^ 2 := by
  rw [hfirst, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp
  ring

/-- **The second derivative test for `2 log w + log F`** (page `yau.html#calculation`).
At one point, let `gw, gF` be the gradients and `Δw, ΔF` the Laplacians of `w, F`, with
`F, w > 0`. Assume the first-order condition `∇G = (2/w) gw + (1/F) gF = 0` and the second-order
condition `ΔG ≤ 0`, where the chain rule `Δ log v = Δv/v - |∇v|²/v²` writes
`ΔG = 2(Δw/w - |gw|²/w²) + (ΔF/F - |gF|²/F²)`. Then `ΔF/F + 2Δw/w - 6|gw|²/w² ≤ 0`.
The first-order condition is used through `norm_sq_ratio`: `|gF|²/F² = 4|gw|²/w²`, which
together with `-2|gw|²/w²` makes the constant `6`. -/
theorem second_order_test {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F w ΔF Δw : ℝ} {gw gF : V} (hF : 0 < F) (hw : 0 < w)
    (hgrad : (2 / w) • gw + (1 / F) • gF = 0)
    (hlap : 2 * (Δw / w - ‖gw‖ ^ 2 / w ^ 2) + (ΔF / F - ‖gF‖ ^ 2 / F ^ 2) ≤ 0) :
    ΔF / F + 2 * Δw / w - 6 * ‖gw‖ ^ 2 / w ^ 2 ≤ 0 := by
  have hratio := norm_sq_ratio hF hw (gradient_of_first_test hF hgrad)
  rw [hratio] at hlap
  have hsplit : ΔF / F + 2 * Δw / w - 6 * ‖gw‖ ^ 2 / w ^ 2 =
      2 * (Δw / w - ‖gw‖ ^ 2 / w ^ 2) + (ΔF / F - 4 * ‖gw‖ ^ 2 / w ^ 2) := by ring
  rw [hsplit]
  exact hlap

end RicciFlow.Analysis.YauSecondOrder
