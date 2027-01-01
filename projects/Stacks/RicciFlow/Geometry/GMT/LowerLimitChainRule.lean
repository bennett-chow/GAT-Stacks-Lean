/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Chain rule for an integral with variable lower limit

Let `f` be integrable on `[s, b]` with `s ≤ b`, let `c` be a real number, and put
`F(t) = c + ∫_t^b f(r) dr` for `t ∈ [s, b]`. Thus `F(b) = c`. Let `Φ` be differentiable on
an interval `[l, u]` containing `F([s, b])`, with derivative `Φ'` continuous on `[l, u]`. Then

  `Φ(F(s)) - Φ(F(b)) = ∫_s^b Φ'(F(t)) f(t) dt`.

The function `f` need not be continuous: in the source it is `Λ A`, a constant times the mass
ratio `A`, which can jump.
This is the lemma "Chain rule for an integral with variable lower limit" of the page
<https://ricciflow.org/threetheorems/geometric-measure-theory/curved-balls.html>. There it is
used with `Φ = log` and `f = Λ A`, where `A` is the mass ratio, in the argument showing that the
corrected ratio `e^{Λ t} A(t)` is nondecreasing.

The page proves the lemma with a partition and the mean value theorem. Here we use instead the
fundamental theorem of calculus for absolutely continuous functions:

* `F` is absolutely continuous on `[s, b]`, being an indefinite integral of an integrable
  function;
* `Φ` is Lipschitz on `[l, u]`, since `|Φ'|` is bounded there (continuous on a compact set);
  hence `Φ ∘ F` is absolutely continuous on `[s, b]`;
* at almost every `t ∈ [s, b]` (the Lebesgue differentiation theorem) `F` has derivative
  `-f(t)`, so by the chain rule `Φ ∘ F` has derivative `-Φ'(F(t)) f(t)` there;
* integrating this derivative over `[s, b]` gives `Φ(F(b)) - Φ(F(s))`.

The derivative of `Φ` at the endpoints `l` and `u` is taken two-sided, as `HasDerivAt`.
-/

namespace RicciFlow.Geometry.GMT.LowerLimitChainRule

open MeasureTheory Set

/-- **Chain rule for an integral with variable lower limit.**
Let `s ≤ b`, let `f` be integrable on `[s, b]`, and set `F(t) = c + ∫_t^b f(r) dr`, so that
`F(b) = c`. If `Φ` has derivative `Φ'` at every point of `[l, u]`, `Φ'` is continuous on
`[l, u]`, and `F(t) ∈ [l, u]` for all `t ∈ [s, b]`, then
`Φ(F(s)) - Φ(c) = ∫_s^b Φ'(F(t)) f(t) dt`.

No continuity of `f` is assumed. The continuity of `Φ'` on the compact interval `[l, u]` gives
a Lipschitz bound for `Φ` there, which makes `Φ ∘ F` absolutely continuous; the derivative of
`Φ` is then used at the almost every point where `F' = -f`. -/
theorem lower_limit_chain_rule {f Φ Φ' : ℝ → ℝ} {c s b l u : ℝ} (hsb : s ≤ b)
    (hf : IntervalIntegrable f volume s b)
    (hΦ : ∀ x ∈ Icc l u, HasDerivAt Φ (Φ' x) x) (hΦ' : ContinuousOn Φ' (Icc l u))
    (hF : ∀ t ∈ Icc s b, c + ∫ r in t..b, f r ∈ Icc l u) :
    Φ (c + ∫ r in s..b, f r) - Φ c = ∫ t in s..b, Φ' (c + ∫ r in t..b, f r) * f t := by
  set F : ℝ → ℝ := fun t ↦ c + ∫ r in t..b, f r with hFdef
  have hFeq : F = fun t ↦ c - ∫ r in b..t, f r := by
    funext t
    simp only [hFdef, intervalIntegral.integral_symm t b, sub_neg_eq_add]
  have hb : b ∈ uIcc s b := right_mem_uIcc
  -- `F` is absolutely continuous on `[s, b]`.
  have hFac : AbsolutelyContinuousOnInterval F s b := by
    rw [hFeq]
    have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) s b :=
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h1.sub (hf.absolutelyContinuousOnInterval_intervalIntegral hb)
  -- `Φ` is Lipschitz on `[l, u]`.
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ'
  have hΦlip : LipschitzOnWith C.toNNReal Φ (Icc l u) := by
    refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc l u)
      (fun x hx ↦ (hΦ x hx).hasDerivWithinAt) (fun x hx ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (hC x hx).trans (le_max_left _ _)
  have hmaps : MapsTo F (uIcc s b) (Icc l u) := by
    intro t ht
    rw [uIcc_of_le hsb] at ht
    exact hF t ht
  have hHac : AbsolutelyContinuousOnInterval (Φ ∘ F) s b :=
    hΦlip.comp_absolutelyContinuousOnInterval hmaps hFac
  -- The fundamental theorem of calculus for `Φ ∘ F`.
  have hFTC := hHac.integral_deriv_eq_sub
  -- The a.e. derivative of `Φ ∘ F`.
  have hderiv : ∀ᵐ t, t ∈ uIoc s b →
      deriv (Φ ∘ F) t = Φ' (F t) * -f t := by
    filter_upwards [hf.ae_hasDerivAt_integral] with t ht htI
    have htI' : t ∈ uIcc s b := uIoc_subset_uIcc htI
    have hG := ht htI' b hb
    have hFd : HasDerivAt F (-f t) t := by
      rw [hFeq]
      simpa using hG.const_sub c
    have hFt : F t ∈ Icc l u := hmaps htI'
    exact ((hΦ (F t) hFt).comp t hFd).deriv
  rw [intervalIntegral.integral_congr_ae hderiv] at hFTC
  simp only [mul_neg, intervalIntegral.integral_neg, Function.comp_apply] at hFTC
  have hFb : F b = c := by simp [hFdef]
  rw [hFb] at hFTC
  simp only [hFdef] at hFTC ⊢
  linarith

end RicciFlow.Geometry.GMT.LowerLimitChainRule
