import Mathlib.Analysis.Calculus.Deriv.Add

/-! # (S3) `PastSplittingActionStatement` is false as stated: junk `deriv` (Lane C)

The time clause of `PastChartIdentities` is `deriv (fun σ => c.chartValue (yinf l) σ p) s = 0`.
Lean's `deriv` is `0` at points of non-differentiability, so the clause does not force time
regularity. Let `g : ℝ → ℝ` be continuous, non-constant, with `deriv g = 0` everywhere (a
Cantor-type function on `[-1, -3/4]`, constant outside: off the Cantor set it is locally
constant, and on it the difference quotients are unbounded, so it is not differentiable there and
the junk value is `0`). Given any instance `(R, yinf)` of the hypotheses of (S3) whose chart
values are differentiable in time with zero derivative (e.g. the static flat flow with linear
coordinates), the perturbation `yinf' = yinf + g(𝔱) e₀` keeps

* the slice identities (each slice changes by a constant),
* continuity on `ℛ_{<-1/2}` (`g ∘ 𝔱` is continuous),
* the slice lines (same curves, the shift is slice-wise),
* the time clause, by `deriv_add_zero_of_deriv_eq_zero` below,

but breaks the conclusion field `timeConst` for every `Ψ` (`timeConst_fails`), on any chart
whose times contain `[-1, -3/4]`.

Missing piece for a fully formal counterexample: a Cantor-type function (not in Mathlib), and a
formal static flat `H`-concentrated `MetricFlowPair` over `Iic 0`. Note that a countable
exceptional set does not suffice: continuous with zero derivative off a countable set is
constant, so `g` must be singular.

Suggested repair (not made: statements are frozen): state the time clause as
`HasDerivAt (fun σ => c.chartValue (yinf l) σ p) 0 s`, or bind time differentiability in (S3)
(supplied by (S1) from smooth local convergence).
-/

namespace RicciFlowToy.PastSplittingActionJunkDeriv

/-- If `f` is differentiable at `s` with zero derivative and `deriv g ≡ 0` (junk allowed), then
`deriv (f + g) s = 0`: the hypothesis of (S3) survives adding `g`. -/
theorem deriv_add_zero_of_deriv_eq_zero (f g : ℝ → ℝ) (s : ℝ) (hf : DifferentiableAt ℝ f s)
    (hf0 : deriv f s = 0) (hg : ∀ x, deriv g x = 0) :
    deriv (fun x => f x + g x) s = 0 := by
  by_cases hgd : DifferentiableAt ℝ g s
  · change deriv (f + g) s = 0
    rw [(hf.hasDerivAt.add hgd.hasDerivAt).deriv, hf0, hg, add_zero]
  · apply deriv_zero_of_not_differentiableAt
    intro h
    apply hgd
    have hfg : g = fun x => (f x + g x) - f x := by
      funext x
      ring
    rw [hfg]
    exact h.sub hf

/-- The conclusion `timeConst` fails for the perturbed coordinate along a static worldline as soon
as `g` takes two values. -/
theorem timeConst_fails (y₀ : ℝ) (g : ℝ → ℝ) (τ τ' : ℝ) (hne : g τ ≠ g τ') :
    y₀ + g τ ≠ y₀ + g τ' := by
  intro h
  exact hne (add_left_cancel h)

end RicciFlowToy.PastSplittingActionJunkDeriv
