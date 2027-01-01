import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Toy refutation check for (κ1b-1b′) and its `P*` scale-transport child (Lane C)

`CentredLimitWindowLinkCoordSupScaleChildren.lean` (read only, owned by the κ1b-1 worker) states
`CentredLimitWindowLinkCoordSupStatement'` and the child
`ClosedUnitRicciSourcePStarScaleTransportStatement`: one `A₀` such that `r_Rm(x, T) ≥ ρ`,
`0 < ρ ≤ 1`, `d_T(x, x') ≤ ρ/4` and `t ∈ [T - ρ²/8, T]` give `(x', t) ∈ P*(x, T; A₀, ρ²/8, ρ²/8)`.
In the tree `kernelParabolicNeighborhood` uses the **unscaled** threshold `W₁ < A`
(`ParabolicNeighborhood.lean` l.37), not `A √T⁻`.

* `pstar_needs_rho_le_one`: in the flat static model `r_Rm = ⊤`, so every `ρ` is a floor, and
  `W₁(ν_{x,T}, ν_{x',T}) ≥ |x - x'| = ρ/4` (means of the two Gaussians). No unscaled `A₀` works
  for all `ρ`, so the hypothesis `ρ ≤ 1` is load-bearing. The child has it.
* `pstar_A₀_suffices`: with the triangle and monotonicity bound
  `W₁ ≤ d_T(x, x') + L √(T - t)` of the truth check, `A₀ = 1/4 + L √(1/8) + 1` works for every
  `ρ ∈ (0, 1]`, uniformly. So the child's `A₀` is consistent with its unscaled threshold.
* `coordSup_flat`: (κ1b-1b′) in the flat model with a linear coordinate: if the link points stay
  bounded, `|y| ≤ K` on the cylinders with `K` depending on `ρ`, which the order `∀ ρ, ∀ a, ∃ K`
  of (κ1b-1b′) allows.

Verdict: no counterexample; both statements are consistent with their scale conventions.
-/

namespace RicciFlowToy.LinkCoordSupScaleCheck

theorem pstar_needs_rho_le_one :
    ¬ ∃ A₀ : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ / 4 < A₀ := by
  rintro ⟨A₀, h⟩
  have h1 := h (4 * |A₀| + 4) (by positivity)
  have h2 := le_abs_self A₀
  linarith

theorem pstar_A₀_suffices (L : ℝ) (hL : 0 ≤ L) (ρ d s : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hd : d ≤ ρ / 4) (hs : s ≤ ρ ^ 2 / 8) :
    d + L * Real.sqrt s < 1 / 4 + L * Real.sqrt (1 / 8) + 1 := by
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [hρ0, hρ1]
  have hs' : s ≤ 1 / 8 := by linarith
  have hsq : Real.sqrt s ≤ Real.sqrt (1 / 8) := Real.sqrt_le_sqrt hs'
  have := mul_le_mul_of_nonneg_left hsq hL
  linarith

theorem coordSup_flat (xn : ℕ → ℝ) (C ρ : ℝ) (hC : ∀ n, |xn n| ≤ C) :
    ∃ K : ℝ, ∀ n, ∀ x' : ℝ, |x' - xn n| ≤ ρ / 4 → |x'| ≤ K := by
  refine ⟨C + ρ / 4, fun n x' hx => ?_⟩
  have := abs_sub_abs_le_abs_sub x' (xn n)
  linarith [hC n]

end RicciFlowToy.LinkCoordSupScaleCheck
