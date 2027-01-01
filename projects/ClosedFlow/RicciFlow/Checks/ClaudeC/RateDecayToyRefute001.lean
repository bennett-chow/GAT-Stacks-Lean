import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Toy refutation check for (κ1b-2-i) `CentredLimitWindowLinkRateDecayStatement` (Lane C)

`CentredLimitWindowLinkEarlyDriftChildren.lean` states (κ1b-2-i): for every `Dr` that is
eventually a derivative of `uₙ(σ) = Yₙᵃ(Tₙ + σ, Lc.chart n x)` within `J_ε = [-5/8, -1/2 - ε]`,
`ε ∈ (0, 1/8)`, and every `η > 0`, eventually `|Dr n s| ≤ η` on `J_ε`. Toy at `ε = 1/16`.

* `Dr_unique`: `J_ε` is a nontrivial interval, so a derivative within it is unique. The
  quantifier `∀ Dr` is therefore no stronger than the statement for the true derivative
  `∂_σ uₙ`; `ε < 1/8` is what makes `J_ε` nontrivial.
* `wiggle_*`: **`C⁰` convergence to a time-independent limit does not suffice.**
  `uₙ(σ) = sin(n(σ - s₀))/n` with `s₀ = -9/16 ∈ J_ε` converges to `0` uniformly, and `0` is a
  static limit with zero Hessian, but `∂_σ uₙ(s₀) = 1` for every `n ≥ 1`. So the conclusion
  fails for this family (`wiggle_not_decay`). A proof of (κ1b-2-i) must use the `C²` (Hessian)
  control of the rows near the worldline (interior parabolic estimates or the splitting
  Hessian bound), not only the pointwise coordinate convergence binder. The heat equation
  `∂_σ uₙ = (Δ Yₙᵃ)(Tₙ + σ, ·)` rules this family out for genuine rows, so this is a route
  constraint, not a counterexample.
* `decay_of_laplacian`: with the heat equation `Dr n s = Lₙ(s)` and `sup_{J_ε} |Lₙ| → 0`, the
  conclusion holds; this is the parent step of the route.
-/

noncomputable section

namespace RicciFlowToy.RateDecayCheck

open Set Filter Topology

/-- `J_ε` at `ε = 1/16`. -/
def J : Set ℝ := Icc (-5 / 8 : ℝ) (-9 / 16)

theorem Dr_unique (f : ℝ → ℝ) (d₁ d₂ : ℝ) {s : ℝ} (hs : s ∈ J)
    (h₁ : HasDerivWithinAt f d₁ J s) (h₂ : HasDerivWithinAt f d₂ J s) : d₁ = d₂ :=
  ((uniqueDiffOn_Icc (by norm_num : (-5 / 8 : ℝ) < -9 / 16)) s hs).eq_deriv _ h₁ h₂

/-- The wiggling family `uₙ(σ) = sin(n(σ - s₀))/n`, `s₀ = -9/16`. -/
def wiggle (n : ℕ) (σ : ℝ) : ℝ := Real.sin (n * (σ + 9 / 16)) / n

/-- Its derivative. -/
def wiggleDr (n : ℕ) (σ : ℝ) : ℝ := Real.cos (n * (σ + 9 / 16))

theorem wiggle_hasDeriv (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) :
    HasDerivAt (wiggle n) (wiggleDr n σ) σ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h := (((hasDerivAt_id σ).add_const (9 / 16 : ℝ)).const_mul (n : ℝ)).sin.div_const (n : ℝ)
  convert h using 1
  · rfl
  · rw [wiggleDr, id, mul_one, mul_div_assoc, div_self hn0, mul_one]

theorem wiggle_uniform (n : ℕ) (σ : ℝ) : |wiggle n σ| ≤ 1 / n := by
  unfold wiggle
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Nat.cast_nonneg n)

theorem wiggle_not_decay :
    ¬ ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ s ∈ J, |wiggleDr n s| ≤ η := by
  intro h
  obtain ⟨n, hn⟩ := (h (1 / 2) (by norm_num)).exists
  have := hn (-9 / 16) ⟨by norm_num, le_rfl⟩
  norm_num [wiggleDr] at this

theorem decay_of_laplacian (Dr Lap : ℕ → ℝ → ℝ)
    (heat : ∀ᶠ n in atTop, ∀ s ∈ J, Dr n s = Lap n s)
    (hLap : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ s ∈ J, |Lap n s| ≤ η) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ s ∈ J, |Dr n s| ≤ η := by
  intro η hη
  filter_upwards [heat, hLap η hη] with n h1 h2 s hs
  rw [h1 s hs]
  exact h2 s hs

end RicciFlowToy.RateDecayCheck
