/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.InitialRegularityLocalInterpolation

/-!
# An interpolation cascade for the first three derivatives

Let `σ ∈ (0, 1]`. If a smooth function `F` satisfies `|F| ≤ C₀ σ^20` on a ball and its derivatives
of orders `18, 19, 20` are bounded by `Q σ^{-5k}` (`k` the order), then three applications of
the interpolation inequality `norm_iteratedFDeriv_succ_le_of_interpolation` with radius `σ^6`
give `‖DF‖ ≤ E₁ σ^12`, `‖D²F‖ ≤ E₂ σ^6` and `‖D³F‖ ≤ E₃` on a slightly smaller ball.

In the application `σ = (t - t₀)^{1/10}`: the bound on `F` is the quadratic decay `(t - t₀)²` of a
solution with zero initial data, and the bounds on the high derivatives are the scale-invariant
interior jet bounds at the parabolic scale `√(t - t₀) = σ^5`.

## Main results

- `cascadeConstant₁`, `cascadeConstant₂`, `cascadeConstant₃`: the explicit constants.
- `norm_iteratedFDeriv_le_of_cascade`: the three bounds.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace RicciFlow.Analysis.Heat.InitialRegularityLocal

/-- The first cascade constant `N * C₁₈ * (C₀ + Q)`, with `C₁₈ = interpolationConstant 18`. -/
def cascadeConstant₁ (N : ℕ) (C₀ Q : ℝ) : ℝ :=
  (N : ℝ) ^ (0 + 1) * interpolationConstant 18 * (C₀ + Q)

/-- The second cascade constant `N² * C₁₈ * (E₁ + Q)`. -/
def cascadeConstant₂ (N : ℕ) (C₀ Q : ℝ) : ℝ :=
  (N : ℝ) ^ (1 + 1) * interpolationConstant 18 * (cascadeConstant₁ N C₀ Q + Q)

/-- The third cascade constant `N³ * C₁₈ * (E₂ + Q)`. -/
def cascadeConstant₃ (N : ℕ) (C₀ Q : ℝ) : ℝ :=
  (N : ℝ) ^ (2 + 1) * interpolationConstant 18 * (cascadeConstant₂ N C₀ Q + Q)

/-- The first cascade constant is nonnegative. -/
theorem cascadeConstant₁_nonneg (N : ℕ) {C₀ Q : ℝ} (hC₀ : 0 ≤ C₀) (hQ : 0 ≤ Q) :
    0 ≤ cascadeConstant₁ N C₀ Q := by
  unfold cascadeConstant₁
  have := interpolationConstant_nonneg 18
  positivity

/-- The second cascade constant is nonnegative. -/
theorem cascadeConstant₂_nonneg (N : ℕ) {C₀ Q : ℝ} (hC₀ : 0 ≤ C₀) (hQ : 0 ≤ Q) :
    0 ≤ cascadeConstant₂ N C₀ Q := by
  unfold cascadeConstant₂
  have := interpolationConstant_nonneg 18
  have := cascadeConstant₁_nonneg N hC₀ hQ
  positivity

/-- The third cascade constant is nonnegative. -/
theorem cascadeConstant₃_nonneg (N : ℕ) {C₀ Q : ℝ} (hC₀ : 0 ≤ C₀) (hQ : 0 ≤ Q) :
    0 ≤ cascadeConstant₃ N C₀ Q := by
  unfold cascadeConstant₃
  have := interpolationConstant_nonneg 18
  have := cascadeConstant₂_nonneg N hC₀ hQ
  positivity

variable {N : ℕ}

private theorem cascade_step {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {x₀ : EuclideanSpace ℝ (Fin N)} {ρ σ : ℝ} (hσ : 0 < σ) (hρ : closedBall x₀ ρ ⊆ U)
    (k : ℕ) {A B : ℝ}
    (hA : ∀ y ∈ closedBall x₀ ρ, ‖iteratedFDeriv ℝ k F y‖ ≤ A)
    (hB : ∀ y ∈ closedBall x₀ ρ, ‖iteratedFDeriv ℝ (k + 18) F y‖ ≤ B) :
    ∀ y ∈ closedBall x₀ (ρ - σ ^ 6), ‖iteratedFDeriv ℝ (k + 1) F y‖ ≤
      (N : ℝ) ^ (k + 1) * interpolationConstant 18 * (A / σ ^ 6 + B * (σ ^ 6) ^ (18 - 1)) := by
  intro y hy
  have hr : 0 < σ ^ 6 := pow_pos hσ 6
  have hsub : closedBall y (σ ^ 6) ⊆ closedBall x₀ ρ := by
    intro z hz
    rw [mem_closedBall] at hz hy ⊢
    linarith [dist_triangle z y x₀]
  have h := norm_iteratedFDeriv_succ_le_of_interpolation (EuclideanSpace.basisFun (Fin N) ℝ)
    hU hF hr (hsub.trans hρ) k (M := 18) (by norm_num) (fun z hz => hA z (hsub hz))
    (fun z hz => hB z (hsub hz))
  rwa [Fintype.card_fin] at h

/-- **Interpolation cascade.** Let `0 < σ ≤ 1`, `F` smooth on an open set containing
`B̄(x₀, ρ)`, `|F| ≤ C₀ σ^20` on `B̄(x₀, ρ)` and `‖D^{k+18} F‖ ≤ Q σ^{-5(k+18)}` there for
`k ≤ 2`, with `C₀, Q ≥ 0`. Then on `B̄(x₀, ρ - 3 σ^6)`: `‖DF‖ ≤ E₁ σ^12`, `‖D²F‖ ≤ E₂ σ^6`
and `‖D³F‖ ≤ E₃`, with `E_i = cascadeConstant_i N C₀ Q`. -/
theorem norm_iteratedFDeriv_le_of_cascade {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {x₀ : EuclideanSpace ℝ (Fin N)} {ρ σ C₀ Q : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hC₀ : 0 ≤ C₀) (hQ : 0 ≤ Q) (hρ : closedBall x₀ ρ ⊆ U)
    (h0 : ∀ y ∈ closedBall x₀ ρ, |F y| ≤ C₀ * σ ^ 20)
    (hhigh : ∀ k ≤ 2, ∀ y ∈ closedBall x₀ ρ,
      ‖iteratedFDeriv ℝ (k + 18) F y‖ ≤ Q / σ ^ (5 * (k + 18))) :
    ∀ y ∈ closedBall x₀ (ρ - 3 * σ ^ 6),
      ‖iteratedFDeriv ℝ 1 F y‖ ≤ cascadeConstant₁ N C₀ Q * σ ^ 12 ∧
      ‖iteratedFDeriv ℝ 2 F y‖ ≤ cascadeConstant₂ N C₀ Q * σ ^ 6 ∧
      ‖iteratedFDeriv ℝ 3 F y‖ ≤ cascadeConstant₃ N C₀ Q := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hC := interpolationConstant_nonneg 18
  have hE₁ := cascadeConstant₁_nonneg N hC₀ hQ
  have hE₂ := cascadeConstant₂_nonneg N hC₀ hQ
  have hpow : ∀ m n : ℕ, m ≤ n → σ ^ n ≤ σ ^ m := fun m n hmn =>
    pow_le_pow_of_le_one hσ.le hσ1 hmn
  have hc1 : 0 ≤ (N : ℝ) ^ (0 + 1) * interpolationConstant 18 := by positivity
  have hc2 : 0 ≤ (N : ℝ) ^ (1 + 1) * interpolationConstant 18 := by positivity
  have hc3 : 0 ≤ (N : ℝ) ^ (2 + 1) * interpolationConstant 18 := by positivity
  -- step 0
  have s0 := cascade_step (N := N) hU hF hσ hρ 0 (A := C₀ * σ ^ 20)
    (fun y hy => by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact h0 y hy)
    (hhigh 0 (by norm_num))
  have b1 : ∀ y ∈ closedBall x₀ (ρ - σ ^ 6),
      ‖iteratedFDeriv ℝ 1 F y‖ ≤ cascadeConstant₁ N C₀ Q * σ ^ 12 := by
    intro y hy
    have e : C₀ * σ ^ 20 / σ ^ 6 + Q / σ ^ (5 * (0 + 18)) * (σ ^ 6) ^ (18 - 1) =
        C₀ * σ ^ 14 + Q * σ ^ 12 := by
      field_simp
      ring
    have hle : C₀ * σ ^ 14 + Q * σ ^ 12 ≤ (C₀ + Q) * σ ^ 12 := by
      nlinarith [mul_le_mul_of_nonneg_left (hpow 12 14 (by norm_num)) hC₀]
    calc ‖iteratedFDeriv ℝ 1 F y‖ ≤ _ := s0 y hy
      _ = (N : ℝ) ^ (0 + 1) * interpolationConstant 18 * (C₀ * σ ^ 14 + Q * σ ^ 12) := by
          rw [e]
      _ ≤ (N : ℝ) ^ (0 + 1) * interpolationConstant 18 * ((C₀ + Q) * σ ^ 12) :=
          mul_le_mul_of_nonneg_left hle hc1
      _ = cascadeConstant₁ N C₀ Q * σ ^ 12 := by unfold cascadeConstant₁; ring
  -- step 1
  have hρ1 : closedBall x₀ (ρ - σ ^ 6) ⊆ U :=
    (closedBall_subset_closedBall (by linarith [pow_pos hσ 6])).trans hρ
  have s1 := cascade_step (N := N) hU hF hσ hρ1 1 (A := cascadeConstant₁ N C₀ Q * σ ^ 12) b1
    (fun y hy => hhigh 1 (by norm_num) y
      ((closedBall_subset_closedBall (by linarith [pow_pos hσ 6])) hy))
  have b2 : ∀ y ∈ closedBall x₀ (ρ - σ ^ 6 - σ ^ 6),
      ‖iteratedFDeriv ℝ 2 F y‖ ≤ cascadeConstant₂ N C₀ Q * σ ^ 6 := by
    intro y hy
    have e : cascadeConstant₁ N C₀ Q * σ ^ 12 / σ ^ 6 + Q / σ ^ (5 * (1 + 18)) *
        (σ ^ 6) ^ (18 - 1) = cascadeConstant₁ N C₀ Q * σ ^ 6 + Q * σ ^ 7 := by
      field_simp
      ring
    have hle : cascadeConstant₁ N C₀ Q * σ ^ 6 + Q * σ ^ 7 ≤
        (cascadeConstant₁ N C₀ Q + Q) * σ ^ 6 := by
      nlinarith [mul_le_mul_of_nonneg_left (hpow 6 7 (by norm_num)) hQ]
    calc ‖iteratedFDeriv ℝ 2 F y‖ ≤ _ := s1 y hy
      _ = (N : ℝ) ^ (1 + 1) * interpolationConstant 18 *
          (cascadeConstant₁ N C₀ Q * σ ^ 6 + Q * σ ^ 7) := by rw [e]
      _ ≤ (N : ℝ) ^ (1 + 1) * interpolationConstant 18 *
          ((cascadeConstant₁ N C₀ Q + Q) * σ ^ 6) := mul_le_mul_of_nonneg_left hle hc2
      _ = cascadeConstant₂ N C₀ Q * σ ^ 6 := by unfold cascadeConstant₂; ring
  -- step 2
  have hρ2 : closedBall x₀ (ρ - σ ^ 6 - σ ^ 6) ⊆ U :=
    (closedBall_subset_closedBall (by linarith [pow_pos hσ 6])).trans hρ
  have s2 := cascade_step (N := N) hU hF hσ hρ2 2 (A := cascadeConstant₂ N C₀ Q * σ ^ 6) b2
    (fun y hy => hhigh 2 (by norm_num) y
      ((closedBall_subset_closedBall (by linarith [pow_pos hσ 6])) hy))
  have b3 : ∀ y ∈ closedBall x₀ (ρ - σ ^ 6 - σ ^ 6 - σ ^ 6),
      ‖iteratedFDeriv ℝ 3 F y‖ ≤ cascadeConstant₃ N C₀ Q := by
    intro y hy
    have e : cascadeConstant₂ N C₀ Q * σ ^ 6 / σ ^ 6 + Q / σ ^ (5 * (2 + 18)) *
        (σ ^ 6) ^ (18 - 1) = cascadeConstant₂ N C₀ Q + Q * σ ^ 2 := by
      field_simp
      ring
    have hle : cascadeConstant₂ N C₀ Q + Q * σ ^ 2 ≤ cascadeConstant₂ N C₀ Q + Q := by
      have : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσ1
      nlinarith
    calc ‖iteratedFDeriv ℝ 3 F y‖ ≤ _ := s2 y hy
      _ = (N : ℝ) ^ (2 + 1) * interpolationConstant 18 *
          (cascadeConstant₂ N C₀ Q + Q * σ ^ 2) := by rw [e]
      _ ≤ (N : ℝ) ^ (2 + 1) * interpolationConstant 18 *
          (cascadeConstant₂ N C₀ Q + Q) := mul_le_mul_of_nonneg_left hle hc3
      _ = cascadeConstant₃ N C₀ Q := by unfold cascadeConstant₃; ring
  intro y hy
  have hy1 : y ∈ closedBall x₀ (ρ - σ ^ 6) :=
    closedBall_subset_closedBall (by linarith [pow_pos hσ 6]) hy
  have hy2 : y ∈ closedBall x₀ (ρ - σ ^ 6 - σ ^ 6) :=
    closedBall_subset_closedBall (by linarith [pow_pos hσ 6]) hy
  have hy3 : y ∈ closedBall x₀ (ρ - σ ^ 6 - σ ^ 6 - σ ^ 6) :=
    closedBall_subset_closedBall (by linarith [pow_pos hσ 6]) hy
  exact ⟨b1 y hy1, b2 y hy2, b3 y hy3⟩

end RicciFlow.Analysis.Heat.InitialRegularityLocal
