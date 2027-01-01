/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.FiniteSampledEnergyCost
import CheegerColdingNaber.MeasureTheory.InnerOuterPowerGrowth

/-! Actual finite clipped-slope costs from the quantitative cover data. -/
noncomputable section
open Set Metric MeasureTheory Function
open scoped BigOperators
namespace MeasureTheory

/-- Clipping the perturbed local slope by the global Lipschitz constant
retains a small quadratic error even when the supplied local bound exceeds
that global constant. -/
theorem min_sq_le_sq_add_slope_error {A k χ : ℝ}
    (hA : 0 ≤ A) (hk : 0 ≤ k) (hχ : 0 ≤ χ) :
    min A (k + χ) ^ 2 ≤ k ^ 2 + 2 * A * χ + χ ^ 2 := by
  have hc : 0 ≤ min A (k + χ) := le_min hA (add_nonneg hk hχ)
  by_cases hka : k ≤ A
  · have hs := mul_self_le_mul_self hc (min_le_right A (k + χ))
    nlinarith [mul_nonneg (sub_nonneg.mpr hka) hχ]
  · have hs := mul_self_le_mul_self hc (min_le_left A (k + χ))
    have hAk : A ≤ k := (not_le.mp hka).le
    nlinarith [mul_nonneg hA hχ, sq_nonneg χ]

/-- Disjoint balls with controlled radius ratios and actual squared-slope
mean oscillation bound the finite local energy cost by the global integral.
The dependence on the radius ratio is retained explicitly. -/
theorem sum_clipped_slope_ball_cost_le_integral
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (K : X → ℝ) (d : ℕ)
    (hKI : Integrable (fun x => K x ^ 2) μ) (z : ι → X) (r R : ι → ℝ)
    {A χ ψ Λ S : ℝ} (hA : 0 ≤ A) (hχ : 0 ≤ χ) (hψ : 0 ≤ ψ) (hΛ : 0 ≤ Λ)
    (hK : ∀ j, 0 ≤ K (z j)) (hr : ∀ j, 0 < r j) (hrR : ∀ j, r j ≤ R j)
    (hscale : ∀ j, R j ≤ Λ * r j) (hS : ∀ j, 3 * R j < S)
    (hcomp : ∀ j, ∀ a b : ℝ, 0 < a → a ≤ b → b < S →
      μ (closedBall (z j) b) ≤ ENNReal.ofReal ((b / a) ^ d) *
        μ (closedBall (z j) a))
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ closedBall (z j) (r j),
      ∀ y ∈ closedBall (z k) (r k), min (r j) (r k) ≤ dist x y)
    (hmean : ∀ j, (⨍ x in closedBall (z j) (3 * R j),
      |K x ^ 2 - K (z j) ^ 2| ∂μ) ≤ ψ) :
    (∑ j, min A (K (z j) + χ) ^ 2 * μ.real (ball (z j) (r j))) ≤
      ∫ x, K x ^ 2 ∂μ + (ψ * (3 * Λ) ^ d + (2 * A * χ + χ ^ 2)) * μ.real univ := by
  have hdis : Pairwise (Disjoint on fun j => ball (z j) (r j)) := by
    intro j k hjk
    change Disjoint (ball (z j) (r j)) (ball (z k) (r k))
    rw [disjoint_left]
    intro x hx hy
    have hh := hsep j k hjk x (ball_subset_closedBall hx) x (ball_subset_closedBall hy)
    rw [dist_self] at hh
    exact (not_le_of_gt (lt_min (hr j) (hr k))) hh
  apply sum_sampled_energy_le_integral μ hKI (fun x => sq_nonneg (K x))
    (fun j => ball (z j) (r j)) (fun j => closedBall (z j) (3 * R j))
    (fun _ => isOpen_ball.measurableSet) hdis
    (fun j => ball_subset_closedBall.trans (closedBall_subset_closedBall (by
      have hh := (hr j).trans_le (hrR j)
      linarith [hrR j])))
    (fun j => K (z j) ^ 2) (fun j => min A (K (z j) + χ) ^ 2)
    hψ (by positivity) (by positivity) hmean
  · intro j
    exact closedBall_triple_le_radius_ratio_ball μ (z j) d
      (hcomp j) (hr j) (hrR j) (hscale j) (hS j)
  · intro j
    simpa only [add_assoc] using min_sq_le_sq_add_slope_error hA (hK j) hχ
end MeasureTheory
