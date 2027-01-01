/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.GreedyBallCover

/-! Geometric scales chosen before the later sampling tolerance. -/
noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal

/-- The constructive separated covering estimate at prescribed geometric
scales. The positive radius ratio depends only on the enlargement and the
number of layers, independently of the initial radius. -/
theorem TotallyBounded.exists_geometric_greedy_cover
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hA : TotallyBounded A) (μ : Measure X) [IsFiniteMeasure μ]
    {r₀ δ : ℝ≥0} (hr₀ : 0 < r₀) (hδ : 0 < δ) (hδone : δ ≤ 1)
    {C ω : ℝ} (hC : 0 ≤ C) (hω : 0 ≤ ω)
    (hgrowth : ∀ n, ∀ z ∈ A,
      μ.real (ball z (4 * ((r₀ * (δ / 4) ^ n : ℝ≥0) : ℝ))) ≤
        C * μ.real (ball z (r₀ * (δ / 4) ^ n)))
    (hcollar : ∀ n, ∀ z ∈ A,
      μ.real (ball z ((1 + (δ : ℝ)) * ((r₀ * (δ / 4) ^ n : ℝ≥0) : ℝ)) \
        ball z (r₀ * (δ / 4) ^ n)) ≤
          ω * μ.real (ball z (r₀ * (δ / 4) ^ n))) :
    ∃ P : ℕ → Set X,
      (∀ n, P n ⊆ A ∧ (P n).Finite) ∧
      (∀ l k, ∀ z ∈ P l, ∀ w ∈ P k, (l ≠ k ∨ z ≠ w) →
        ∀ x ∈ closedBall z (r₀ * (δ / 4) ^ l),
        ∀ y ∈ closedBall w (r₀ * (δ / 4) ^ k),
          min ((r₀ * (δ / 4) ^ l : ℝ≥0) : ℝ)
            ((r₀ * (δ / 4) ^ k : ℝ≥0) : ℝ) ≤ dist x y) ∧
      ∀ N : ℕ, 0 < N →
        0 < (δ / 4) ^ N ∧
        (∀ n < N, (δ / 4) ^ N * r₀ ≤ r₀ * (δ / 4) ^ n ∧
          r₀ * (δ / 4) ^ n ≤ r₀) ∧
        μ.real (A \ ⋃ n ∈ Finset.range N, ⋃ z ∈ P n,
          ball z (r₀ * (δ / 4) ^ n)) ≤ (C / (N : ℝ) + ω) * μ.real univ := by
  have hq : δ / 4 ≤ (1 : ℝ≥0) := by linarith
  have hqpos : (0 : ℝ≥0) < δ / 4 := by positivity
  have hr (n : ℕ) : 0 < r₀ * (δ / 4) ^ n := mul_pos hr₀ (pow_pos hqpos n)
  have hscale (l k : ℕ) (hlk : l < k) :
      2 * ((r₀ * (δ / 4) ^ k : ℝ≥0) : ℝ) ≤
        (δ : ℝ) * ((r₀ * (δ / 4) ^ l : ℝ≥0) : ℝ) := by
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_right_of_le_one' hq (Nat.succ_le_of_lt hlk)) hr₀.le
    have hp' : ((r₀ * (δ / 4) ^ k : ℝ≥0) : ℝ) ≤
        ((r₀ * (δ / 4) ^ (l + 1) : ℝ≥0) : ℝ) := by exact_mod_cast hp
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      pow_succ] at hp' ⊢
    have hnon : 0 ≤ (r₀ : ℝ) * ((δ : ℝ) / 4) ^ l * δ := by positivity
    nlinarith
  obtain ⟨P, hP, hgap, hmass⟩ := hA.exists_greedy_ball_cover_mass μ
    (fun n => r₀ * (δ / 4) ^ n) hr hC hω hscale hgrowth hcollar
  refine ⟨P, hP, hgap, ?_⟩
  intro N hN
  refine ⟨pow_pos hqpos N, ?_, hmass N hN⟩
  intro n hn
  constructor
  · simpa only [mul_comm r₀] using
      mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one' hq hn.le) hr₀.le
  · exact mul_le_of_le_one_right hr₀.le (pow_le_one₀ (by positivity) hq)
