/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.IteratedCover

/-! Good-scale covering of the quantitative stratum from one cone chart per center. -/

noncomputable section

open Set
open scoped NNReal

universe u

namespace Metric

/-- A single buffered outer chart gives all required smaller based charts at one tolerance. -/
theorem HasBasedConeChart.restrict_factors {M : Type*} [MetricSpace M] {p : M}
    {j : ℕ} {ε ψ : ℝ} {A B r : ℝ≥0} (h : HasBasedConeChart j ε (A * r) p)
    (hε : 0 ≤ ε) (hψ : 0 ≤ ψ) (hB : 1 ≤ B) (hAB : 2 * B ≤ A)
    (hs : 3 * (ε * A) ≤ 1) (hd : 15 * (ε * A) ≤ ψ) :
    HasBasedConeChart j ψ (B * r) p := by
  have hu : (1 : ℝ) ≤ B := hB
  have hv : 2 * (B : ℝ) ≤ A := hAB
  have hs' : 3 * (ε * (A * r : ℝ≥0)) ≤ r := by
    change 3 * (ε * ((A : ℝ) * r)) ≤ r
    calc
      _ = (3 * (ε * A)) * r := by ring
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hs r.property
      _ = _ := one_mul _
  have hBr : (r : ℝ) ≤ (B * r : ℝ≥0) := le_mul_of_one_le_left r.property hu
  refine h.restrict hε ?_ (hs'.trans hBr) ?_
  · change (B : ℝ) * r + 3 * (ε * ((A : ℝ) * r)) ≤ (A : ℝ) * r
    exact (add_le_add_right hs' _).trans (by
      calc
        (B : ℝ) * r + r = (B + 1 : ℝ) * r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) r.property)
  · change 15 * (ε * ((A : ℝ) * r)) ≤ ψ * ((B : ℝ) * r)
    calc
      _ = (15 * (ε * A)) * r := by ring
      _ ≤ ψ * r := mul_le_mul_of_nonneg_right hd r.property
      _ ≤ _ := mul_le_mul_of_nonneg_left hBr hψ

/-- The good-scale covering lemma, with based pure-cone charts at a single larger scale.
For a center of the k-stratum, every subset of good centers in its original r-ball costs at most
(24/γ)^k open balls of radius γr, with all chosen centers in that subset. -/
theorem exists_good_scale_cover_tolerance (k : ℕ) (N : ℝ → ℕ) {γ η : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M : Type u) [MetricSpace M] [ProperSpace M] (p : M) (r : ℝ≥0),
      0 < r → r ≤ 1 → (∀ i ≤ k, ∀ s > 0, HasBallNet p (3 * ((4 ^ i * r : ℝ≥0) : ℝ))
        (s * ((4 ^ i * r : ℝ≥0) : ℝ)) (N s)) →
      ∀ U ⊆ closedBall p r, p ∈ quantitativeStratum k η r M →
      HasBasedConeChart 0 ε ((2 * 4 ^ (k + 1)) * r) p →
      (∀ q ∈ U, HasBasedConeChart 0 ε ((2 * 4 ^ (k + 1)) * r) q) →
      HasCenteredBallCover U (γ * r) ((24 / γ) ^ k) := by
  obtain ⟨δ, hδ, H⟩ := exists_iterated_axis_cover_tolerance.{u} k 0 N hγ hγ₁ (half_pos hη)
  let A : ℝ≥0 := 2 * 4 ^ (k + 1)
  have hA : (0 : ℝ) < A := by dsimp [A]; positivity
  let ε : ℝ := min (1 / (3 * (A : ℝ))) (δ / (15 * A))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hs : 3 * (ε * A) ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 3 * (A : ℝ))).mp
      (min_le_left _ _ : ε ≤ 1 / (3 * (A : ℝ)))]
  have hd : 15 * (ε * A) ≤ δ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 15 * (A : ℝ))).mp
      (min_le_right _ _ : ε ≤ δ / (15 * A))]
  refine ⟨ε, hε, ?_⟩
  intro M mM cM p r hr hr₁ hnet U hU hp hF hG
  have restrictChart (q : M) (hq : HasBasedConeChart 0 ε (A * r) q) (i : ℕ) (hi : i ≤ k) :
      HasBasedConeChart 0 δ (4 ^ (i + 1) * r) q := by
    apply hq.restrict_factors hε.le hδ.le (one_le_pow₀ (by norm_num)) ?_ hs hd
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  have hh := H M p r hr hnet U hU (restrictChart p hF k le_rfl)
    (fun i hi q hq => restrictChart q (hG q hq) i hi) (by
      intro h
      apply hp r ⟨le_rfl, hr₁⟩
      exact (by simpa using h : HasBasedConeChart (k + 1) (η / 2) r p).isQuantitativelySymmetric
        hr (by linarith))
  simpa using hh

end Metric
