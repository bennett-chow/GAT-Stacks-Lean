/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.GreedyCoverLayers

/-! Actual minimum-radius gaps in constructed greedy layers. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- The actual greedy construction gives minimum-radius separation whenever
later radii fit within half the earlier enlargement margin. -/
theorem TotallyBounded.exists_separated_greedy_cover_layers
    {X : Type*} [PseudoMetricSpace X] {A : Set X} (hA : TotallyBounded A)
    (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n) {δ : ℝ}
    (hscale : ∀ l k, l < k → 2 * (r k : ℝ) ≤ δ * r l) :
    ∃ T P : ℕ → Set X, T 0 = A ∧
      (∀ n, T n ⊆ A ∧ P n ⊆ T n ∧ (P n).Finite ∧
        IsSeparated (3 * r n) (P n) ∧ IsCover (3 * r n) (T n) (P n) ∧
        T (n + 1) = T n \ ⋃ z ∈ P n, ball z ((1 + δ) * (r n : ℝ))) ∧
      ∀ l k, ∀ z ∈ P l, ∀ w ∈ P k, (l ≠ k ∨ z ≠ w) →
        ∀ x ∈ closedBall z (r l), ∀ y ∈ closedBall w (r k),
          min (r l : ℝ) (r k) ≤ dist x y := by
  obtain ⟨T, P, hT, hdata, havoid⟩ := hA.exists_greedy_cover_layers r hr (1 + δ)
  have cross (l k : ℕ) (hlk : l < k) (z : X) (hz : z ∈ P l)
      (w : X) (hw : w ∈ P k) (x : X) (hx : x ∈ closedBall z (r l))
      (y : X) (hy : y ∈ closedBall w (r k)) : (r k : ℝ) ≤ dist x y := by
    have hc := havoid l k hlk z hz w hw
    have hs := hscale l k hlk
    have hzx : dist z x ≤ r l := by simpa only [mem_closedBall, dist_comm] using hx
    have hyw : dist y w ≤ r k := hy
    have ht := (dist_triangle z x w).trans (add_le_add le_rfl (dist_triangle x y w))
    rw [dist_comm w z] at hc
    nlinarith
  refine ⟨T, P, hT, hdata, ?_⟩
  intro l k z hz w hw hne x hx y hy
  rcases lt_trichotomy l k with hlk | rfl | hkl
  · exact (min_le_right _ _).trans (cross l k hlk z hz w hw x hx y hy)
  · have hzw : z ≠ w := hne.resolve_left (not_not.mpr rfl)
    have hs := (hdata l).2.2.2.1 hz hw hzw
    change (3 : ℝ≥0∞) * (r l : ℝ≥0∞) < edist z w at hs
    have hs' : ((3 * r l : ℝ≥0) : ℝ≥0∞) < edist z w := by
      simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using hs
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hs'
    have hsreal := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (3 * r l).coe_nonneg).mp hs'
    simp only [NNReal.coe_mul, NNReal.coe_ofNat] at hsreal
    have hzx : dist z x ≤ r l := by simpa only [mem_closedBall, dist_comm] using hx
    have hyw : dist y w ≤ r l := hy
    have ht := (dist_triangle z x w).trans (add_le_add le_rfl (dist_triangle x y w))
    rw [min_self]
    linarith
  · have hh := cross k l hkl w hw z hz y hy x hx
    rw [dist_comm y x] at hh
    exact (min_le_left _ _).trans hh
