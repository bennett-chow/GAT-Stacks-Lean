/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.GreedyCoverLayers

/-! Center inequalities that remain valid in an ambient realization. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- Actual greedy layers retain a center-distance bound by the two radii
plus their minimum. Unlike a gap stated only between relative balls, this
bound transports directly through an isometric embedding into an ambient space. -/
theorem TotallyBounded.exists_greedy_center_separated_layers
    {X : Type*} [PseudoMetricSpace X] {A : Set X} (hA : TotallyBounded A)
    (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n) {δ : ℝ}
    (hscale : ∀ l k, l < k → 2 * (r k : ℝ) ≤ δ * r l) :
    ∃ T P : ℕ → Set X, T 0 = A ∧
      (∀ n, T n ⊆ A ∧ P n ⊆ T n ∧ (P n).Finite ∧
        IsSeparated (3 * r n) (P n) ∧ IsCover (3 * r n) (T n) (P n) ∧
        T (n + 1) = T n \ ⋃ z ∈ P n, ball z ((1 + δ) * (r n : ℝ))) ∧
      ∀ l k, ∀ z ∈ P l, ∀ w ∈ P k, (l ≠ k ∨ z ≠ w) →
        (r l : ℝ) + r k + min (r l : ℝ) (r k) ≤ dist z w := by
  obtain ⟨T, P, hT, hdata, havoid⟩ := hA.exists_greedy_cover_layers r hr (1 + δ)
  have cross (l k : ℕ) (hlk : l < k) (z : X) (hz : z ∈ P l)
      (w : X) (hw : w ∈ P k) : (r l : ℝ) + r k + r k ≤ dist z w := by
    have hc := havoid l k hlk z hz w hw
    have hs := hscale l k hlk
    rw [dist_comm w z] at hc
    nlinarith
  refine ⟨T, P, hT, hdata, ?_⟩
  intro l k z hz w hw hne
  rcases lt_trichotomy l k with hlk | rfl | hkl
  · have hh := cross l k hlk z hz w hw
    linarith [min_le_right (r l : ℝ) (r k)]
  · have hzw : z ≠ w := hne.resolve_left (not_not.mpr rfl)
    have hs := (hdata l).2.2.2.1 hz hw hzw
    change (3 : ℝ≥0∞) * (r l : ℝ≥0∞) < edist z w at hs
    have hs' : ((3 * r l : ℝ≥0) : ℝ≥0∞) < edist z w := by
      simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using hs
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hs'
    have hsreal := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (3 * r l).coe_nonneg).mp hs'
    simp only [NNReal.coe_mul, NNReal.coe_ofNat] at hsreal
    rw [min_self]
    linarith
  · have hh := cross k l hkl w hw z hz
    rw [dist_comm w z] at hh
    linarith [min_le_left (r l : ℝ) (r k)]

/-- Center-distance inequalities give gaps between full ambient balls after
any isometric embedding, even when the original space is only a subspace. -/
theorem Isometry.ambient_ball_gap_of_center_bound
    {X Z ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
    {e : X → Z} (he : Isometry e) (z : ι → X) (r : ι → ℝ) (d : ι → ι → ℝ)
    (hcenter : ∀ j k, j ≠ k → r j + r k + d j k ≤ dist (z j) (z k)) :
    ∀ j k, j ≠ k → ∀ x ∈ closedBall (e (z j)) (r j),
      ∀ y ∈ closedBall (e (z k)) (r k), d j k ≤ dist x y := by
  intro j k hjk x hx y hy
  have hh := hcenter j k hjk
  rw [← he.dist_eq] at hh
  have hzx : dist (e (z j)) x ≤ r j := by simpa only [mem_closedBall, dist_comm] using hx
  have hyw : dist y (e (z k)) ≤ r k := hy
  have ht := (dist_triangle (e (z j)) x (e (z k))).trans
    (add_le_add le_rfl (dist_triangle x y (e (z k))))
  linarith
