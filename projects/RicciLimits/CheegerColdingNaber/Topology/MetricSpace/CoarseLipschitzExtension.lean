/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.FiniteSeparatedNet
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Local extension with a smaller constant from finite-scale slope bounds. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- A bound on slopes only for pairs farther apart than a positive scale
produces a globally Lipschitz approximation with that smaller constant. The
actual finite sampling set is both separated and a net, and the approximation
agrees with the original function at every sample. -/
theorem LipschitzWith.exists_coarse_lipschitz_extension
    {Z : Type*} [PseudoMetricSpace Z] {F : Z → ℝ} {A K ε : ℝ≥0}
    (hF : LipschitzWith A F) {S : Set Z} (hS : TotallyBounded S) (hε : 0 < ε)
    (hcoarse : ∀ x ∈ S, ∀ y ∈ S, (ε : ℝ) < dist x y →
      |F x - F y| ≤ (K : ℝ) * dist x y) :
    ∃ (N : Set Z) (G : Z → ℝ), N ⊆ S ∧ N.Finite ∧ IsSeparated ε N ∧ IsCover ε S N ∧
      LipschitzWith K G ∧ EqOn G F N ∧
      ∀ x ∈ S, |G x - F x| ≤ ((A : ℝ) + K) * ε := by
  obtain ⟨N, hNS, hNfin, hNsep, hNcover⟩ := hS.exists_finite_separated_cover hε
  have hFN : LipschitzOnWith K F N := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    by_cases hxy : x = y
    · subst y
      simp
    · have heps : (ε : ℝ) < dist x y := by
        have hh : (ε : ℝ≥0∞) < edist x y := hNsep hx hy hxy
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hh
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε.coe_nonneg |>.mp hh
      simpa only [Real.dist_eq] using hcoarse x (hNS hx) y (hNS hy) heps
  obtain ⟨G, hG, heq⟩ := hFN.extend_real
  refine ⟨N, G, hNS, hNfin, hNsep, hNcover, hG, heq.symm, ?_⟩
  intro x hx
  obtain ⟨w, hw, hdist⟩ := hNcover hx
  have hd : dist x w ≤ ε := by
    change edist x w ≤ (ε : ℝ≥0∞) at hdist
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hdist
    exact (ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg).mp hdist
  have hg : |G x - G w| ≤ (K : ℝ) * dist x w := by
    simpa only [Real.dist_eq] using hG.dist_le_mul x w
  have hf : |F w - F x| ≤ (A : ℝ) * dist x w := by
    simpa only [Real.dist_eq, dist_comm w x] using hF.dist_le_mul w x
  calc
    |G x - F x| ≤ |G x - G w| + |G w - F x| := abs_sub_le _ _ _
    _ = |G x - G w| + |F w - F x| := by rw [← heq hw]
    _ ≤ (K : ℝ) * dist x w + (A : ℝ) * dist x w := add_le_add hg hf
    _ = ((A : ℝ) + K) * dist x w := by ring
    _ ≤ ((A : ℝ) + K) * ε := mul_le_mul_of_nonneg_left hd (by positivity)
