/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.LipschitzFamilyCompactness

/-! Simultaneous function limits through the same varying isometric embeddings. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal

/-- Compactness of bounded scalar Lipschitz functions on varying spaces,
expressed through the same isometric embeddings into one compact ambient space. -/
theorem exists_lipschitz_family_limit_subseq_of_isometric_embeddings
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {ι : Type*} [Countable ι]
    {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    (e : ∀ n, X n → Z) (he : ∀ n, Isometry (e n))
    (f : ∀ n, ι → X n → ℝ) {K : ι → ℝ≥0}
    (hf : ∀ n j, LipschitzWith (K j) (f n j))
    {B : ι → ℝ} (hB : ∀ j, 0 ≤ B j) (hb : ∀ n j x, |f n j x| ≤ B j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ι → Z → ℝ,
      (∀ j, LipschitzWith (K j) (g j)) ∧ (∀ j z, |g j z| ≤ B j) ∧
      ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : X (φ n),
        |f (φ n) j x - g j (e (φ n) x)| < ε := by
  choose G hG hbG heq using fun n j =>
    (he n).exists_lipschitz_extension_real_of_abs_le (hf n j) (hB j) (hb n j)
  obtain ⟨φ, hφ, g, hg, hbg, ht⟩ :=
    exists_tendstoUniformly_subseq_of_lipschitz_family hG hbG
  refine ⟨φ, hφ, g, hg, hbg, fun j ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp (ht j) ε hε] with n hn
  intro x
  simpa only [Real.dist_eq, heq, abs_sub_comm] using hn (e (φ n) x)
