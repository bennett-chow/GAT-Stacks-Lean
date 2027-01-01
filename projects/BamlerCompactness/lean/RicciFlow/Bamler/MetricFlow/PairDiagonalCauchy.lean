/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Order.Filter.DiagonalPairwise
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
/-! # Diagonal intrinsic Cauchy extraction for increasing retained sets -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u
/-- Pairwise subsequence bounds with errors tending to zero and increasing
retained sets yield ONE strict subsequence intrinsically Cauchy for EVERY stage. -/
theorem exists_subsequence_increasing_cauchy_of_pairwise_extraction
    {A : Set ℝ} (P : ℕ → MetricFlowPair.{u} A) (J : ℕ → Set ℝ) (hJ : Monotone J)
    (e : ℕ → ENNReal) (he : Tendsto e atTop (𝓝 0))
    (hx : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ ∀ i j, fDistance (P (φ (ψ i))) (P (φ (ψ j))) (J k) ≤ e k) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧ ∀ k, ∀ ε : ℝ, 0 < ε →
      ∃ N, ∀ i ≥ N, ∀ j ≥ N,
        fDistance (P (δ i)) (P (δ j)) (J k) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hpair⟩ := Filter.exists_strictMono_diagonal_pairwise
    (fun k i j => fDistance (P i) (P j) (J k) ≤ e k) hx
  refine ⟨δ, hδ, ?_⟩
  intro k ε hε
  obtain ⟨n, hn, hkn⟩ := ((he.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).and
    (eventually_ge_atTop k)).exists
  refine ⟨n, fun i hi j hj => ?_⟩
  exact (fDistance_mono_retained _ _ (hJ hkn)).trans ((hpair n i hi j hj).trans hn.le)
end Bamler.MetricFlowPair
