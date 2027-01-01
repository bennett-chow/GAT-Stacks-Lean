/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetSub

/-!
# Comparing finite orders on the same actual chart cores

For one actual function and one fixed core family, the higher-order observation
contains every lower-order derivative. No norm-equivalence constant is needed.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Forgetting higher actual jets decreases the norm on the same compact cores. -/
theorem norm_finiteChartJetObservation_le_of_order_le {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) {m n : ℕ} (hmn : m ≤ n)
    (φ : M → ℝ) (hm : ContMDiff I 𝓘(ℝ, ℝ) m φ) (hn : ContMDiff I 𝓘(ℝ, ℝ) n φ) :
    ‖finiteChartJetObservation K m φ hm‖ ≤ ‖finiteChartJetObservation K n φ hn‖ := by
  apply (norm_finiteChartJetObservation_le_iff K m φ hm (norm_nonneg _)).mpr
  intro i x hx q hq
  exact norm_iteratedFDeriv_le_finiteChartJetObservation K n φ hn i x hx q (hq.trans hmn)

/-- The same contraction applies to differences of actual observations. -/
theorem norm_sub_finiteChartJetObservation_le_of_order_le {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) {m n : ℕ} (hmn : m ≤ n)
    (φ ψ : M → ℝ) (hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ) (hψm : ContMDiff I 𝓘(ℝ, ℝ) m ψ)
    (hφn : ContMDiff I 𝓘(ℝ, ℝ) n φ) (hψn : ContMDiff I 𝓘(ℝ, ℝ) n ψ) :
    ‖finiteChartJetObservation K m φ hφm - finiteChartJetObservation K m ψ hψm‖ ≤
      ‖finiteChartJetObservation K n φ hφn - finiteChartJetObservation K n ψ hψn‖ := by
  rw [← finiteChartJetObservation_sub, ← finiteChartJetObservation_sub]
  exact norm_finiteChartJetObservation_le_of_order_le K hmn (φ - ψ)
    (hφm.sub hψm) (hφn.sub hψn)

end ChartedSpace
