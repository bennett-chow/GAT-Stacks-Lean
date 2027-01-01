/-
Copyright (c) 2026 Bennett Chow, Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted), Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetSub
import RicciFlow.Analysis.Manifold.ChartJetObservation

/-!
# Comparing finite orders on the same actual chart cores

For one actual function and one fixed core family, the higher-order observation
contains every lower-order derivative. No norm-equivalence constant is needed.

## Order restriction in actual finite chart observation spaces

A continuous linear restriction forgets higher jets on the same cores. It
is nonexpansive and commutes with observing an actual finite-smooth function.

## Provenance
This path was added independently on two lineages. The first part is the
main lineage text; the second part is the KernelFoundations text at
the earlier revision. The two parts share no declaration name, and each keeps its own
section, namespace and variables.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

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

end

noncomputable section
open Set
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Forget higher orders without changing any retained compact core. -/
def finiteChartJetRestrict {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    {m n : ℕ} (hmn : m ≤ n) : FiniteChartJetSpace K n →L[ℝ] FiniteChartJetSpace K m where
  toFun F i q := F i ⟨q.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro q
    exact (continuous_apply (⟨q.val, by omega⟩ : Fin (n + 1))).comp (continuous_apply i)

/-- Order restriction is nonexpansive in the existing finite observation norms. -/
theorem norm_finiteChartJetRestrict_le {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) {m n : ℕ} (hmn : m ≤ n)
    (F : FiniteChartJetSpace K n) : ‖finiteChartJetRestrict K hmn F‖ ≤ ‖F‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg F)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg F)).mpr
  intro q
  exact (norm_le_pi_norm (F i) ⟨q.val, by omega⟩).trans (norm_le_pi_norm F i)

variable [I.Boundaryless] [IsManifold I ∞ M]

/-- Restriction sends an actual higher-order observation to its actual lower-order one. -/
theorem finiteChartJetRestrict_observation {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) {m n : ℕ} (hmn : m ≤ n)
    (φ : M → ℝ) (hm : ContMDiff I 𝓘(ℝ, ℝ) m φ) (hn : ContMDiff I 𝓘(ℝ, ℝ) n φ) :
    finiteChartJetRestrict K hmn (finiteChartJetObservation K n φ hn) =
      finiteChartJetObservation K m φ hm := rfl

/-- The same compact cores give monotone actual finite-order norms. -/
theorem norm_finiteChartJetObservation_mono {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) {m n : ℕ} (hmn : m ≤ n)
    (φ : M → ℝ) (hm : ContMDiff I 𝓘(ℝ, ℝ) m φ) (hn : ContMDiff I 𝓘(ℝ, ℝ) n φ) :
    ‖finiteChartJetObservation K m φ hm‖ ≤ ‖finiteChartJetObservation K n φ hn‖ := by
  rw [← finiteChartJetRestrict_observation K hmn φ hm hn]
  exact norm_finiteChartJetRestrict_le K hmn _

end ChartedSpace

end
