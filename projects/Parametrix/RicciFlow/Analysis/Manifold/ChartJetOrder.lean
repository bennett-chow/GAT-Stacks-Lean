/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetObservation

/-!
# Order restriction in actual finite chart observation spaces

A continuous linear restriction forgets higher jets on the same cores. It
is nonexpansive and commutes with observing an actual finite-smooth function.
-/

set_option autoImplicit false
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
