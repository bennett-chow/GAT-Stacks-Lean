/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetTimeDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# C1 time regularity of actual finite chart observations

Joint finite regularity through one additional order gives a genuine C1 curve
in the retained observation space on the original open time domain.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- The actual finite observation curve is C1, with only one extra order of
joint regularity and on the original open time domain. -/
theorem contDiffOn_one_finiteChartJetCurve {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) {T : Set ℝ} (hT : IsOpen T)
    (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (m + 1 : ℕ)
      (Function.uncurry f) (T ×ˢ univ)) :
    ContDiffOn ℝ 1 (finiteChartJetCurve K m T f (hf.of_le (by simp))) T := by
  have hd (t : ℝ) (ht : t ∈ T) := hasDerivAt_finiteChartJetCurve K m hT f hf ht
  have hc := continuousOn_finiteChartJetCurve K m T
    (fun r x => deriv (fun u => f u x) r) (contMDiffOn_time_derivative hT m hf)
  rw [contDiffOn_one_iff_derivWithin hT.uniqueDiffOn]
  refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
  apply hc.congr
  intro t ht
  exact (hd t ht).hasDerivWithinAt.derivWithin (hT.uniqueDiffOn t ht)

end ChartedSpace
