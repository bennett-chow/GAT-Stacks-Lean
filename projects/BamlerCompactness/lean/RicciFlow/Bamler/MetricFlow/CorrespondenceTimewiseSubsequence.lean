/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceConvergentComparisons
import RicciFlow.Bamler.MetricFlow.CorrespondenceConvergenceTails
/-! # A conull uniform exhaustion from within-convergence -/
universe u v w
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}
/-- Convergence within a correspondence has a subsequence converging uniformly
on every member of an increasing conull exhaustion of good times, retaining J. -/
theorem exists_subsequence_decreasing_exceptional
    (C : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (φ : ℕ → ι) (j : ι)
    (hd : Tendsto (fun n => C.fDistanceWithin (φ n) j (μ (φ n)) (μ j) J) atTop (𝓝 0)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ E : ℕ → Set ℝ, Antitone E ∧
      (∀ N, NullMeasurableSet (E N) volume ∧ E N ⊆ A ∧ J ⊆ A \ E N) ∧
      Tendsto (fun N => volume (E N)) atTop (𝓝 0) ∧ volume (⋂ N, E N) = 0 ∧
      (∀ N, Tendsto (fun n => C.fDistanceWithin (φ (κ n)) j (μ (φ (κ n))) (μ j) (A \ E N))
        atTop (𝓝 0)) ∧
      ∀ t ∈ A \ ⋂ N, E N, Tendsto
        (fun n => C.fDistanceWithin (φ (κ n)) j (μ (φ (κ n))) (μ j) (J ∪ {t}))
          atTop (𝓝 0) := by
  let r (n : ℕ) : ℝ := (1 / 2) ^ n
  obtain ⟨κ, hκ, ⟨B⟩⟩ := C.exists_subsequence_comparisons_of_tendsto μ φ j hd r
    (fun n => pow_pos (by norm_num) n)
  have hr : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞ := by
    simp only [r, pow_right_comm (1 / 2 : ℝ) _ 2,
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (1 / 2) ^ 2)]
    exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
  have hr0 : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0) := by
    simpa only [r, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  exact ⟨κ, hκ, C.exists_decreasing_exceptional_of_comparisons μ (φ ∘ κ) j B hr hr0⟩
end Bamler.MetricFlow.Correspondence
