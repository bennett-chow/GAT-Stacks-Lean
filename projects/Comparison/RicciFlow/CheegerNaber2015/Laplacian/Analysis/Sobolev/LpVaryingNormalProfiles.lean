/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.LpNormalCompositionLimit
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Dominated L2 convergence of canonical normal compositions on arbitrary measure spaces. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Normal profile convergence also holds for scalar inputs converging in L2. -/
theorem tendsto_compLp_of_normal_profiles_and_inputs
    {L : ℝ≥0} {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hφ : ∀ n, LipschitzWith L (φ n)) (hφ0 : ∀ n, φ n 0 = 0)
    (hψ : LipschitzWith L ψ) (hψ0 : ψ 0 = 0)
    (hlim : ∀ t, Tendsto (fun n => φ n t) atTop (𝓝 (ψ t)))
    {U : ℕ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} (hU : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => (hφ n).compLp (hφ0 n) (U n)) atTop (𝓝 (hψ.compLp hψ0 u)) := by
  have hfixed := tendsto_compLp_of_normal_profiles hφ hφ0 hψ hψ0 hlim u
  have hnorm : Tendsto (fun n => ‖(hφ n).compLp (hφ0 n) (U n) -
      (hφ n).compLp (hφ0 n) u‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (hφ n).norm_compLp_sub_le (hφ0 n) (U n) u)
    simpa only [sub_self, norm_zero, mul_zero] using (hU.sub_const u).norm.const_mul (L : ℝ)
  have hsub := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa only [sub_add_cancel, zero_add] using hsub.add hfixed
end MeasureTheory
