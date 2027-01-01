/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Series.MonotoneDifferences
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-! Summation of the geometrically damped scale errors in the transformation
estimate. The exact factor is `(1-q)⁻¹`; summability is proved, not assumed for
the accumulated sequence. -/

noncomputable section
open Finset
open scoped BigOperators

namespace Real

/-- The accumulated contribution of all larger scales, damped once per scale. -/
def geometricAccumulation (q : ℝ) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), e i * q ^ (n - i)

theorem hasSum_geometricAccumulation {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i) (hs : Summable e) :
    HasSum (geometricAccumulation q e) ((∑' i, e i) / (1 - q)) := by
  have hen : Summable (fun i => ‖e i‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (he _)] using hs
  have hqn : Summable (fun i : ℕ => ‖q ^ i‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq _)] using
      (summable_geometric_of_lt_one hq hq₁)
  unfold geometricAccumulation
  convert hasSum_sum_range_mul_of_summable_norm hen hqn using 1
  rw [(hasSum_geometric_of_lt_one hq hq₁).tsum_eq, div_eq_mul_inv]

/-- Bounded monotone input gives a summable accumulated error and an exact
uniform bound on its total mass. The geometric PDE estimate feeding it remains
a separate premise when this lemma is applied to CJN's Hessian energy. -/
theorem geometricAccumulation_differences_bound {q B : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {f : ℕ → ℝ} (hf : Monotone f) (hB : ∀ i, f i ≤ B) :
    Summable (geometricAccumulation q (fun i => f (i + 1) - f i)) ∧
      (∑' n, geometricAccumulation q (fun i => f (i + 1) - f i) n) ≤
        (B - f 0) / (1 - q) := by
  have h := hasSum_geometricAccumulation hq hq₁
    (fun i => sub_nonneg.mpr (hf (Nat.le_succ i))) (hf.summable_nat_differences hB)
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  exact div_le_div_of_nonneg_right (hf.tsum_nat_differences_le hB) (sub_nonneg.mpr hq₁.le)

end Real
