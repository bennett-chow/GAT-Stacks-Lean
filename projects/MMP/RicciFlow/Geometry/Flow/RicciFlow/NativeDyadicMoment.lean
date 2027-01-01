/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBoxMass

/-! # Dyadic control of terminal heat means -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- A half-lag increment estimate and a terminal limit suffice.
The constant applies to all starting clocks. -/
def nativeDyadicMomentContract : Prop :=
  ∀ (a T C L : ℝ) (H : ℝ → ℝ), 0 ≤ C → Tendsto H (𝓝[<] T) (𝓝 L) →
    (∀ s ∈ Ioo a T, |H ((s + T) / 2) - H s| ≤ C * Real.sqrt (T - s)) →
    ∀ s ∈ Ioo a T, |H s - L| ≤ 4 * C * Real.sqrt (T - s)

private lemma sqrt_half_cost {q : ℝ} (hq : 0 ≤ q) :
    4 * Real.sqrt (q / 2) ≤ 3 * Real.sqrt q := by
  have h₁ := Real.sq_sqrt (show 0 ≤ q / 2 by positivity)
  have h₂ := Real.sq_sqrt hq
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, h₁, h₂]
  linarith only [hq]

/-- Keep a reserve proportional to the square root of the remaining
lag. This gives the same bound at every finite stage. -/
theorem native_dyadic_moment : nativeDyadicMomentContract := by
  intro a T C L H hC hL hstep s hs
  let t := fun i : ℕ => T - (T - s) * (1 / 2 : ℝ) ^ i
  have hq := sub_pos.mpr hs.2
  have ht (i : ℕ) : t i ∈ Ioo a T := by
    have hp : 0 < (T - s) * (1 / 2 : ℝ) ^ i := by positivity
    have he := mul_le_of_le_one_right hq.le
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := i))
    exact ⟨by unfold t; linarith only [he, hs.1], sub_lt_self _ hp⟩
  have hlim : Tendsto t atTop (𝓝[<] T) := by
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => (ht i).2⟩
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := T)).sub (hz.const_mul (T - s))
  have hbd (i : ℕ) : |H s - H (t i)| + 4 * C * Real.sqrt (T - t i) ≤
      4 * C * Real.sqrt (T - s) := by
    induction i with
    | zero => simp [t]
    | succ i ih =>
      have he : t (i + 1) = (t i + T) / 2 := by unfold t; rw [pow_succ]; ring
      have hr := sqrt_half_cost (sub_nonneg.mpr (ht i).2.le)
      rw [he, show T - (t i + T) / 2 = (T - t i) / 2 by ring]
      have hd := abs_sub_le (H s) (H (t i)) (H ((t i + T) / 2))
      rw [abs_sub_comm (H (t i))] at hd
      linarith only [hd, ih, hstep _ (ht i), mul_le_mul_of_nonneg_left hr hC]
  exact le_of_tendsto ((tendsto_const_nhds.sub (hL.comp hlim)).abs)
    (Eventually.of_forall fun i => (le_add_of_nonneg_right
      (show 0 ≤ 4 * C * Real.sqrt (T - t i) by positivity)).trans (hbd i))

end DifferentialGeometry.PDE.RicciFlow
end
