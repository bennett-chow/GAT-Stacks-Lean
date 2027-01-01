/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscVolumeSpeed

/-! # The adapted divisor factors -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Logarithmic size of the adapted density relative to a
reference volume. The factors r are squared norms, and the
exponents may have either sign. -/
def nativeDiscDivisorSizeContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (r a : ι → ℝ) (W K : ℝ),
    (∀ i, r i ∈ Ioc (0 : ℝ) 1) → (∀ i, |a i| ≤ K) →
    0 < W → |Real.log W| ≤ K →
    let R := ∏ i, r i
    let L := 1 - Real.log R
    let F := W * ∏ i, (r i) ^ (a i)
    R ∈ Ioc (0 : ℝ) 1 ∧ 1 ≤ L ∧ 0 < F ∧ |Real.log F| ≤ K * L

/-- Bound each signed discrepancy by the same absolute
constant. No minimum of the individual norms is taken. -/
theorem native_disc_divisor_size : nativeDiscDivisorSizeContract := by
  intro ι _ r a W K hr ha hw hk R L F
  have hR : R ∈ Ioc (0 : ℝ) 1 :=
    ⟨Finset.prod_pos (fun i _ => (hr i).1),
      Finset.prod_le_one₀ (fun i _ => (hr i).1.le) (fun i _ => (hr i).2)⟩
  have hp (i) := Real.rpow_pos_of_pos (hr i).1 (a i)
  have hd : 0 < ∏ i, (r i) ^ (a i) := Finset.prod_pos fun i _ => hp i
  refine ⟨hR, by unfold L; linarith only [Real.log_nonpos hR.1.le hR.2], mul_pos hw hd, ?_⟩
  unfold F
  rw [Real.log_mul hw.ne' hd.ne', Real.log_prod (fun i _ => (hp i).ne')]
  calc
    _ ≤ |Real.log W| + ∑ i, |Real.log (r i ^ a i)| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ K + ∑ i, K * (-Real.log (r i)) := by
      refine add_le_add hk (Finset.sum_le_sum fun i _ => ?_)
      have h := Real.log_nonpos (hr i).1.le (hr i).2
      rw [Real.log_rpow (hr i).1, abs_mul, abs_of_nonpos h]
      exact mul_le_mul_of_nonneg_right (ha i) (neg_nonneg.mpr h)
    _ = K * L := by
      unfold L R
      rw [← Finset.mul_sum, Finset.sum_neg_distrib, Real.log_prod (fun i _ => (hr i).1.ne')]
      ring

end DifferentialGeometry.PDE.RicciFlow
end
