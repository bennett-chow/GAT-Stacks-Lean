/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CircleConverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Arbitrarily small centered disk tests force nonnegative Levi value -/

open MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace Complex

variable {f : ℂ → ℝ}

/-- On a disk of radius r a strictly negative quarter Laplacian beats
the center value by at least δ times the radius squared, in the
direction opposite to the submean inequality. -/
theorem circle_deficit (hf : ContDiff ℝ ∞ f) {δ r : ℝ} (hr : 0 < r)
    (neg : ∀ z : ℂ, ‖z‖ < r → diskLevi f z < -δ)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] :
    (∫ i : Circle, f (r * (i : ℂ)) ∂ν) + δ * r ^ 2 ≤ f 0 := by
  let F := fun z : ℂ => f (r * z)
  let Q := fun z : ℂ => -(δ * r ^ 2) * ‖z‖ ^ 2
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_const.mul contDiff_id)
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.mul (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)
  have pos : ∀ z : ℂ, ‖z‖ < 1 → 0 < diskLevi (fun y => -F y + Q y) z := by
    intro z hz
    have small : ‖(r : ℂ) * z‖ < r := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr hz
    rw [diskLevi_add (f := fun y => -F y) (g := Q) hF.neg hQ, diskLevi_neg hF]
    unfold F Q
    rw [diskLevi_scale hf, diskLevi_norm_sq, norm_real, Real.norm_of_nonneg hr.le]
    linarith [mul_lt_mul_of_pos_left (neg _ small) (sq_pos_of_pos hr)]
  have bound := submean_of_diskLevi_pos (f := fun y => -F y + Q y) (hF.neg.add hQ) pos ν
  have ht : Continuous (fun i : Circle => F i) := hF.continuous.comp continuous_subtype_val
  have it : Integrable (fun i : Circle => F i) ν :=
    ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq : (fun i : Circle => -F i + Q i) = fun i : Circle => -F i + -(δ * r ^ 2) := by
    ext i
    simp [Q]
  have ineg : Integrable (fun i : Circle => -F i) ν := it.neg
  rw [eq, integral_add ineg (integrable_const _), integral_neg, integral_const,
    probReal_univ, one_smul] at bound
  simp only [F, Q, mul_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at bound
  linarith

/-- No differentiation under a circle integral is needed. If the
trace were negative, a strict deficit would occur on every sufficiently
small disk, including one of the test disks. -/
theorem diskLevi_nonneg_of_submean (hf : ContDiff ℝ ∞ f)
    (means : ∀ ε : ℝ, 0 < ε → ∃ (r : ℝ) (ν : Measure Circle),
      0 < r ∧ r < ε ∧ IsProbabilityMeasure ν ∧ ν.IsMulRightInvariant ∧
        f 0 ≤ ∫ i : Circle, f (r * (i : ℂ)) ∂ν) : 0 ≤ diskLevi f 0 := by
  by_contra! bad
  let δ := -diskLevi f 0 / 2
  have hd : 0 < δ := by unfold δ; linarith
  have less : diskLevi f 0 < -δ := by unfold δ; linarith
  obtain ⟨ε, he, small⟩ := Metric.mem_nhds_iff.mp
    ((continuous_diskLevi hf).continuousAt (gt_mem_nhds less))
  obtain ⟨r, ν, hr, re, hp, hi, avg⟩ := means ε he
  have neg (z : ℂ) (hz : ‖z‖ < r) : diskLevi f z < -δ :=
    small (mem_ball_zero_iff.mpr (hz.trans re))
  have cost := mul_pos hd (sq_pos_of_pos hr)
  linarith [circle_deficit hf hr neg ν]

end Complex
