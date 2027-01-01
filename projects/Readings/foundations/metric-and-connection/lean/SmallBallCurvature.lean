/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The first scalar correction to the volume of a three-dimensional ball

In signed height and longitude on the unit sphere we average the actual
quadratic form with three prescribed eigenvalues. Radial integration
propagates the first polar density correction and its uniform error.
The round sphere provides an exact check at every radius before its cut
point. Euclidean and antipodal shells give the volume comparison at infinity.
-/

noncomputable section

open Set MeasureTheory
open scoped Real Interval ENNReal

namespace RicciFlow.SmallBallCurvature

/-- Directional Ricci curvature in signed height and longitude, in an
orthonormal eigenbasis with eigenvalues `a`, `b`, and `c`. -/
def directionalRicci (a b c s φ : ℝ) : ℝ :=
  (a * (1 - s ^ 2)) * Real.cos φ ^ 2 +
    (b * (1 - s ^ 2)) * Real.sin φ ^ 2 + c * s ^ 2

private theorem longitude_integral (a b c s : ℝ) :
    (∫ φ in 0..2 * Real.pi, directionalRicci a b c s φ) =
      Real.pi * (a + b) + (Real.pi * (2 * c - a - b)) * s ^ 2 := by
  unfold directionalRicci
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_cos_sq, integral_sin_sq]
  · simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero,
      zero_mul, mul_zero, sub_zero, zero_add, smul_eq_mul]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The integral of the directional Ricci curvature over the full normal
unit sphere is four pi times one third of its trace. -/
theorem spherical_ricci_integral (a b c : ℝ) :
    (∫ s in (-1 : ℝ)..1, ∫ φ in 0..2 * Real.pi, directionalRicci a b c s φ) =
      4 * Real.pi / 3 * (a + b + c) := by
  simp only [longitude_integral]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow]
  · norm_num [smul_eq_mul]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem radial_model_integral (R r : ℝ) :
    (∫ t in 0..r, 4 * Real.pi * (t ^ 2 - (R / 18) * t ^ 4)) =
      (4 * Real.pi * r ^ 3 / 3) * (1 - (R / 30) * r ^ 2) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · norm_num
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Once the angular polar-density error is bounded by four pi times
`C t⁵`, the normalized ball-volume error is at most `C r³ / 2`. -/
theorem normalized_ball_remainder {R C r : ℝ} (hr : 0 < r) (area : ℝ → ℝ)
    (harea : IntervalIntegrable area volume 0 r)
    (hmodel : ∀ t ∈ Icc 0 r,
      |area t - 4 * Real.pi * (t ^ 2 - (R / 18) * t ^ 4)| ≤ 4 * Real.pi * C * t ^ 5) :
    |(∫ t in 0..r, area t) / (4 * Real.pi * r ^ 3 / 3) -
      (1 - (R / 30) * r ^ 2)| ≤ C * r ^ 3 / 2 := by
  let f := fun t : ℝ => 4 * Real.pi * (t ^ 2 - (R / 18) * t ^ 4)
  let e := fun t : ℝ => (4 * Real.pi * C) * t ^ 5
  have hf : IntervalIntegrable f volume 0 r := by
    apply Continuous.intervalIntegrable
    dsimp [f]
    fun_prop
  have he : IntervalIntegrable e volume 0 r := by
    apply Continuous.intervalIntegrable
    dsimp [e]
    fun_prop
  have herr : ∫ t in 0..r, e t = (4 * Real.pi * C) * r ^ 6 / 6 := by
    dsimp only [e]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have hupper := intervalIntegral.integral_mono_on hr.le (harea.sub hf) he
    (fun t ht => (abs_le.mp (hmodel t ht)).2)
  have hlower := intervalIntegral.integral_mono_on hr.le he.neg (harea.sub hf)
    (fun t ht => (abs_le.mp (hmodel t ht)).1)
  rw [intervalIntegral.integral_sub harea hf, herr] at hupper
  simp only [Pi.neg_apply] at hlower
  rw [intervalIntegral.integral_neg, herr, intervalIntegral.integral_sub harea hf] at hlower
  have hden : 0 < 4 * Real.pi * r ^ 3 / 3 := by positivity
  have hrad : (∫ t in 0..r, f t) =
      (4 * Real.pi * r ^ 3 / 3) * (1 - (R / 30) * r ^ 2) :=
    radial_model_integral R r
  rw [hrad] at hupper hlower
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hden,
    div_le_iff₀ hden]
  constructor <;> nlinarith


/-- The volume of a polar ball on the unit three-sphere, from the exact
two-dimensional angular determinant `sin² t`. -/
theorem round_ball_integral (r : ℝ) :
    4 * Real.pi * (∫ t in 0..r, Real.sin t ^ 2) =
      2 * Real.pi * (r - Real.sin (2 * r) / 2) := by
  rw [integral_sin_sq, Real.sin_two_mul]
  simp only [Real.sin_zero, Real.cos_zero, zero_mul, sub_zero]
  ring

/-- The antipodal map interchanges the two open half-shells. Their
separating linear hyperplane has zero Haar measure. This gives the actual
volume ratio of the pictured fundamental domain, in any finite dimension. -/
theorem antipodal_half_shell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (L : E →L[ℝ] ℝ) (hL : L ≠ 0) (a b : ℝ) :
    μ {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} =
      2 * μ {x : E | (a ≤ ‖x‖ ∧ ‖x‖ ≤ b) ∧ 0 < L x} := by
  let S := {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}
  let P := {x : E | x ∈ S ∧ 0 < L x}
  let N := {x : E | x ∈ S ∧ L x < 0}
  have hS : MeasurableSet S := (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hP : MeasurableSet P := hS.inter (isOpen_lt continuous_const L.continuous).measurableSet
  have hneg : (fun x : E => -x) ⁻¹' P = N := by
    ext x
    simp only [mem_preimage, P, N, S, mem_ofPred_eq, norm_neg, map_neg, neg_pos]
  have hequal : μ N = μ P := by
    rw [← hneg]
    simpa [abs_pow] using μ.addHaar_preimage_smul (r := (-1 : ℝ)) (by norm_num) P
  have hzero : μ (LinearMap.ker L.toLinearMap : Set E) = 0 := by
    apply Measure.addHaar_submodule
    intro h
    have hmap := LinearMap.ker_eq_top.mp h
    exact hL (ContinuousLinearMap.ext (fun x => LinearMap.congr_fun hmap x))
  have hdiff : S \ (LinearMap.ker L.toLinearMap : Set E) = N ∪ P := by
    ext x
    change (x ∈ S ∧ ¬ L x = 0) ↔ (x ∈ S ∧ L x < 0) ∨ (x ∈ S ∧ 0 < L x)
    constructor
    · rintro ⟨hx, hn⟩
      exact (lt_or_gt_of_ne hn).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
      · exact ⟨hx, h.ne⟩
      · exact ⟨hx, h.ne'⟩
  have hdisj : Disjoint N P := disjoint_left.mpr fun _ hx hy => hx.2.not_gt hy.2
  change μ S = 2 * μ P
  rw [← measure_sdiff_null (s := S) hzero, hdiff, measure_union hdisj hP, hequal, two_mul]

/-- Normalized three-volume of a shell whose unit link has area `4π/k`.
An antipodal sphere quotient has k = 2. -/
theorem cone_shell_fraction (ε k : ℝ) (hk : 0 < k) :
    ((4 * Real.pi / k) * ∫ t in ε..1 - ε, t ^ 2) / (4 * Real.pi / 3) =
      ((1 - ε) ^ 3 - ε ^ 3) / k := by
  rw [integral_pow]
  field_simp [Real.pi_ne_zero, hk.ne']
  ring

/-- The three displayed retained volumes in the full sphere column. The
antipodal column has half of each by the preceding shell integral. -/
theorem pictured_shell_volumes :
    (1 - 1 / 4 : ℝ) ^ 3 - (1 / 4) ^ 3 = 13 / 32 ∧
    (1 - 1 / 8 : ℝ) ^ 3 - (1 / 8) ^ 3 = 171 / 256 ∧
    (1 - 1 / 16 : ℝ) ^ 3 - (1 / 16) ^ 3 = 1687 / 2048 := by
  norm_num

/-- With a fixed link factor the shells fill all but a vanishing volume
at the vertex and outer boundary. -/
theorem cone_shell_limit (k : ℝ) :
    Filter.Tendsto (fun ε : ℝ => ((1 - ε) ^ 3 - ε ^ 3) / k) (nhds 0) (nhds (1 / k)) := by
  have hc : Continuous (fun ε : ℝ => ((1 - ε) ^ 3 - ε ^ 3) / k) := by fun_prop
  simpa using hc.tendsto (0 : ℝ)

end RicciFlow.SmallBallCurvature
