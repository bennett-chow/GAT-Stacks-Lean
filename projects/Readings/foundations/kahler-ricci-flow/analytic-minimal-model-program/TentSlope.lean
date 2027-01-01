/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Recovering first variations from convex slices

Averaging the derivative against the triangular probability density of radius
`d` gives the integral below. The value formula makes sense without derivatives.
The two scales in the chord estimate are independent.
-/

open Set Filter MeasureTheory
open scoped Topology

/-- The tent average written in terms of values. We use positive widths. -/
noncomputable def Real.tentSlope (u : ℝ → ℝ) (d : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..d, u r - u (-r)) / d ^ 2

namespace ConvexOn

variable {u : ℝ → ℝ} {D d H B e F : ℝ}

private theorem middle_secant (hu : ConvexOn ℝ (Icc (-D) D) u)
    {r : ℝ} (hr : 0 < r) (hrD : r < D / 2) :
    (u (-(D / 2)) - u (-D)) / (D / 2) ≤ (u r - u (-r)) / (2 * r) ∧
    (u r - u (-r)) / (2 * r) ≤ (u D - u (D / 2)) / (D / 2) := by
  have inside : ∀ x : ℝ, -D ≤ x → x ≤ D → x ∈ Icc (-D) D := fun _ h k => ⟨h, k⟩
  have m := inside (-r) (by linarith) (by linarith)
  have p := inside r (by linarith) (by linarith)
  have lo := (hu.slope_mono_adjacent (inside (-D) le_rfl (by linarith)) m
    (show -D < -(D / 2) by linarith) (by linarith)).trans
    (hu.slope_mono_adjacent (inside (-(D / 2)) (by linarith) (by linarith)) p
      (show -(D / 2) < -r by linarith) (by linarith))
  have hi := (hu.slope_mono_adjacent m (inside (D / 2) (by linarith) (by linarith))
    (show -r < r by linarith) (by linarith)).trans
    (hu.slope_mono_adjacent p (inside D (by linarith) le_rfl)
      (show r < D / 2 by linarith) (by linarith))
  rw [show -(D / 2) - -D = D / 2 by ring, show r - -r = 2 * r by ring] at lo
  rw [show D - D / 2 = D / 2 by ring, show r - -r = 2 * r by ring] at hi
  exact ⟨lo, hi⟩

/-- The two outer chords bound every smaller tent, independently of its width. -/
theorem tentSlope_between_chords (hu : ConvexOn ℝ (Icc (-D) D) u)
    (hc : ContinuousOn u (Icc (-D) D)) (hd : 0 < d) (hsmall : d < D / 2) :
    (u (-(D / 2)) - u (-D)) / (D / 2) ≤ Real.tentSlope u d ∧
    Real.tentSlope u d ≤ (u D - u (D / 2)) / (D / 2) := by
  let L := (u (-(D / 2)) - u (-D)) / (D / 2)
  let R := (u D - u (D / 2)) / (D / 2)
  have hint : IntervalIntegrable (fun r => u r - u (-r)) volume 0 d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd.le]
    refine (hc.mono ?_).sub (hc.comp continuous_neg.continuousOn ?_)
    · rintro x ⟨a, b⟩
      exact ⟨by linarith, by linarith⟩
    · rintro x ⟨a, b⟩
      exact ⟨by linarith, by linarith⟩
  have lin (A : ℝ) : IntervalIntegrable (fun r => (A * 2) * r) volume 0 d :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have val (A : ℝ) : (∫ r in (0 : ℝ)..d, (A * 2) * r) = A * d ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have bounds (r : ℝ) (hr : r ∈ Icc 0 d) :
      L * 2 * r ≤ u r - u (-r) ∧ u r - u (-r) ≤ R * 2 * r := by
    rcases hr.1.eq_or_lt with h | h
    · simp [← h]
    obtain ⟨lo, hi⟩ := hu.middle_secant h (hr.2.trans_lt hsmall)
    rw [mul_assoc, mul_assoc]
    exact ⟨(le_div_iff₀ (by positivity : 0 < 2 * r)).mp lo,
      (div_le_iff₀ (by positivity : 0 < 2 * r)).mp hi⟩
  have lo := intervalIntegral.integral_mono_on hd.le (lin L) hint (fun r h => (bounds r h).1)
  have hi := intervalIntegral.integral_mono_on hd.le hint (lin R) (fun r h => (bounds r h).2)
  rw [val] at lo hi
  exact ⟨(le_div_iff₀ (by positivity : 0 < d ^ 2)).mpr lo,
    (div_le_iff₀ (by positivity : 0 < d ^ 2)).mpr hi⟩

/-- Recover a slope with quadratic error and an independent uniform error.
The denominator in the error is the *outer* radius. -/
theorem abs_tentSlope_sub_le (hu : ConvexOn ℝ (Icc (-D) D) u)
    (hc : ContinuousOn u (Icc (-D) D)) (hd : 0 < d) (hsmall : d < D / 2)
    (hB : 0 ≤ B) (h : ∀ r ∈ Icc (-D) D, |u r - F - r * H| ≤ B * r ^ 2 / 4 + e) :
    |Real.tentSlope u d - H| ≤ B * D + 4 * e / D := by
  obtain ⟨lo, hi⟩ := hu.tentSlope_between_chords hc hd hsmall
  have hD : 0 < D := by linarith
  have aux := mul_nonneg hB (sq_nonneg D)
  have k (r : ℝ) (a : -D ≤ r) (b : r ≤ D) := abs_le.mp (h r ⟨a, b⟩)
  rw [abs_le]
  constructor
  · have l := (div_le_iff₀ (half_pos hD)).mp lo
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hD]
    field_simp
    nlinarith only [l, aux, (k (-(D / 2)) (by linarith) (by linarith)).1,
      (k (-D) le_rfl (by linarith)).2]
  · have u' := (le_div_iff₀ (half_pos hD)).mp hi
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hD]
    field_simp
    nlinarith only [u', aux, (k (D / 2) (by linarith) (by linarith)).1,
      (k D (by linarith) le_rfl).2]

end ConvexOn

namespace ConvexOn

variable {u : ℝ → ℝ} {R d H B e F : ℝ}

/-- Upper control in both directions and a lower estimate only at the center
suffice. The factor three counts the two central errors and one reflected error. -/
theorem abs_sub_affine_of_upper (hu : ConvexOn ℝ (Icc (-R) R) u)
    (he : 0 ≤ e) (hzero : F - e ≤ u 0)
    (h : ∀ r ∈ Icc (-R) R, u r ≤ F + r * H + B * r ^ 2 / 4 + e)
    (r : ℝ) (hr : r ∈ Icc (-R) R) :
    |u r - F - r * H| ≤ B * r ^ 2 / 4 + 3 * e := by
  have hm : -r ∈ Icc (-R) R := ⟨neg_le_neg hr.2, neg_le.mp (by simpa using hr.1)⟩
  have mid := hu.2 hr hm (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_neg, add_neg_cancel] at mid
  exact abs_le.mpr ⟨by linarith [h (-r) hm], by linarith [h r hr]⟩

/-- A quadratic upper support of a convex function determines a genuine lower
support, including at the ends of the strip. -/
theorem affine_le_of_quadratic_upper (hu : ConvexOn ℝ (Icc (-R) R) u)
    (h : ∀ r ∈ Icc (-R) R, u r ≤ u 0 + r * H + B * r ^ 2 / 4)
    (r : ℝ) (hr : r ∈ Icc (-R) R) : u 0 + r * H ≤ u r := by
  have lim : Tendsto (fun t : ℝ => u r + B * t * r ^ 2 / 4) (𝓝[>] 0) (𝓝 (u r)) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => u r + B * t * r ^ 2 / 4) by
      fun_prop).continuousWithinAt (s := Ioi 0) (x := 0)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  have hR : 0 ≤ R := by linarith [hr.1, hr.2]
  have htr : -(t * r) ∈ Icc (-R) R := by
    constructor <;> nlinarith [hr.1, hr.2]
  have mid := hu.2 hr htr (show 0 ≤ t / (1 + t) by positivity)
    (show 0 ≤ 1 / (1 + t) by positivity) (by field_simp; ring)
  simp only [smul_eq_mul] at mid
  rw [show t / (1 + t) * r + 1 / (1 + t) * -(t * r) = 0 by field_simp; ring] at mid
  field_simp at mid
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [mid, h _ htr]

/-- At a proper time the same value estimates control both entries needed in
the mixed block. Use the outer chord scale `3d` for the first entry. -/
theorem tentSlope_and_diagonal_of_upper (hu : ConvexOn ℝ (Icc (-R) R) u)
    (hc : ContinuousOn u (Icc (-R) R)) (hd : 0 < d) (hsmall : 3 * d ≤ R)
    (hB : 0 ≤ B) (he : 0 ≤ e) (hzero : F - e ≤ u 0)
    (h : ∀ r ∈ Icc (-R) R, u r ≤ F + r * H + B * r ^ 2 / 4 + e) :
    |Real.tentSlope u d - H| ≤ (3 * B + 4 * (e / d ^ 2)) * d ∧
    (u d + u (-d) - 2 * u 0) / (4 * d ^ 2) ≤ B / 8 + e / d ^ 2 := by
  have sub := Icc_subset_Icc (neg_le_neg hsmall) hsmall
  constructor
  · have bound := (hu.subset sub (convex_Icc _ _)).abs_tentSlope_sub_le (hc.mono sub) hd
      (by linarith) hB (fun r hr => hu.abs_sub_affine_of_upper he hzero h r (sub hr))
    convert bound using 1
    field_simp
  · have hp := h d ⟨by linarith, by linarith⟩
    have hm := h (-d) ⟨by linarith, by linarith⟩
    field_simp
    linarith

end ConvexOn

namespace Real

/-- On a compact set use one fourth-root scale, even at indices with zero error.
No dependence of the width on the observation point is needed. -/
theorem exists_tentSlope_mesh {X : Type*} {u : ℕ → X → ℝ → ℝ}
    {H B F : X → ℝ} {e : ℕ → ℝ} {R K : ℝ} (hR : 0 < R)
    (hB : ∀ x, 0 ≤ B x ∧ B x ≤ K)
    (he : ∀ n, 0 ≤ e n) (lim : Tendsto e atTop (𝓝 0))
    (data : ∀ᶠ n in atTop, ∀ x, ConvexOn ℝ (Icc (-R) R) (u n x) ∧
      ContinuousOn (u n x) (Icc (-R) R) ∧ F x - e n ≤ u n x 0 ∧
      ∀ r ∈ Icc (-R) R, u n x r ≤ F x + r * H x + B x * r ^ 2 / 4 + e n) :
    ∃ d : ℕ → ℝ, (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n => e n / (d n) ^ 2) atTop (𝓝 0) ∧
      TendstoUniformly (fun n x => tentSlope (u n x) (d n)) H atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x,
        (u n x (d n) + u n x (-d n) - 2 * u n x 0) / (4 * (d n) ^ 2) ≤ B x / 8 + ε := by
  let d (n : ℕ) := √(√(e n)) + 1 / ((n : ℝ) + 1)
  have pos (n : ℕ) : 0 < d n := by unfold d; positivity
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d] using lim.sqrt.sqrt.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ratio : Tendsto (fun n => e n / (d n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => √(e n)) atTop (𝓝 0) by simpa using lim.sqrt)
      (fun n => div_nonneg (he n) (sq_nonneg _)) ?_
    intro n
    apply (div_le_iff₀ (pow_pos (pos n) 2)).mpr
    calc
      e n = √(e n) * √(√(e n)) ^ 2 := by
        rw [sq_sqrt (sqrt_nonneg _), mul_self_sqrt (he n)]
      _ ≤ _ := by
        unfold d
        gcongr
        simp only [one_div, le_add_iff_nonneg_right, inv_nonneg]
        positivity
  refine ⟨d, pos, hd, ratio, ?_, ?_⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have bound : Tendsto (fun n => (3 * K + 4 * (e n / d n ^ 2)) * d n) atTop (𝓝 0) := by
      simpa using (((ratio.const_mul 4).const_add (3 * K)).mul hd)
    filter_upwards [data, hd.eventually (gt_mem_nhds (show 0 < R / 3 by positivity)),
      bound.eventually (gt_mem_nhds hε)] with n h hn hb
    intro x
    obtain ⟨conv, cont, zero, upper⟩ := h x
    have a := (conv.tentSlope_and_diagonal_of_upper cont (pos n) (by linarith)
      (hB x).1 (he n) zero upper).1
    rw [dist_comm, Real.dist_eq]
    exact a.trans_lt (lt_of_le_of_lt (by gcongr; exact (hB x).2) hb)
  · intro ε hε
    filter_upwards [data, hd.eventually (gt_mem_nhds (show 0 < R / 3 by positivity)),
      ratio.eventually (gt_mem_nhds hε)] with n h hn hb
    intro x
    obtain ⟨conv, cont, zero, upper⟩ := h x
    exact (conv.tentSlope_and_diagonal_of_upper cont (pos n) (by linarith)
      (hB x).1 (he n) zero upper).2.trans (by gcongr)

end Real
