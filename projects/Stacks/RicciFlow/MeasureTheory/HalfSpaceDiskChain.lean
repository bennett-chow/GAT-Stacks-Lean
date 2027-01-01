/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # A chain of disks above a half-plane

Source: `geometric-measure-theory/half-space.html` (Chapter 5, §8, "The half-space limit"),
the section `#example` ("What does a half-space limit mean?") and the proof items `#numbers`,
`#all` and `#threshold`.

The region is the lower half-plane together with a chain of closed round disks above it.
We identify the plane `ℝ²` with `ℂ`, whose distance is the Euclidean one. Put
`d j = 2⁻ʲ` for `j = 0, 1, 2, …`. Disk `j` has center `(0, d j)`, that is `d j * I`, and
radius `rad j = d j ^ 2 / 4`. The magnification scales are `r k = 3 d k / 2` (`scale k`).

What is proved here.
* (#numbers) Each disk lies in the open upper half-plane, and the disks are pairwise disjoint:
  adjacent centers are `d j / 2` apart while the two radii add to `5 d j ^ 2 / 16`.
* (#numbers) The open ball `B(0, r k)` contains disk `j` if and only if `j ≥ k`; for `j < k`
  the disk misses the ball.
* (#numbers) The geometric sums that the page identifies with the extra area and extra
  perimeter inside `B(0, r k)` are
  `∑_{j ≥ k} π d_j⁴/16 = π d_k⁴/15` and `∑_{j ≥ k} 2π d_j²/4 = 2π d_k²/3`. Their readings are
  `4 d_k²/135` (extra area over `π r_k²`) and `1 + 2π d_k/9` (boundary length `2 r_k` of the
  diameter plus the circles, over `2 r_k`); at `k = 0` they are `4/135 ≈ 2.963%` and
  `1 + 2π/9 ≈ 1.6981`, the readings of the figure at radius `1.5`.
* (#numbers) The marked center has magnified height `d k / r k = 2/3` and the top of disk `k`
  has magnified height `2/3 + d k / 6`, which tends to `2/3`; the extra area over `r k ²`
  tends to `0` and the perimeter reading tends to `1`.
* (#all) The normal average estimate: if the line contributes length `2r` with unit normal `e`
  and the circles contribute a vector `w` (the integral of their unit normals) with
  `‖w‖ ≤ ℓ`, then the average `(2r e + w)/(2r + ℓ)` is within `2ℓ/(2r + ℓ)` of `e`; this
  is stated both for an abstract `w` and for `w = ∫ ν dσ` with `‖ν‖ ≤ 1` and `ℓ = σ(X)`.
  If `ℓ ≤ C r²` then the bound is at most `C r`, so it tends to `0` as `r ↓ 0`.
* (#threshold) The threshold step: for `χ` with values in `{0, 1}`, the set where the
  indicator of `{u > 1/2}` differs from `χ` has measure at most `2 ∫ |u - χ|`.

Not proved here: that the Lebesgue area of `B(0, r_k) ∩ ⋃ disk j` equals the area sum and
that each circle has length `2π rad j` (the identification of the sums above with area and
perimeter); that the union is a set of locally finite perimeter, that its perimeter
measure is length on the line plus length on the circles, and that the origin is a reduced
boundary point (`#numbers`, `#all`); local `L¹` convergence of the magnified sets and weak
convergence of their boundary-length measures (`#example`); for a general radius `r`, that
disk `j` meets `B_r` only if `3 d_j/4 < r`, the bound `ℓ_r ≤ C r²`, the extra-area bound
`C r⁴` and the vanishing of the discrepancy area over `r²` (`#all`); that the smoothing error
in `#threshold` tends to zero in local `L¹` (only the inequality is proved); and De Giorgi's
half-space theorem itself (`#theorem`).
-/

namespace RicciFlow.MeasureTheory.HalfSpaceDiskChain

open _root_.MeasureTheory Filter Topology

noncomputable section

/-- The heights `d j = 2⁻ʲ` of the disk centers. -/
def d (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

/-- The radius `d j ^ 2 / 4` of disk `j`. Going from `j` to `j + 1` divides it by four. -/
def rad (j : ℕ) : ℝ := d j ^ 2 / 4

/-- The magnification scale `r k = 3 d k / 2`. -/
def scale (k : ℕ) : ℝ := 3 * d k / 2

/-- The center `(0, d j)` of disk `j`, written in `ℂ` as `d j * I`. -/
def center (j : ℕ) : ℂ := (d j : ℂ) * Complex.I

/-- Disk `j`: the closed Euclidean disk of center `(0, d j)` and radius `d j ^ 2 / 4`. -/
def disk (j : ℕ) : Set ℂ := Metric.closedBall (center j) (rad j)

/-! ### Elementary facts about the heights -/

theorem d_pos (j : ℕ) : 0 < d j := by unfold d; positivity

theorem d_le_one (j : ℕ) : d j ≤ 1 := by
  unfold d; exact pow_le_one₀ (by norm_num) (by norm_num)

/-- One step halves the height: `d (j + 1) = d j / 2`. -/
theorem d_succ (j : ℕ) : d (j + 1) = d j / 2 := by unfold d; rw [pow_succ]; ring

/-- `d (k + j) = d k * 2⁻ʲ`. -/
theorem d_add (k j : ℕ) : d (k + j) = d k * (1 / 2 : ℝ) ^ j := by unfold d; rw [pow_add]

/-- The heights decrease: `j ≤ i` gives `d i ≤ d j`. -/
theorem d_anti {i j : ℕ} (h : j ≤ i) : d i ≤ d j := by
  unfold d; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem rad_nonneg (j : ℕ) : 0 ≤ rad j := by unfold rad; positivity

/-- The radii decrease with the index. -/
theorem rad_anti {i j : ℕ} (h : j ≤ i) : rad i ≤ rad j := by
  unfold rad
  have := d_anti h
  have := d_pos i
  gcongr

/-- The radius is less than the height: `d j ^ 2 / 4 < d j`, since `0 < d j ≤ 1`. -/
theorem rad_lt_d (j : ℕ) : rad j < d j := by
  unfold rad
  have h0 := d_pos j
  have h1 := d_le_one j
  nlinarith

theorem norm_center (j : ℕ) : ‖center j‖ = d j := by
  simp [center, Complex.norm_real, abs_of_pos (d_pos j)]

theorem dist_center (i j : ℕ) : dist (center i) (center j) = |d i - d j| := by
  rw [Complex.dist_eq]
  have : center i - center j = ((d i - d j : ℝ) : ℂ) * Complex.I := by
    simp only [center]; push_cast; ring
  rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]

/-! ### The disks are disjoint and lie above the line (`#numbers`) -/

/-- Each disk lies in the open upper half-plane `{z | 0 < Im z}`. The imaginary part of a point
of disk `j` differs from `d j` by at most the radius `d j ^ 2 / 4`, which is less than `d j`. -/
theorem disk_subset_upper (j : ℕ) : disk j ⊆ {z : ℂ | 0 < z.im} := by
  intro z hz
  rw [disk, Metric.mem_closedBall, Complex.dist_eq] at hz
  have him : (z - center j).im = z.im - d j := by simp [center]
  have h1 := Complex.abs_im_le_norm (z - center j)
  rw [him] at h1
  have h2 := rad_lt_d j
  have h3 := (abs_le.mp (h1.trans hz)).1
  change 0 < z.im
  linarith

/-- Adjacent disks: the radii `d j ^ 2 / 4 + d j ^ 2 / 16 = 5 d j ^ 2 / 16` add to less than the
distance `d j - d (j + 1) = d j / 2` between the centers (this uses `0 < d j ≤ 1`). -/
theorem rad_add_rad_succ_lt (j : ℕ) : rad j + rad (j + 1) < d j - d (j + 1) := by
  unfold rad
  rw [d_succ]
  have h0 := d_pos j
  have h1 := d_le_one j
  nlinarith

theorem disjoint_disk_of_lt {i j : ℕ} (h : i < j) : Disjoint (disk i) (disk j) := by
  apply Metric.closedBall_disjoint_closedBall
  rw [dist_center, abs_of_nonneg (sub_nonneg.mpr (d_anti h.le))]
  have h1 : d j ≤ d (i + 1) := d_anti h
  have h2 : rad j ≤ rad (i + 1) := rad_anti h
  have h3 := rad_add_rad_succ_lt i
  linarith

/-- The closed disks are pairwise disjoint. For `i < j` the centers are `d i - d j ≥ d i / 2`
apart, while the radii add to at most `rad i + rad (i + 1) < d i / 2`. -/
theorem pairwise_disjoint_disk : Pairwise (Function.onFun Disjoint disk) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disjoint_disk_of_lt h
  · exact (disjoint_disk_of_lt h).symm

/-! ### Which disks lie in the ball of radius `r k` (`#numbers`) -/

/-- For `k ≤ j` the farthest point of disk `j` is at distance `d j + d j ^ 2 / 4 ≤ 5 d k / 4`. -/
theorem d_add_rad_le {j k : ℕ} (h : k ≤ j) : d j + rad j ≤ 5 * d k / 4 := by
  unfold rad
  have h1 := d_anti h
  have h0 := d_pos j
  have h2 := d_le_one j
  nlinarith

/-- For `j < k` the scale satisfies `r k ≤ 3 d j / 4 ≤ d j - rad j`: the closest point of disk
`j` to the origin is at distance at least `r k`. -/
theorem scale_add_rad_le {j k : ℕ} (h : j < k) : rad j + scale k ≤ d j := by
  unfold rad scale
  have h1 : d k ≤ d (j + 1) := d_anti h
  rw [d_succ] at h1
  have h0 := d_pos j
  have h2 := d_le_one j
  nlinarith

/-- For `j < k` disk `j` misses the open ball `B(0, r k)`. -/
theorem disjoint_disk_ball {j k : ℕ} (hjk : j < k) :
    Disjoint (disk j) (Metric.ball 0 (scale k)) := by
  apply Metric.closedBall_disjoint_ball
  rw [dist_zero_right, norm_center]
  exact scale_add_rad_le hjk

/-- The open ball `B(0, r k)` contains disk `j` exactly when `j ≥ k`. For `j ≥ k` the disk lies
within distance `d j + rad j ≤ 5 d k / 4 < 3 d k / 2` of the origin; for `j < k` the disk is
nonempty and misses the ball. -/
theorem disk_subset_ball_iff (j k : ℕ) : disk j ⊆ Metric.ball 0 (scale k) ↔ k ≤ j := by
  constructor
  · intro hsub
    by_contra hkj
    have hjk : j < k := not_le.mp hkj
    have hc : center j ∈ disk j := Metric.mem_closedBall_self (rad_nonneg j)
    exact Set.disjoint_left.mp (disjoint_disk_ball hjk) hc (hsub hc)
  · intro hkj
    apply Metric.closedBall_subset_ball'
    rw [dist_zero_right, norm_center]
    have h1 := d_add_rad_le hkj
    have h2 := d_pos k
    unfold scale
    linarith

/-! ### Geometric sums and the readings (`#numbers`) -/

/-- The sum the page reads as the extra area inside `B(0, r k)`: the areas `π d_j⁴/16` of the disks
`j ≥ k` form a geometric series of ratio `1/16`, with sum `π d_k⁴/15`. -/
theorem tsum_area (k : ℕ) :
    (∑' j, Real.pi * d (k + j) ^ 4 / 16) = Real.pi * d k ^ 4 / 15 := by
  have h : ∀ j, Real.pi * d (k + j) ^ 4 / 16
      = Real.pi * d k ^ 4 / 16 * (1 / 16 : ℝ) ^ j := by
    intro j
    rw [d_add, mul_pow, ← pow_mul, mul_comm j 4, pow_mul]
    norm_num
    ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

/-- The sum the page reads as the extra perimeter inside `B(0, r k)`: the circumferences `2π d_j²/4`
of the disks `j ≥ k` form a geometric series of ratio `1/4`, with sum `2π d_k²/3`. -/
theorem tsum_perimeter (k : ℕ) :
    (∑' j, 2 * Real.pi * rad (k + j)) = 2 * Real.pi * d k ^ 2 / 3 := by
  have h : ∀ j, 2 * Real.pi * rad (k + j) = 2 * Real.pi * d k ^ 2 / 4 * (1 / 4 : ℝ) ^ j := by
    intro j
    rw [rad, d_add, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
    ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

/-- The area reading: the area sum divided by the ball area `π r_k²` is `4 d_k²/135`. -/
theorem area_reading (k : ℕ) :
    (∑' j, Real.pi * d (k + j) ^ 4 / 16) / (Real.pi * scale k ^ 2) = 4 * d k ^ 2 / 135 := by
  rw [tsum_area, scale]
  have := d_pos k
  have := Real.pi_pos
  field_simp
  ring

/-- The perimeter reading: the boundary length `2 r_k` of the diameter plus the circumferences
of the disks `j ≥ k`, divided by `2 r_k`, is `1 + 2π d_k/9`. -/
theorem perimeter_reading (k : ℕ) :
    (2 * scale k + (∑' j, 2 * Real.pi * rad (k + j))) / (2 * scale k)
      = 1 + 2 * Real.pi * d k / 9 := by
  rw [tsum_perimeter, scale]
  have := d_pos k
  field_simp
  ring

/-- At `k = 0` the scale is `3/2` and the readings are `4/135` (about `2.963%`) and `1 + 2π/9`
(about `1.6981`), the values shown by the figure `#islands` at radius `1.5`. -/
theorem readings_zero :
    scale 0 = 3 / 2 ∧
      (∑' j, Real.pi * d j ^ 4 / 16) / (Real.pi * scale 0 ^ 2) = 4 / 135 ∧
      (2 * scale 0 + (∑' j, 2 * Real.pi * rad j)) / (2 * scale 0) = 1 + 2 * Real.pi / 9 := by
  have hd : d 0 = 1 := by simp [d]
  have ha := area_reading 0
  have hp := perimeter_reading 0
  simp only [zero_add, hd] at ha hp
  refine ⟨by simp [scale, hd], ?_, ?_⟩
  · rw [ha]; norm_num
  · rw [hp]; ring

/-! ### Heights in the magnified picture (`#numbers`) -/

/-- The marked center `(0, d k)` has magnified height `d k / r k = 2/3`. -/
theorem center_height (k : ℕ) : d k / scale k = 2 / 3 := by
  have := d_pos k
  rw [scale]
  field_simp

/-- The top `(0, d k + d k ^ 2 / 4)` of disk `k` has magnified height `2/3 + d k / 6`. -/
theorem top_height (k : ℕ) : (d k + rad k) / scale k = 2 / 3 + d k / 6 := by
  have := d_pos k
  rw [scale, rad]
  field_simp
  ring

theorem tendsto_d : Tendsto d atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The magnified height of the top of disk `k` tends to `2/3`: the boundary stays a fixed
distance above the limiting line. -/
theorem tendsto_top_height :
    Tendsto (fun k => (d k + rad k) / scale k) atTop (𝓝 (2 / 3)) := by
  simp_rw [top_height]
  simpa using (tendsto_d.div_const 6).const_add (2 / 3 : ℝ)

/-- The area sum divided by `r_k²` equals `4π d_k²/135` and tends to `0`. -/
theorem tendsto_area_ratio :
    Tendsto (fun k => (∑' j, Real.pi * d (k + j) ^ 4 / 16) / scale k ^ 2) atTop (𝓝 0) := by
  have h : ∀ k, (∑' j, Real.pi * d (k + j) ^ 4 / 16) / scale k ^ 2
      = 4 * Real.pi / 135 * d k ^ 2 := by
    intro k
    rw [tsum_area, scale]
    have := d_pos k
    field_simp
    ring
  simp_rw [h]
  simpa using (tendsto_d.pow 2).const_mul (4 * Real.pi / 135)

/-- The perimeter reading `1 + 2π d_k/9` tends to `1`. -/
theorem tendsto_perimeter_reading :
    Tendsto (fun k => (2 * scale k + (∑' j, 2 * Real.pi * rad (k + j))) / (2 * scale k))
      atTop (𝓝 1) := by
  simp_rw [perimeter_reading]
  simpa using ((tendsto_d.const_mul (2 * Real.pi)).div_const 9).const_add (1 : ℝ)

/-! ### The normal average (`#all`) -/

/-- The normal average estimate of `#all`. The line contributes length `2r` with unit normal
`e`; the circles contribute a vector `w` (the integral of their unit normals) of length at most
their total length `ℓ`. The average `(2r + ℓ)⁻¹ (2r e + w)` differs from `e` by
`(2r + ℓ)⁻¹ (w - ℓ e)`, whose length is at most `2ℓ/(2r + ℓ)` since `‖w‖ ≤ ℓ` and `‖e‖ = 1`.
The hypothesis `0 < r` makes `2r + ℓ` positive. -/
theorem norm_average_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e w : E} {r ℓ : ℝ} (he : ‖e‖ = 1) (hr : 0 < r) (hℓ : 0 ≤ ℓ) (hw : ‖w‖ ≤ ℓ) :
    ‖(2 * r + ℓ)⁻¹ • ((2 * r) • e + w) - e‖ ≤ 2 * ℓ / (2 * r + ℓ) := by
  have hpos : 0 < 2 * r + ℓ := by linarith
  have hid : (2 * r + ℓ)⁻¹ • ((2 * r) • e + w) - e = (2 * r + ℓ)⁻¹ • (w - ℓ • e) := by
    have he' : (2 * r + ℓ)⁻¹ • ((2 * r + ℓ) • e) = e := inv_smul_smul₀ hpos.ne' e
    calc (2 * r + ℓ)⁻¹ • ((2 * r) • e + w) - e
        = (2 * r + ℓ)⁻¹ • ((2 * r) • e + w) - (2 * r + ℓ)⁻¹ • ((2 * r + ℓ) • e) := by
          rw [he']
      _ = (2 * r + ℓ)⁻¹ • (w - ℓ • e) := by
          rw [← smul_sub]
          congr 1
          module
  rw [hid, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, div_eq_inv_mul]
  gcongr
  calc ‖w - ℓ • e‖ ≤ ‖w‖ + ‖ℓ • e‖ := norm_sub_le _ _
    _ = ‖w‖ + ℓ := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hℓ]
    _ ≤ 2 * ℓ := by linarith

/-- The normal average estimate with the circle contribution written as an integral: `σ` is a finite
measure (arclength on the circles), `ℓ = σ(X)` its total mass, and `ν` a field with `‖ν‖ ≤ 1` almost
everywhere (the unit normals). Then `‖∫ ν dσ‖ ≤ ℓ`, and the average `(2r + ℓ)⁻¹ (2r e + ∫ ν dσ)` is
within `2ℓ/(2r + ℓ)` of the unit vector `e`. No integrability of `ν` is assumed: if `ν` is not
integrable, Lean's `∫ ν dσ` is `0` and the bound still holds. -/
theorem norm_average_integral_sub_le {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ] {ν : X → E} {e : E} {r : ℝ}
    (he : ‖e‖ = 1) (hr : 0 < r) (hν : ∀ᵐ x ∂σ, ‖ν x‖ ≤ 1) :
    ‖(2 * r + σ.real Set.univ)⁻¹ • ((2 * r) • e + ∫ x, ν x ∂σ) - e‖
      ≤ 2 * σ.real Set.univ / (2 * r + σ.real Set.univ) := by
  refine norm_average_sub_le he hr measureReal_nonneg ?_
  simpa using norm_integral_le_of_norm_le_const hν

/-- If the circle length in `B(0, r)` satisfies `ℓ ≤ C r²`, the bound `2ℓ/(2r + ℓ)` is at most
`C r`. (Here `0 < r` and `0 ≤ ℓ`; together with `ℓ ≤ C r²` they force `0 ≤ C`.) -/
theorem average_bound_le {r ℓ C : ℝ} (hr : 0 < r) (hℓ : 0 ≤ ℓ) (hC : ℓ ≤ C * r ^ 2) :
    2 * ℓ / (2 * r + ℓ) ≤ C * r := by
  have hC0 : 0 ≤ C := by
    by_contra hneg
    have : C * r ^ 2 < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) (by positivity)
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hC0 hr.le) hℓ]

/-- If eventually as `r ↓ 0` the circle length satisfies `0 ≤ ℓ r ≤ C r²`, then the normal
average bound `2 ℓ r / (2r + ℓ r)` tends to `0` as `r ↓ 0`. -/
theorem tendsto_average_bound {ℓ : ℝ → ℝ} {C : ℝ}
    (h : ∀ᶠ r in 𝓝[>] 0, 0 ≤ ℓ r ∧ ℓ r ≤ C * r ^ 2) :
    Tendsto (fun r => 2 * ℓ r / (2 * r + ℓ r)) (𝓝[>] 0) (𝓝 0) := by
  have hup : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => C * r) (𝓝 0) (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [h, self_mem_nhdsWithin] with r hr hr0
    have : (0 : ℝ) < r := hr0
    have := hr.1
    positivity
  · filter_upwards [h, self_mem_nhdsWithin] with r hr hr0
    exact average_bound_le hr0 hr.1 hr.2

/-! ### The threshold step (`#threshold`) -/

/-- The threshold estimate of `#threshold`. Let `χ` take only the values `0` and `1`. Where the
indicator of the strict superlevel set `{u > 1/2}` differs from `χ`, the value `u` differs
from `χ` by at least `1/2`. By Markov's inequality the measure of that set is at most
`2 ∫ |u - χ| dμ`. The measurability hypotheses make `|u - χ|` almost everywhere measurable. Here
`χ` takes the values `0` and `1` everywhere; the page's `χ` does so almost everywhere, so
change `χ` on a null set first, which changes neither side. -/
theorem measure_threshold_ne_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {u χ : X → ℝ}
    (hu : AEMeasurable u μ) (hχm : AEMeasurable χ μ) (hχ : ∀ x, χ x = 0 ∨ χ x = 1) :
    μ {x | (if 1 / 2 < u x then (1 : ℝ) else 0) ≠ χ x}
      ≤ 2 * ∫⁻ x, ENNReal.ofReal |u x - χ x| ∂μ := by
  have hf : AEMeasurable (fun x => ENNReal.ofReal |u x - χ x|) μ :=
    (continuous_abs.measurable.comp_aemeasurable (hu.sub hχm)).ennreal_ofReal
  have hsub : {x | (if 1 / 2 < u x then (1 : ℝ) else 0) ≠ χ x}
      ⊆ {x | 2⁻¹ ≤ ENNReal.ofReal |u x - χ x|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have key : (1 / 2 : ℝ) ≤ |u x - χ x| := by
      rcases hχ x with h0 | h1
      · rw [h0] at hx ⊢
        split_ifs at hx with hux
        · rw [sub_zero]; exact hux.le.trans (le_abs_self _)
        · exact absurd rfl hx
      · rw [h1] at hx ⊢
        split_ifs at hx with hux
        · exact absurd rfl hx
        · exact le_abs.mpr (Or.inr (by linarith [not_lt.mp hux]))
    have h2 : (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [h2]
    exact ENNReal.ofReal_le_ofReal key
  calc μ {x | (if 1 / 2 < u x then (1 : ℝ) else 0) ≠ χ x}
      ≤ μ {x | 2⁻¹ ≤ ENNReal.ofReal |u x - χ x|} := measure_mono hsub
    _ = 2 * (2⁻¹ * μ {x | 2⁻¹ ≤ ENNReal.ofReal |u x - χ x|}) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * ∫⁻ x, ENNReal.ofReal |u x - χ x| ∂μ := by
      gcongr
      exact mul_meas_ge_le_lintegral₀ hf _

end

end RicciFlow.MeasureTheory.HalfSpaceDiskChain
