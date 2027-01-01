/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A smooth flow in a shrinking ball

We prove a scalar maximum principle on a compact spatial parameter space,
including the last time. The geometric calculation that gives the sign of
the time derivative at a spatial maximum is supplied in the text.
The other lemmas check the propagation barrier, the lifetime argument and
the sphere and product calculations.
-/

open Filter Set
open scoped Topology InnerProductSpace

namespace RicciFlow.MeanCurvature


/-- A time tilt at a maximum gives a lower bound for the left derivative.
The last time of a closed slab is allowed. -/
-- BEGIN READER ball_left
theorem ball_left (f : ℝ → ℝ) (a t c d : ℝ) (at' : a < t)
    (h : HasDerivWithinAt f d (Iio t) t)
    (top : ∀ r ∈ Ioo a t, f r - c * (r - a) ≤ f t - c * (t - a)) :
    c ≤ d := by
  have lim : Tendsto (slope f t) (𝓝[<] t) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t by simp)).mp h
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT at'] with r hr
  rw [slope_def_field]
  apply (le_div_iff_of_neg (sub_neg.mpr hr.2)).mpr
  linarith [top r hr]
-- END READER ball_left

/-- On a compact parameter space, an upper bound persists if every spatial
maximizer above the bound has nonpositive left time derivative. -/
-- BEGIN READER ball_maximum
theorem ball_maximum {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (u : M → ℝ → ℝ) (a b L : ℝ)
    (hu : ContinuousOn (fun p : M × ℝ ↦ u p.1 p.2) (univ ×ˢ Icc a b))
    (start : ∀ x, u x a ≤ L)
    (sign : ∀ t ∈ Ioc a b, ∀ x, L < u x t → (∀ y, u y t ≤ u x t) →
      ∃ d : ℝ, HasDerivWithinAt (u x) d (Iio t) t ∧ d ≤ 0)
    (p : M) (s : ℝ) (hs : s ∈ Icc a b) : u p s ≤ L := by
  by_contra! bad
  have ha : a < s := hs.1.lt_of_ne (by intro e; rw [← e] at bad; exact bad.not_ge (start p))
  let c := (u p s - L) / (2 * (s - a))
  have hc : 0 < c := div_pos (sub_pos.mpr bad) (mul_pos (by norm_num) (sub_pos.mpr ha))
  have gap : c * (s - a) = (u p s - L) / 2 := by
    unfold c
    have hne := (sub_pos.mpr ha).ne'
    field_simp
  let w : M × ℝ → ℝ := fun z ↦ u z.1 z.2 - c * (z.2 - a)
  have cw : ContinuousOn w (univ ×ˢ Icc a b) :=
    hu.sub (continuous_const.mul (continuous_snd.sub continuous_const)).continuousOn
  obtain ⟨⟨x, t⟩, ht, top⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMaxOn
    ⟨(p, s), mem_univ _, hs⟩ cw
  have wt : L < w (x,t) := by
    have hh : L < w (p,s) := by
      change L < u p s - c * (s - a)
      linarith
    exact hh.trans_le (top (show (p,s) ∈ univ ×ˢ Icc a b from ⟨mem_univ _,hs⟩))
  change L < u x t - c * (t - a) at wt
  have hi : L < u x t := by
    exact wt.trans_le (sub_le_self _ (mul_nonneg hc.le (sub_nonneg.mpr ht.2.1)))
  have htime : a < t :=
    (show a ≤ t from ht.2.1).lt_of_ne (by intro e; rw [← e] at hi; exact hi.not_ge (start x))
  have same : ∀ y, u y t ≤ u x t := by
    intro y
    have hy : w (y,t) ≤ w (x,t) := top ⟨mem_univ _,ht.2⟩
    exact (sub_le_sub_iff_right (c * (t - a))).mp hy
  obtain ⟨d, hd, hle⟩ := sign t ⟨htime,ht.2.2⟩ x hi same
  apply hc.not_ge
  refine le_trans (ball_left (u x) a t c d htime hd ?_) hle
  intro r hr
  exact top (show (x,r) ∈ univ ×ˢ Icc a b from ⟨mem_univ _,hr.1.le,hr.2.le.trans ht.2.2⟩)
-- END READER ball_maximum

/-- The barrier on a moving coordinate ball. Here z is the squared
distance from the center, q the remaining squared radius, h the operator
applied to q, and g the squared gradient of q for its principal part. -/
-- BEGIN READER ball_barrier
theorem ball_barrier (q z R h g K l c : ℝ)
    (q0 : 0 ≤ q) (split : q + z = R) (hK : h ≤ K)
    (hg : 4 * l * z ≤ g) (hc : 0 < c)
    (big : (2 * K + 8 * l) ^ 2 < 32 * c * l * R) :
    2 * q * h - 2 * g - c * q ^ 2 < 0 := by
  have base : 2 * q * h - 2 * g - c * q ^ 2 ≤
      (2 * K + 8 * l) * q - 8 * l * R - c * q ^ 2 := by
    rw [← split]
    nlinarith [mul_le_mul_of_nonneg_left hK q0]
  apply base.trans_lt
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * c by positivity)
  rw [mul_zero]
  nlinarith only [sq_nonneg (2 * c * q - (2 * K + 8 * l)), big]
-- END READER ball_barrier

/-- A spatial maximum remains below its initial ceiling at all earlier
times. Pass to the upper time face with only the lower bound from radius. -/
-- BEGIN READER ball_ceiling
theorem ball_ceiling {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (u : M → ℝ → ℝ) (a T k L : ℝ) (ha : a < T) (p : M)
    (hu : ContinuousOn (fun z : M × ℝ ↦ u z.1 z.2) (univ ×ˢ Ico a T))
    (start : ∀ x, u x a ≤ L)
    (sign : ∀ t ∈ Ioo a T, ∀ x, (∀ y, u y t ≤ u x t) →
      ∃ d : ℝ, HasDerivWithinAt (u x) d (Iio t) t ∧ d ≤ 0)
    (below : ∀ t ∈ Ioo a T, k * t ≤ u p t) :
    k * T ≤ L := by
  have lim : Tendsto (fun t : ℝ ↦ k * t) (𝓝[<] T) (𝓝 (k * T)) :=
    tendsto_const_nhds.mul nhdsWithin_le_nhds
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  refine (below t ht).trans (ball_maximum u a t L ?_ start ?_ p t ⟨ht.1.le, le_rfl⟩)
  · exact hu.mono (fun z hz ↦ ⟨hz.1, hz.2.1, hz.2.2.trans_lt ht.2⟩)
  · intro r hr x _ hmax
    exact sign r ⟨hr.1,hr.2.trans_lt ht.2⟩ x hmax
-- END READER ball_ceiling

/-- If at a fixed time every point lies strictly inside the shrinking
ball, compactness improves the lifetime strictly. No final slice is used. -/
-- BEGIN READER ball_strict
theorem ball_strict {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (u : M → ℝ → ℝ) (a T k L : ℝ) (ha : a < T) (p : M)
    (hu : ContinuousOn (fun z : M × ℝ ↦ u z.1 z.2) (univ ×ˢ Ico a T))
    (start : ∀ x, u x a < L)
    (sign : ∀ t ∈ Ioo a T, ∀ x, (∀ y, u y t ≤ u x t) →
      ∃ d : ℝ, HasDerivWithinAt (u x) d (Iio t) t ∧ d ≤ 0)
    (below : ∀ t ∈ Ioo a T, k * t ≤ u p t) :
    k * T < L := by
  have h : ContinuousOn (fun x ↦ u x a) univ :=
    hu.comp (show Continuous (fun x : M ↦ (x,a)) from
      continuous_id.prodMk continuous_const).continuousOn (fun _ _ ↦ ⟨mem_univ _,le_rfl,ha⟩)
  obtain ⟨x, _, top⟩ := isCompact_univ.exists_isMaxOn ⟨p,mem_univ _⟩ h
  exact (ball_ceiling u a T k (u x a) ha p hu (fun y ↦ top (mem_univ y))
    sign below).trans_lt (start x)
-- END READER ball_strict

/-- Trace in an orthonormal frame. Each tangent vector contributes one
unit to the Laplacian of one half the squared distance. -/
-- BEGIN READER ball_trace
theorem ball_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Y : E) (v A : Fin m → E) (unit : ∀ i, ‖v i‖ = 1) :
    (∑ i, (2 * ‖v i‖ ^ 2 + 2 * ⟪Y, A i⟫_ℝ)) =
      2 * (m : ℝ) + 2 * ⟪Y, ∑ i, A i⟫_ℝ := by
  simp only [unit, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inner_sum, Finset.mul_sum]
  ring
-- END READER ball_trace

/-- The derivative along the tangential velocity is subtracted once. -/
-- BEGIN READER ball_drift
theorem ball_drift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Y H V : E) (m : ℝ) :
    2 * ⟪Y, H + V⟫_ℝ + 2 * m - 2 * ⟪Y, V⟫_ℝ =
      2 * m + 2 * ⟪Y, H⟫_ℝ := by
  rw [inner_add_right]
  ring
-- END READER ball_drift

/-- Detect a strict separating direction by moving a short distance
along a segment in a convex set. -/
-- BEGIN READER ball_support
theorem ball_support (h D : ℝ)
    (near : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ t ^ 2 * D - 2 * t * h) : h ≤ 0 := by
  have lim : Tendsto (fun t : ℝ ↦ t * D) (𝓝[>] 0) (𝓝 (0 * D)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds |>.mul tendsto_const_nhds
  have : 2 * h ≤ 0 * D := by
    apply ge_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    apply le_of_mul_le_mul_left _ ht.1
    nlinarith only [near t ⟨ht.1, ht.2.le⟩]
  linarith
-- END READER ball_support

/-- Differentiate the radius on the positive part of its lifetime. -/
-- BEGIN READER ball_radius
theorem ball_radius (R m t : ℝ) (h : 0 < R ^ 2 - 2 * m * t) :
    HasDerivAt (fun s ↦ Real.sqrt (R ^ 2 - 2 * m * s)) (-m / Real.sqrt (R ^ 2 - 2 * m * t)) t := by
  have d : HasDerivAt (fun s ↦ R ^ 2 - 2 * m * s) (-(2 * m * 1)) t :=
    ((hasDerivAt_id' t).const_mul (2 * m)).const_sub (R ^ 2)
  convert d.sqrt h.ne' using 1
  ring
-- END READER ball_radius

/-- The new clock runs at the inverse squared radius. -/
-- BEGIN READER ball_clock
theorem ball_clock (R m t : ℝ) (hm : 0 < m) (h : 0 < R ^ 2 - 2 * m * t) :
    HasDerivAt (fun s ↦ (Real.log (R ^ 2) - Real.log (R ^ 2 - 2 * m * s)) / (2 * m))
      (1 / (R ^ 2 - 2 * m * t)) t := by
  have d : HasDerivAt (fun s ↦ R ^ 2 - 2 * m * s) (-(2 * m * 1)) t :=
    ((hasDerivAt_id' t).const_mul (2 * m)).const_sub (R ^ 2)
  convert ((d.log h.ne').const_sub (Real.log (R ^ 2))).div_const (2 * m) using 1
  field_simp
-- END READER ball_clock

/-- In a unit radial direction the Euclidean and spherical normal
velocities have precisely the required coefficients after rescaling. -/
-- BEGIN READER ball_split
theorem ball_split (r m U H : ℝ) (hr : 0 < r) :
    (-m / r) * U + r * (1 / r ^ 2) * H = (H - m * U) / r := by
  field_simp
  ring
-- END READER ball_split

/-- Two orthogonal unit vectors measure the two circle radii independently. -/
-- BEGIN READER ball_two_radii
theorem ball_two_radii {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (a b : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫_ℝ = 0) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h,
    norm_smul,norm_smul,hu,hv,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs]
  ring
-- END READER ball_two_radii

/-- A pair of antipodal points already certifies the best enclosing radius.
The proposed center has been subtracted from neither endpoint. -/
-- BEGIN READER ball_antipodes
theorem ball_antipodes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p c : E) (L : ℝ) (h : ‖p - c‖ ^ 2 ≤ L) (k : ‖-p - c‖ ^ 2 ≤ L) :
    ‖p‖ ^ 2 + ‖c‖ ^ 2 ≤ L := by
  rw [norm_sub_sq_real] at h
  rw [norm_sub_sq_real, norm_neg, inner_neg_left] at k
  linarith
-- END READER ball_antipodes

/-- The sum of the two squared radii is fixed by the shrinking sphere.
Their difference stays constant. -/
-- BEGIN READER ball_product
theorem ball_product (a b e t : ℝ) (ha : a ^ 2 = 2 * (1 - e - t)) (hb : b ^ 2 = 2 * (1 + e - t)) :
    a ^ 2 + b ^ 2 = 4 * (1 - t) ∧ b ^ 2 - a ^ 2 = 4 * e := by
  constructor <;> linarith
-- END READER ball_product

/-- A product torus is regular at exactly those times when both radii
are positive. With the smaller factor listed first this interval is explicit. -/
-- BEGIN READER ball_interval
theorem ball_interval (e t : ℝ) (he : 0 ≤ e) :
    0 < 2 * (1 - e - t) ∧ 0 < 2 * (1 + e - t) ↔ t < 1 - e := by
  constructor
  · intro h
    linarith [h.1]
  · intro h
    constructor <;> linarith
-- END READER ball_interval

/-- At the first collapse the larger factor can retain a circle.
It also collapses precisely when the initial imbalance is zero. -/
-- BEGIN READER ball_collapse
theorem ball_collapse (a b e : ℝ)
    (ha : a ^ 2 = 2 * (1 - e - (1 - e))) (hb : b ^ 2 = 2 * (1 + e - (1 - e))) :
    a = 0 ∧ b ^ 2 = 4 * e ∧ (b = 0 ↔ e = 0) := by
  have h : b ^ 2 = 4 * e := by linarith
  refine ⟨?_,h,?_⟩
  · nlinarith
  · constructor
    · intro z
      rw [z] at h
      linarith
    · intro z
      rw [z] at h
      nlinarith
-- END READER ball_collapse

end RicciFlow.MeanCurvature
