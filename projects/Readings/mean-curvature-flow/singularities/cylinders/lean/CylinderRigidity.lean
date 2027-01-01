/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Some steps in the rigidity of a mean-convex self-shrinker

The linear algebra of the Codazzi argument and the intersection of two
generalized cylinders are proved in real inner product spaces. In the
rank argument only the span of a single vector needs a dimension bound.
The differential identities, integration and the global product structure
are arguments in the text.
-/

open Module
open scoped RealInnerProductSpace

namespace RicciFlow.MeanCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The form of Codazzi after the ratio of the shape operator
and its positive trace is parallel. A nonzero derivative of the
trace confines the image of the ratio to a single line. -/
-- BEGIN READER cyl_line
theorem cyl_line (B : E →ₗ[ℝ] E) (f : E →ₗ[ℝ] ℝ)
    (h : ∀ v w, f v • B w = f w • B v) (v : E) (hv : f v ≠ 0) :
    LinearMap.range B ≤ Submodule.span ℝ {B v} := by
  rintro _ ⟨w, rfl⟩
  have he : B w = (f v)⁻¹ • (f w • B v) := by
    rw [← h v w, inv_smul_smul₀ hv]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
-- END READER cyl_line

/-- At rank at least two the differential is the zero functional. -/
-- BEGIN READER cyl_trace
theorem cyl_trace (B : E →ₗ[ℝ] E) (f : E →ₗ[ℝ] ℝ)
    (h : ∀ v w, f v • B w = f w • B v)
    (hr : 2 ≤ finrank ℝ (LinearMap.range B)) : f = 0 := by
  ext v
  change f v = 0
  by_contra hv
  have hle := hr.trans (Submodule.finrank_mono (cyl_line B f h v hv))
  by_cases hz : B v = 0
  · rw [Submodule.span_singleton_eq_bot.mpr hz, finrank_bot] at hle
    exact (by decide : ¬ (2 : ℕ) ≤ 0) hle
  · rw [finrank_span_singleton hz] at hle
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hle
-- END READER cyl_trace

/-- Inclusion of the kernels and the opposite dimension count
force equality of kernels. -/
-- BEGIN READER cyl_ker
theorem cyl_ker [FiniteDimensional ℝ E] (P Q : E →ₗ[ℝ] E)
    (hr : finrank ℝ (LinearMap.range P) ≤ finrank ℝ (LinearMap.range Q))
    (hi : LinearMap.ker P ≤ LinearMap.ker Q) :
    LinearMap.ker P = LinearMap.ker Q := by
  apply Submodule.eq_of_le_of_finrank_le hi
  have hp := P.finrank_range_add_finrank_ker
  have hq := Q.finrank_range_add_finrank_ker
  omega
-- END READER cyl_ker

/-- If the axes agree, the norm of the second projection of any
point in the first range is the original norm. -/
-- BEGIN READER cyl_axes
theorem cyl_axes (P Q : E →ₗ[ℝ] E) (x : E)
    (hp : ∀ v, ‖P v‖ ≤ ‖v‖) (hq : ∀ v, ‖Q v‖ ≤ ‖v‖)
    (hQ : ∀ v, Q (Q v) = Q v) (he : LinearMap.ker P = LinearMap.ker Q)
    (hx : P x = x) : ‖Q x‖ = ‖x‖ := by
  have h : x - Q x ∈ LinearMap.ker P := by
    rw [he, LinearMap.mem_ker, map_sub, hQ, sub_self]
  rw [LinearMap.mem_ker, map_sub, hx, sub_eq_zero] at h
  exact le_antisymm (hq _) (by simpa only [← h] using hp (Q x))
-- END READER cyl_axes

/-- A projected ray which starts on or inside a sphere
and is nonconstant must reach the sphere. -/
-- BEGIN READER cyl_ray
theorem cyl_ray (x w : E) (r : ℝ) (hx : ‖x‖ ≤ r) (hw : w ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ‖x + t • w‖ = r := by
  let T := (r + ‖x‖) / ‖w‖
  have hw' := norm_pos_iff.mpr hw
  have ht : 0 ≤ T := div_nonneg (by linarith [norm_nonneg x]) hw'.le
  have hn : ‖T • w‖ = r + ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hw'.ne'
  have hl : r ≤ ‖x + T • w‖ := by
    have hb := norm_sub_le (x + T • w) x
    rw [add_sub_cancel_left, hn] at hb
    linarith
  have hc : Continuous (fun t : ℝ ↦ ‖x + t • w‖) :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  obtain ⟨t, h, e⟩ := intermediate_value_Icc ht hc.continuousOn
    (show r ∈ Set.Icc ‖x + (0 : ℝ) • w‖ ‖x + T • w‖ from
      ⟨by simpa using hx, hl⟩)
  exact ⟨t, h.1, e⟩
-- END READER cyl_ray

/-- At the shrinker radii two centered generalized cylinders meet.
The point x lies on the smaller spherical factor. The two idempotent
contractions can in particular be orthogonal projections. -/
-- BEGIN READER cyl_intersect
theorem cyl_intersect [FiniteDimensional ℝ E] (P Q : E →ₗ[ℝ] E) (x : E)
    (hp : ∀ v, ‖P v‖ ≤ ‖v‖) (hq : ∀ v, ‖Q v‖ ≤ ‖v‖)
    (hQ : ∀ v, Q (Q v) = Q v) (hx : P x = x)
    (k l : ℕ) (hP : finrank ℝ (LinearMap.range P) = k + 1)
    (hR : finrank ℝ (LinearMap.range Q) = l + 1) (hkl : k ≤ l)
    (r s : ℝ) (hr : ‖x‖ = r) (hrs : r ≤ s) (heq : k = l → r = s) :
    ∃ z, ‖P z‖ = r ∧ ‖Q z‖ = s := by
  by_cases h : LinearMap.ker P ≤ LinearMap.ker Q
  · have he := cyl_ker P Q (by omega) h
    have hv := P.finrank_range_add_finrank_ker
    rw [he] at hv
    have hu := Q.finrank_range_add_finrank_ker
    have e := heq (by omega)
    exact ⟨x, by rw [hx, hr], (cyl_axes P Q x hp hq hQ he hx).trans (hr.trans e)⟩
  · change ¬ ∀ w, w ∈ LinearMap.ker P → w ∈ LinearMap.ker Q at h
    obtain ⟨w, hw⟩ := not_forall.mp h
    obtain ⟨hwP, hwQ⟩ := not_imp.mp hw
    rw [LinearMap.mem_ker] at hwP hwQ
    obtain ⟨t, _, ht⟩ := cyl_ray (Q x) (Q w) s ((hq x).trans (hr.le.trans hrs)) hwQ
    exact ⟨x + t • w, by rw [map_add, map_smul, hwP, smul_zero, add_zero, hx, hr],
      by rw [map_add, map_smul, ht]⟩
-- END READER cyl_intersect

/-- Instantiate the projection argument with radii determined by
the positive dimensions of the spherical factors. -/
-- BEGIN READER cyl_models
theorem cyl_models [FiniteDimensional ℝ E] (P Q : E →ₗ[ℝ] E) (x : E)
    (hp : ∀ v, ‖P v‖ ≤ ‖v‖) (hq : ∀ v, ‖Q v‖ ≤ ‖v‖)
    (hQ : ∀ v, Q (Q v) = Q v) (hx : P x = x)
    (k l : ℕ) (hP : finrank ℝ (LinearMap.range P) = k + 1)
    (hR : finrank ℝ (LinearMap.range Q) = l + 1) (hkl : k ≤ l)
    (hr : ‖x‖ = Real.sqrt (2 * k)) :
    ∃ z, ‖P z‖ = Real.sqrt (2 * k) ∧ ‖Q z‖ = Real.sqrt (2 * l) := by
  apply cyl_intersect P Q x hp hq hQ hx k l hP hR hkl _ _ hr
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hkl) (by norm_num))
  · intro e
    rw [e]
-- END READER cyl_models

/-- Subtracting the normal component from the squared norm gives
the tangential square used in the Gaussian divergence formula. -/
-- BEGIN READER cyl_split
theorem cyl_split (x n : E) (H : ℝ) (h : ⟪x, n⟫ = 2 * H) (hn : ‖n‖ = 1) :
    ‖x - (2 * H) • n‖ ^ 2 = ‖x‖ ^ 2 - 4 * H ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, h, norm_smul, hn, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring
-- END READER cyl_split

/-- Collect the terms of twice the weighted divergence multiplied
by the scale parameter. -/
-- BEGIN READER cyl_divergence
theorem cyl_divergence (m t H x : ℝ) :
    2 * t * (m - 2 * H ^ 2) - (x - 4 * H ^ 2) =
      2 * m * t - x - 4 * (t - 1) * H ^ 2 := by
  ring
-- END READER cyl_divergence

/-- Turn the cutoff divergence identity at scale one into a mass
bound. The two variables are the weighted mass inside and outside
the fixed ball, after multiplying by the cutoff. -/
-- BEGIN READER cyl_mass
theorem cyl_mass (m I O J K : ℝ) (hm : 0 < m) (hj : 0 ≤ J) (hk : 4 * m * O ≤ K)
    (h : J + K ≤ 2 * m * (I + O)) : I + O ≤ 2 * I := by
  apply le_of_mul_le_mul_left _ hm
  linarith
-- END READER cyl_mass

/-- At larger scales the extra curvature term has a favorable sign.
A nonpositive radial cutoff derivative then gives the required sign
for the derivative of the normalized Gaussian integral. -/
-- BEGIN READER cyl_scale
theorem cyl_scale (m t I J K D : ℝ) (ht : 1 ≤ t) (hk : 0 ≤ K) (hd : D ≤ 0)
    (h : 2 * m * t * I - J - 4 * (t - 1) * K + D = 0) :
    J - 2 * m * t * I ≤ 0 := by
  linarith [mul_nonneg (sub_nonneg.mpr ht) hk]
-- END READER cyl_scale

/-- Turning a nonnegative elliptic solution into a supersolution
of the heat equation with drift. -/
-- BEGIN READER cyl_heat
theorem cyl_heat (a K H L : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ K) (hh : 0 ≤ H)
    (he : L = (1 / 2 - K) * H) : 0 ≤ a / 2 * H - a * L := by
  rw [he]
  linarith [mul_nonneg (mul_nonneg ha hk) hh]
-- END READER cyl_heat

/-- A parallel tangent vector in the kernel has zero normal
derivative by symmetry of the shape operator. -/
-- BEGIN READER cyl_fixed
theorem cyl_fixed (A : E →ₗ[ℝ] E) (v w : E)
    (h : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hv : A v = 0) :
    ⟪A w, v⟫ = 0 := by
  rw [h, hv, inner_zero_right]
-- END READER cyl_fixed

/-- On the complementary slice the tangential projection of the
position vector belongs both to the kernel and to its orthogonal space. -/
-- BEGIN READER cyl_center
theorem cyl_center (A : E →ₗ[ℝ] E) (v : E) (h : A v = 0)
    (ho : ∀ w, A w = 0 → ⟪v, w⟫ = 0) : v = 0 := by
  exact inner_self_eq_zero.mp (ho v h)
-- END READER cyl_center

/-- On a round k-sphere the shrinker equation fixes the radius. -/
-- BEGIN READER cyl_radius
theorem cyl_radius (r k : ℝ) (hr : 0 < r) (h : 2 * (k / r) = r) :
    r = Real.sqrt (2 * k) := by
  have hr' : 2 * k = r ^ 2 := by
    field_simp at h
    linarith
  rw [hr', Real.sqrt_sq hr.le]
-- END READER cyl_radius

/-- The radial first integral of the plane curve bounds its
distance from the center once a lower bound for the exponential
has been inserted. -/
-- BEGIN READER cyl_curve
theorem cyl_curve (c r : ℝ) (hr : 0 < r)
    (h : c * (r ^ 2 / 4) ≤ r / 2) : c * r ≤ 2 := by
  apply le_of_mul_le_mul_left _ hr
  linarith
-- END READER cyl_curve

end RicciFlow.MeanCurvature
