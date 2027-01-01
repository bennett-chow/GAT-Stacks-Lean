/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of two affine backgrounds for the restart.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An affine change of the potential on the regular open

Changing the final representative by ddᶜb changes the potential F by
−(t/T)b. The prescribed initial value stays fixed. Use the bound
|t/T| C both to compare exceptional sets and to recover a uniform
error estimate for F in its original normalization.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace MMPCheck

variable {S : Type*} {F : ℝ → S → ℝ} {U b : S → ℝ} {T C d : ℝ}

private theorem affine_error_limit (T C : ℝ) :
    Tendsto (fun t : ℝ => |t / T| * C) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => |t / T| * C) :=
    (continuous_id'.div_const T).abs.mul continuous_const
  simpa using (h.tendsto 0).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

private theorem affine_error_bound (hb : ∀ x, |b x| ≤ C) (t : ℝ) (x : S) :
    dist (F t x) (F t x - t / T * b x) ≤ |t / T| * C := by
  rw [Real.dist_eq, sub_sub_cancel, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

private theorem trace_of_uniform_difference [MeasurableSpace S] {μ : Measure S}
    {G : ℝ → S → ℝ} {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (bound : ∀ t x, dist (F t x) (G t x) ≤ r t)
    (tr : TendstoInMeasure μ F (𝓝[>] 0) U) :
    TendstoInMeasure μ G (𝓝[>] 0) U := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have lim := tendstoInMeasure_iff_dist.mp tr (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hr.eventually (gt_mem_nhds (half_pos hε))] with t ht
  apply measure_mono
  intro x hx
  change ε ≤ dist (G t x) (U x) at hx
  change ε / 2 ≤ dist (F t x) (U x)
  have h := dist_triangle (G t x) (F t x) (U x)
  rw [dist_comm (G t x) (F t x)] at h
  change r t < ε / 2 at ht
  linarith only [hx, ht, h, bound t x]

/-- Both affine representatives give the same trace in measure. -/
theorem affine_trace_shift [MeasurableSpace S] {μ : Measure S} (hb : ∀ x, |b x| ≤ C) :
    TendstoInMeasure μ F (𝓝[>] 0) U ↔
      TendstoInMeasure μ (fun t x => F t x - t / T * b x) (𝓝[>] 0) U := by
  constructor
  · exact trace_of_uniform_difference (affine_error_limit T C)
      (affine_error_bound (F := F) (T := T) hb)
  · intro tr
    refine trace_of_uniform_difference (affine_error_limit T C) ?_ tr
    intro t x
    rw [dist_comm]
    exact affine_error_bound (F := F) (T := T) hb t x

/-- The corrected concavity is unchanged by subtracting a linear
function of time at each point. -/
theorem affine_concavity_shift (b : S → ℝ)
    (hc : ∀ x, ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t)) :
    ∀ x, ConcaveOn ℝ (Ioo 0 T)
      (fun t => F t x - t / T * b x - d * t * Real.log t) := by
  intro x
  have lin : ConvexOn ℝ (Ioo 0 T) (fun t => t / T * b x) := by
    refine ⟨(hc x).1, ?_⟩
    intro s _ t _ a c _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  apply ((hc x).sub lin).congr
  intro t _
  exact sub_right_comm (F t x) (d * t * Real.log t) (t / T * b x)

/-- The bound on each proper slab increases by at most C. -/
theorem affine_slab_shift (hT : 0 < T) (hb : ∀ x, |b x| ≤ C)
    (slab : ∀ a c : ℝ, 0 < a → a ≤ c → c < T →
      ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |F s x| ≤ L) :
    ∀ a c : ℝ, 0 < a → a ≤ c → c < T →
      ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |F s x - s / T * b x| ≤ L := by
  intro a c ha hac hc
  obtain ⟨L, hL⟩ := slab a c ha hac hc
  refine ⟨L + C, ?_⟩
  intro s hs x
  have hq : |s / T| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (ha.le.trans hs.1) hT.le)]
    exact (div_le_one hT).mpr (hs.2.trans hc.le)
  refine (abs_sub _ _).trans (add_le_add (hL s hs x) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans (hb x)

/-- Return to the original potential by adding |t/T| C to the error. -/
theorem affine_uniform_unshift (hb : ∀ x, |b x| ≤ C)
    (h : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |F t x - t / T * b x - U x| ≤ ε t) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |F t x - U x| ≤ ε t := by
  obtain ⟨ε, hε, bound⟩ := h
  refine ⟨fun t => |t / T| * C + ε t, ?_, ?_⟩
  · simpa only [zero_add] using (affine_error_limit T C).add hε
  filter_upwards [bound] with t ht
  intro x
  rw [← Real.dist_eq]
  refine (dist_triangle _ (F t x - t / T * b x) _).trans
    (add_le_add (affine_error_bound (F := F) (T := T) hb t x) ?_)
  rw [Real.dist_eq]
  exact ht x

end MMPCheck
