/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.SeparatedMap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscInverse

/-! # Uniqueness of inverse branches near an entire disc -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Continuous inverse branches with the given local center
germs. No compatibility between different branches is assumed. -/
def nativeDiscLifts {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (R : X → ℝ) (y : X → E) (I : X → E → X) : Prop :=
  Continuous R ∧ (∀ x, 0 < R x) ∧ Continuous y ∧
  ∀ x, ContinuousOn (I x) (ball (y x) (2 * R x)) ∧
    (∀ w ∈ ball (y x) (2 * R x), y (I x w) = w) ∧
    ∀ᶠ a in 𝓝 x, I x (y a) = a

/-- One lift works on every nearby disc, with a strict margin
on both sides, including at the permitted radial boundary. -/
def nativeDiscOverlapContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (R : X → ℝ) (y : X → E) (I : X → E → X),
    nativeDiscLifts R y I →
    (∀ x, ContinuousAt (I x) (y x) ∧ I x (y x) = x ∧ ∀ᶠ w in 𝓝 (y x), y (I x w) = w) ∧
    ∀ x, ∀ᶠ a in 𝓝 x, ∀ v : E, ‖v‖ ≤ R a → ∀ z ∈ ball (0 : ℂ) (3 / 2),
      let w := y a + z • v
      w ∈ ball (y a) (2 * R a) ∧ w ∈ ball (y x) (2 * R x) ∧ I a w = I x w

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]

private theorem projection_injective (R : X → ℝ) (y : X → E) (I : X → E → X)
    (h : nativeDiscLifts R y I) : IsLocallyInjective y := by
  rw [isLocallyInjective_iff_nhds]
  intro x
  refine ⟨{a | I x (y a) = a}, (h.2.2.2 x).2.2, ?_⟩
  intro a ha b hb he
  exact (show I x (y a) = a from ha).symm.trans ((congrArg (I x) he).trans hb)

variable [NormedSpace ℂ E]

private theorem line_margin (x a v : E) (r s : ℝ) (hr : 0 < r)
    (hs : dist a x + 3 / 2 * r < 2 * s) (hv : ‖v‖ ≤ r)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) (3 / 2)) :
    a + z • v ∈ ball a (2 * r) ∩ ball x (2 * s) := by
  have hnorm : ‖z‖ < 3 / 2 := by simpa only [mem_ball, dist_zero_right] using hz
  have hd : dist (a + z • v) a < 3 / 2 * r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hnorm hr)
  exact ⟨mem_ball.mpr (by linarith only [hd, hr]),
    mem_ball.mpr ((dist_triangle _ a _).trans_lt (by linarith only [hs, hd]))⟩

/-- On the convex intersection the lifts agree at the nearby
center. Local injectivity and separation propagate this agreement. -/
theorem native_disc_overlap : nativeDiscOverlapContract := by
  intro X E _ _ _ _ R y I h
  obtain ⟨hr, hp, hy, hi⟩ := h
  constructor
  · intro x
    have hb := ball_mem_nhds (y x) (mul_pos zero_lt_two (hp x))
    exact ⟨(hi x).1.continuousAt hb, (hi x).2.2.self_of_nhds,
      (eventually_mem_set.mpr hb).mono (hi x).2.1⟩
  intro x
  have hm : ∀ᶠ a in 𝓝 x, dist (y a) (y x) + 3 / 2 * R a < 2 * R x := by
    have hc : Continuous (fun a => dist (y a) (y x) + 3 / 2 * R a) :=
      (hy.dist continuous_const).add (continuous_const.mul hr)
    apply hc.continuousAt.eventually (gt_mem_nhds _)
    simp only [dist_self, zero_add]
    linarith only [hp x]
  filter_upwards [hm, (hi x).2.2] with a ha hax
  let S := ball (y a) (2 * R a) ∩ ball (y x) (2 * R x)
  have haS : y a ∈ S :=
    ⟨mem_ball_self (mul_pos zero_lt_two (hp a)), mem_ball.mpr (by linarith only [ha, hp a])⟩
  have he : EqOn (I a) (I x) S := by
    apply (T2Space.isSeparatedMap y).eqOn_of_comp_eqOn
      (projection_injective R y I ⟨hr, hp, hy, hi⟩)
      (((convex_ball _ _).inter (convex_ball _ _)).isPreconnected)
      ((hi a).1.mono inter_subset_left) ((hi x).1.mono inter_subset_right) _ haS
      ((hi a).2.2.self_of_nhds.trans hax.symm)
    exact fun w hw => ((hi a).2.1 w hw.1).trans ((hi x).2.1 w hw.2).symm
  intro v hv z hz w
  have hw : w ∈ S := line_margin _ _ v _ _ (hp a) ha hv z hz
  exact ⟨hw.1, hw.2, he hw⟩

end DifferentialGeometry.PDE.RicciFlow
end
