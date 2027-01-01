/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Authors: RicciFlow contributors
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Point selection for a backward curvature interval

This is the selection step in the smooth canonical-neighborhood theorem.
The predicate may describe any proposed neighborhood model. No closedness of
the set on which the model fails or maximum on that set is required.
-/

open Set

namespace RicciFlow

/-- Starting from a point where the model fails and the curvature is positive,
select another such point. Throughout the preceding time interval of length
`H / Q`, every point with curvature at least `2 * Q` satisfies the model.
Only an upper bound on curvature during the original time slab is needed. -/
theorem exists_backward_point_of_failure {X : Type*}
    (curvature : X → ℝ → ℝ) (model : X → ℝ → Prop)
    {x₀ : X} {t₀ H : ℝ} (hH : 0 ≤ H)
    (hpos : 0 < curvature x₀ t₀) (hfail : ¬model x₀ t₀)
    (hbound : ∃ C : ℝ, ∀ x t, t ∈ Icc (t₀ - 2 * H / curvature x₀ t₀) t₀ →
      curvature x t ≤ C) :
    ∃ x t, ¬model x t ∧ curvature x₀ t₀ ≤ curvature x t ∧ t ≤ t₀ ∧
      t₀ - 2 * H / curvature x₀ t₀ ≤ t - 2 * H / curvature x t ∧
      ∀ y s, s ∈ Icc (t - H / curvature x t) t →
        2 * curvature x t ≤ curvature y s → model y s := by
  let a := t₀ - 2 * H / curvature x₀ t₀
  let values : Set ℝ := {q | ∃ x t, q = curvature x t ∧ ¬model x t ∧
    curvature x₀ t₀ ≤ q ∧ t ≤ t₀ ∧ a ≤ t - 2 * H / q}
  have hstart : curvature x₀ t₀ ∈ values := ⟨x₀, t₀, rfl, hfail, le_rfl, le_rfl, le_rfl⟩
  obtain ⟨C, hC⟩ := hbound
  have hbounded : BddAbove values := by
    refine ⟨C, ?_⟩
    rintro q ⟨x, t, rfl, _, hq, ht, ha⟩
    have hreserve := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hH) (hpos.le.trans hq)
    exact hC x t ⟨ha.trans (sub_le_self _ hreserve), ht⟩
  have hsup : 0 < sSup values := hpos.trans_le (le_csSup hbounded hstart)
  obtain ⟨q, ⟨x, t, rfl, hx, hq, ht, ha⟩, hhalf⟩ :=
    exists_lt_of_lt_csSup ⟨_, hstart⟩ (show sSup values / 2 < sSup values by linarith)
  refine ⟨x, t, hx, hq, ht, ha, ?_⟩
  intro y s hs hdouble
  by_contra hbad
  have hqpos := hpos.trans_le hq
  have hypos : 0 < curvature y s := by linarith
  have hreserve : 2 * H / curvature y s ≤ H / curvature x t := by
    apply (div_le_div_iff₀ hypos hqpos).2
    nlinarith [mul_nonneg hH (sub_nonneg.mpr hdouble)]
  have hmem : curvature y s ∈ values := by
    refine ⟨y, s, rfl, hbad, by linarith, hs.2.trans ht, ?_⟩
    have htwo : 2 * H / curvature x t = 2 * (H / curvature x t) := by
      rw [mul_div_assoc]
    linarith [hs.1]
  linarith [le_csSup hbounded hmem]

/-- For a sequence of initial failures at times at least one with curvatures
tending to infinity, select failures at times at least one half. The preceding
intervals may be taken to have lengths tending to infinity in rescaled time.
This is the point-selection conclusion of Kleiner–Lott, Lemma 52.9. -/
theorem exists_backward_sequence_of_failures {X : ℕ → Type*}
    (curvature : (i : ℕ) → X i → ℝ → ℝ) (model : (i : ℕ) → X i → ℝ → Prop)
    (x₀ : (i : ℕ) → X i) (t₀ : ℕ → ℝ) (ht₀ : ∀ i, 1 ≤ t₀ i)
    (hpos : ∀ i, 0 < curvature i (x₀ i) (t₀ i))
    (hinfty : Filter.Tendsto (fun i => curvature i (x₀ i) (t₀ i)) Filter.atTop Filter.atTop)
    (hfail : ∀ i, ¬model i (x₀ i) (t₀ i))
    (hbound : ∀ i, ∃ C : ℝ, ∀ x t, t ∈ Icc (t₀ i - 1 / 2) (t₀ i) → curvature i x t ≤ C) :
    ∃ (x : (i : ℕ) → X i) (t H : ℕ → ℝ),
      Filter.Tendsto (fun i => curvature i (x i) (t i)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto H Filter.atTop Filter.atTop ∧
      ∀ i, 0 < H i ∧ 1 / 2 ≤ t i ∧ t i ≤ t₀ i ∧ ¬model i (x i) (t i) ∧
        ∀ y s, s ∈ Icc (t i - H i / curvature i (x i) (t i)) (t i) →
          2 * curvature i (x i) (t i) ≤ curvature i y s → model i y s := by
  let q (i : ℕ) := curvature i (x₀ i) (t₀ i)
  let H (i : ℕ) := q i / 4
  have hH (i) : 0 < H i := div_pos (hpos i) (by norm_num)
  have hslab (i) : 2 * H i / curvature i (x₀ i) (t₀ i) = 1 / 2 := by
    dsimp [H, q]
    field_simp [(hpos i).ne']
    ring
  have select (i) := exists_backward_point_of_failure (curvature i) (model i)
    (hH i).le (hpos i) (hfail i) (by simpa only [hslab i] using hbound i)
  choose x t hbad hq hup hlo hgood using select
  refine ⟨x, t, H, Filter.tendsto_atTop_mono hq hinfty, ?_, ?_⟩
  · exact (Filter.tendsto_atTop.2 fun b => (Filter.tendsto_atTop.1 hinfty (4 * b)).mono
      fun i hi => (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by
        simpa [mul_comm] using hi))
  · intro i
    have h := hlo i
    rw [hslab i] at h
    have reserve := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hH i).le)
      ((hpos i).le.trans (hq i))
    exact ⟨hH i, by linarith [ht₀ i], hup i, hbad i, hgood i⟩

end RicciFlow
