/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # A weighted minimum in the local surface Harnack argument

The compact space indexes marked local flows. The curvature R, the
quantity H and the data entering the minimum test come from those
flows. We assume the geometric differential identities at each
positive-curvature minimum and bounds for H with arbitrarily small
powers of R. No continuity of H is required at a zero of R.
-/

open Set Real Filter Topology

namespace RicciFlow.Geometry.PeakHarnack

-- BEGIN READER two_directions
theorem two_directions (p q b : ℝ) :
    (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2 + 2 * b ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg b]
-- END READER two_directions

-- BEGIN READER weighted_test
theorem weighted_test {a r h p q b g d : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hh : h < 0) (hg : 0 ≤ g)
    (ht : p + q = h) (hd : d = -a * h * g)
    (hp : 2 * (p ^ 2 + q ^ 2 + 2 * b ^ 2) + 2 * (1 - a) * d +
      (a * r + a * (1 - a) * g) * h ≤ 0) : -a * r ≤ h := by
  have hs : h ^ 2 ≤ 2 * (p ^ 2 + q ^ 2 + 2 * b ^ 2) := ht ▸ two_directions p q b
  have hn := mul_nonneg (mul_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr ha.2.le))
      (neg_nonneg.mpr hh.le)) hg
  rw [hd] at hp
  have he : h * (h + a * r) ≤ 0 := by
    linarith only [hs, hn, hp]
  by_contra! hc
  exact (mul_pos_of_neg_of_neg hh (by linarith : h + a * r < 0)).not_ge he
-- END READER weighted_test

variable {X : Type*} [TopologicalSpace X] {R H : X → ℝ}

-- BEGIN READER extend_zero
theorem extend_zero {a K : ℝ} (ha : 0 < a) (hr : ∀ x, 0 ≤ R x)
    (hc : Continuous R) (hu : ∀ x, 0 < R x → ContinuousAt H x)
    (hb : ∀ x, 0 < R x → R x ^ (a / 2) * |H x| ≤ K) :
    Continuous (fun x => R x ^ a * H x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases (hr x).eq_or_lt with h | h
  · have hhalf : 0 < a / 2 := by positivity
    have ht := ((hc.continuousAt (x := x)).rpow_const (.inr hhalf.le)).tendsto.mul_const K
    rw [← h, zero_rpow hhalf.ne', zero_mul] at ht
    change Tendsto _ _ (𝓝 (R x ^ a * H x))
    rw [← h, zero_rpow ha.ne', zero_mul, tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze ht (fun y => abs_nonneg _) ?_
    intro y
    simp only [Function.comp_apply]
    rcases (hr y).eq_or_lt with hy | hy
    · rw [← hy, zero_rpow ha.ne', zero_rpow hhalf.ne', zero_mul, zero_mul, abs_zero]
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos hy a)]
    calc
      _ = R y ^ (a / 2) * (R y ^ (a / 2) * |H y|) := by
        rw [← mul_assoc, ← rpow_add hy, add_halves]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb y hy) (rpow_nonneg hy.le _)
  · exact ((hc.continuousAt (x := x)).rpow_const (.inr ha.le)).mul (hu x h)
-- END READER extend_zero

/-- The necessary conditions at a minimum with positive scalar curvature.
The transverse symmetric matrix has entries p, q, b, with b off diagonal.
The squared gradient of u is g, and d pairs the gradients of u and H. -/
def MinimumTest (R H : X → ℝ) : Prop :=
  ∀ a ∈ Ioo (0 : ℝ) 1, ∀ x, 0 < R x →
    (∀ y, R x ^ a * H x ≤ R y ^ a * H y) →
    ∃ p q b g d : ℝ, 0 ≤ g ∧ p + q = H x ∧ d = -a * H x * g ∧
      2 * (p ^ 2 + q ^ 2 + 2 * b ^ 2) + 2 * (1 - a) * d +
        (a * R x + a * (1 - a) * g) * H x ≤ 0

variable [CompactSpace X]

-- BEGIN READER minimum_value
theorem minimum_value {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hr : ∀ x, R x ∈ Icc (0 : ℝ) 1)
    (hw : Continuous (fun x => R x ^ a * H x)) (hm : MinimumTest R H)
    (y : X) : -a ≤ R y ^ a * H y := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn ⟨y, mem_univ _⟩ hw.continuousOn
  have ht : ∀ z, R x ^ a * H x ≤ R z ^ a * H z := fun z => hx (mem_univ z)
  apply le_trans _ (ht y)
  have hn := (hr x).1
  have hu := (hr x).2
  have ha' := ha.1
  rcases hn.eq_or_lt with h | hp
  · rw [← h, zero_rpow ha'.ne', zero_mul]
    exact neg_nonpos.mpr ha'.le
  rcases lt_or_ge (H x) 0 with h | h
  · obtain ⟨p, q, b, g, d, hg, ht', hd, he⟩ := hm a ha x hp ht
    have hv := weighted_test ha h hg ht' hd he
    have hb := mul_le_of_le_one_right ha'.le hu
    have hw' := rpow_le_one hn hu ha'.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hw') (neg_nonneg.mpr h.le)]
  · exact (neg_nonpos.mpr ha'.le).trans (mul_nonneg (rpow_nonneg hn _) h)
-- END READER minimum_value

-- BEGIN READER remove_power
theorem remove_power (hr : ∀ x, R x ∈ Icc (0 : ℝ) 1)
    (hc : Continuous R) (hu : ∀ x, 0 < R x → ContinuousAt H x)
    (hb : ∀ a : ℝ, 0 < a → ∃ K, ∀ x, 0 < R x → R x ^ a * |H x| ≤ K)
    (hm : MinimumTest R H) {x : X} (hx : 0 < R x) : 0 ≤ H x := by
  have hl : Tendsto (fun a : ℝ => R x ^ a * H x + a) (𝓝[>] 0) (𝓝 (H x)) := by
    have ht := ((continuousAt_const_rpow (b := (0 : ℝ)) hx.ne').mul
      (continuousAt_const (y := H x))).add continuousAt_id
    have hs := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ht.tendsto
    simp only [Pi.add_apply, Pi.mul_apply, id_eq, rpow_zero, one_mul, add_zero] at hs
    exact hs
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with a ha ha'
  have h : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, ha'⟩
  obtain ⟨K, hk⟩ := hb (a / 2) (half_pos h.1)
  have hw := extend_zero h.1 (fun y => (hr y).1) hc hu hk
  exact neg_le_iff_add_nonneg.mp (minimum_value h hr hw hm x)
-- END READER remove_power

-- BEGIN READER equality_square
theorem equality_square {p q b : ℝ} (hp : 2 * (p ^ 2 + q ^ 2 + 2 * b ^ 2) ≤ 0) :
    p = 0 ∧ q = 0 ∧ b = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg b]
-- END READER equality_square

end RicciFlow.Geometry.PeakHarnack
