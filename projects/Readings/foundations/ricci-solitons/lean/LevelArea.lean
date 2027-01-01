/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From signed integral estimates to the areas of potential levels

These are the calculus and summation steps. The geometric estimates and the
identification of flux, area and their error are inputs from the text.
-/

namespace RicciFlow.Geometry.LevelArea

open Filter Set MeasureTheory
open scoped Topology

/-- Use either sign of a bounded ratio, with an integrable error added to its derivative. -/
-- BEGIN READER finite_loss
theorem finite_loss {a C : ℝ} {L G g : ℝ → ℝ}
    (hc : ContinuousOn L (Ici a)) (hg : ContinuousOn g (Ici a))
    (hd : ∀ t ≥ a, HasDerivAt G (g t) t) (hb : ∀ t ≥ a, G t ≤ C)
    (hle : ∀ t ≥ a, 0 ≤ L t ∧ L t ≤ g t) :
    IntegrableOn L (Ioi a) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (C - G a) a
    (b := fun t : ℝ => t) (fun t => ?_) tendsto_id ?_
  · exact ((hc.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  filter_upwards [eventually_ge_atTop a] with t ht
  have sub : uIcc a t ⊆ Ici a := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hi : IntervalIntegrable g volume a t := (hg.mono sub).intervalIntegrable
  have hm := intervalIntegral.integral_mono_on ht
    ((hc.mono sub).norm.intervalIntegrable) hi (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hle x hx.1).1]
      exact (hle x hx.1).2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (sub hx)) hi] at hm
  exact hm.trans (sub_le_sub (hb t ht) le_rfl)
-- END READER finite_loss

/-- Both linear pieces of the scalar test give a strictly positive contribution
away from the cylindrical value, with room for a perturbation of the drift. -/
-- BEGIN READER scalar_test
theorem scalar_test {s a b w e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : |w - s * (s - 1)| ≤ e) :
    (s < a → a * (1 - a) - e ≤ (1 - s) * (a - s) - w) ∧
    (b < s → b * (b - 1) - e ≤ (1 - s) * (s - b) + w) := by
  constructor
  · intro hs
    linarith [(abs_le.mp he).2, mul_lt_mul_of_pos_left hs ha]
  · intro hs
    linarith [(abs_le.mp he).1, mul_lt_mul_of_pos_left hs hb]
-- END READER scalar_test

/-- Each new dyadic range inherits half the previous bound plus a summable increment. -/
-- BEGIN READER dyadic_sum
theorem dyadic_sum {z w : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable w) (hstep : ∀ i, z (i + 1) ≤ z i / 2 + w i) :
    Summable z := by
  apply summable_of_sum_range_le hz (c := 2 * (z 0 + ∑' i, w i))
  intro n
  have h : ∑ i ∈ Finset.range n, (z (i + 1) - z i) ≤
      ∑ i ∈ Finset.range n, (w i - z i / 2) :=
    Finset.sum_le_sum (fun i _ => by linarith [hstep i])
  rw [Finset.sum_range_sub, Finset.sum_sub_distrib, ← Finset.sum_div] at h
  linarith [hz n, hs.sum_le_tsum (Finset.range n) (fun i _ => hw i)]
-- END READER dyadic_sum

/-- Along a strictly concave line segment at equal heights the two endpoint
directional derivatives have opposite strict signs, including for a critical level. -/
-- BEGIN READER concave_chord
theorem concave_chord {F : ℝ → ℝ} {a b : ℝ} (hab : a < b) (he : F a = F b)
    (hc : ContinuousOn F (Icc a b)) (hd : DifferentiableOn ℝ F (Ioo a b))
    (hc' : ContinuousOn (deriv F) (Icc a b))
    (h₂ : ∀ t ∈ Ioo a b, deriv (deriv F) t < 0) :
    0 < deriv F a ∧ deriv F b < 0 := by
  have hm := strictAntiOn_of_deriv_neg (convex_Icc a b) hc'
    (by simpa only [interior_Icc] using h₂)
  obtain ⟨c, h, eq⟩ := exists_deriv_eq_slope F hab hc hd
  rw [he, sub_self, zero_div] at eq
  have hmem : c ∈ Icc a b := Ioo_subset_Icc_self h
  have left := hm (left_mem_Icc.mpr hab.le) hmem h.1
  have right := hm hmem (right_mem_Icc.mpr hab.le) h.2
  rw [eq] at left right
  exact ⟨left, right⟩
-- END READER concave_chord

/-- Compare the area density with the normalized flux density, including where
the latter vanishes. -/
-- BEGIN READER area_gap
theorem area_gap {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ 1 - Real.sqrt (1 - x) ∧ 1 - Real.sqrt (1 - x) ≤ x := by
  have h := Real.sqrt_le_one.mpr (show 1 - x ≤ 1 by linarith)
  refine ⟨sub_nonneg.mpr h, ?_⟩
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr h1), Real.sqrt_nonneg (1 - x)]
-- END READER area_gap

/-- From the two potential sublevel limits and a vanishing normalized gap
recover the area coefficient in the variable t. -/
-- BEGIN READER area_limit
theorem area_limit {A V R E : ℝ → ℝ} {L : ℝ}
    (hv : Tendsto (fun t => V t / t) atTop (𝓝 L))
    (hr : Tendsto (fun t => R t / t) atTop (𝓝 L))
    (he : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, 0 ≤ A t / Real.sqrt t - (2 * V t - R t) / t ∧
      A t / Real.sqrt t - (2 * V t - R t) / t ≤ E t) :
    Tendsto (fun t => A t / Real.sqrt t) atTop (𝓝 L) := by
  have hf : Tendsto (fun t => (2 * V t - R t) / t) atTop (𝓝 L) := by
    simpa only [sub_div, mul_div_assoc, show 2 * L - L = L by ring] using
      (hv.const_mul 2).sub hr
  have hg : Tendsto (fun t => A t / Real.sqrt t - (2 * V t - R t) / t)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (h.mono fun _ ht => ht.1) (h.mono fun _ ht => ht.2)
  simpa only [sub_add_cancel, zero_add] using hg.add hf
-- END READER area_limit

end RicciFlow.Geometry.LevelArea
