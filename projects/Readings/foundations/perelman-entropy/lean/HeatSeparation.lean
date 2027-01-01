/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation of heat laws

The main one-dimensional result is a Liouville lemma for a defect measure
after convolution. The geometric argument producing the inequalities and
the compactness used to extract the measure are in the written proof.
-/

noncomputable section

namespace RicciFlow.Bamler.HeatSeparation

open Filter MeasureTheory Set Real
open scoped Topology

/-- A monotone slope with an integrable majorant for its square vanishes. -/
-- BEGIN READER monotone_slope_zero
theorem monotone_slope_zero {q A : ℝ → ℝ} (hq : Monotone q)
    (hint : Integrable A) (hbound : ∀ x, q x ^ 2 ≤ A x) (x : ℝ) : q x = 0 := by
  rcases lt_trichotomy (q x) 0 with hx | he | hx
  · have hsub : Iic x ⊆ {y | q x ^ 2 ≤ A y} := by
      intro y hy
      have hle : q y ≤ q x := hq hy
      exact le_trans (by nlinarith) (hbound y)
    have hfin := lt_of_le_of_lt (measure_mono hsub)
      (hint.measure_ge_lt_top (sq_pos_of_ne_zero hx.ne))
    rw [volume_Iic] at hfin
    exact (lt_irrefl _ hfin).elim
  · exact he
  · have hsub : Ici x ⊆ {y | q x ^ 2 ≤ A y} := by
      intro y hy
      have hle : q x ≤ q y := hq hy
      exact le_trans (by nlinarith) (hbound y)
    have hfin := lt_of_le_of_lt (measure_mono hsub)
      (hint.measure_ge_lt_top (sq_pos_of_ne_zero hx.ne'))
    rw [volume_Ici] at hfin
    exact (lt_irrefl _ hfin).elim
-- END READER monotone_slope_zero

/-- The logarithmic slope of one plus the smoothed defect is monotone. -/
-- BEGIN READER defect_slope_monotone
theorem defect_slope_monotone {m p r A : ℝ → ℝ}
    (hm : ∀ x, 0 ≤ m x) (ha : ∀ x, 0 ≤ A x)
    (hp : ∀ x, HasDerivAt m (p x) x) (hr : ∀ x, HasDerivAt p (r x) x)
    (hconv : ∀ x, A x ≤ r x) (hgram : ∀ x, p x ^ 2 ≤ m x * A x) :
    Monotone (fun x => p x / (1 + m x)) := by
  have hd (x : ℝ) :
      HasDerivAt (fun t => p t / (1 + m t))
        ((r x * (1 + m x) - p x * p x) / (1 + m x) ^ 2) x :=
    (hr x).div ((hp x).const_add 1) (by dsimp; linarith [hm x])
  refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) ?_
  intro x
  rw [(hd x).deriv]
  apply div_nonneg _ (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left (hconv x) (hm x), hgram x, ha x, hconv x]
-- END READER defect_slope_monotone

/-- The same slope has square bounded pointwise by the energy density. -/
-- BEGIN READER defect_slope_energy
theorem defect_slope_energy {m p A : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ A)
    (hgram : p ^ 2 ≤ m * A) : (p / (1 + m)) ^ 2 ≤ A := by
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 + m))]
  have hb : m ≤ (1 + m) ^ 2 := by nlinarith [sq_nonneg m]
  exact hgram.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb ha)
-- END READER defect_slope_energy

/-- Liouville lemma for the smoothed defect on the whole real line. -/
-- BEGIN READER defect_constant
theorem defect_constant {m p r A : ℝ → ℝ}
    (hm : ∀ x, 0 ≤ m x) (ha : ∀ x, 0 ≤ A x)
    (hp : ∀ x, HasDerivAt m (p x) x) (hr : ∀ x, HasDerivAt p (r x) x)
    (hconv : ∀ x, A x ≤ r x) (hgram : ∀ x, p x ^ 2 ≤ m x * A x)
    (hint : Integrable A) (x y : ℝ) : m x = m y := by
  have hmono := defect_slope_monotone hm ha hp hr hconv hgram
  have hs (t : ℝ) := monotone_slope_zero hmono hint
    (fun z => defect_slope_energy (hm z) (ha z) (hgram z)) t
  refine is_const_of_deriv_eq_zero (fun t => (hp t).differentiableAt) ?_ x y
  intro t
  rw [(hp t).deriv]
  exact (div_eq_zero_iff.mp (hs t)).resolve_right (by linarith [hm t])
-- END READER defect_constant

/-- A constant density cannot remain constant under exponential tilt
unless it vanishes. -/
-- BEGIN READER zero_after_tilt
theorem zero_after_tilt {c d : ℝ} (h : ∀ x : ℝ, exp x * c = d) : c = 0 := by
  have he : exp 1 ≠ exp 0 := exp_injective.ne one_ne_zero
  by_contra hc
  exact he (mul_right_cancel₀ hc ((h 1).trans (h 0).symm))
-- END READER zero_after_tilt

/-- A translated test of the tilted measure can be written using a
translated test of the original measure. -/
-- BEGIN READER tilt_test
theorem tilt_test (μ : Measure ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    (∫ y, exp y * φ (x - y) ∂μ) =
      exp x * ∫ y, exp (-(x - y)) * φ (x - y) ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_assoc, ← exp_add, show x + -(x - y) = y by ring]
-- END READER tilt_test

/-- If all translates have the same integral, both before and after tilt,
the weighted integral of the given test vanishes. -/
-- BEGIN READER defect_test_zero
theorem defect_test_zero (μ : Measure ℝ) (φ : ℝ → ℝ)
    (hleft : ∀ x y : ℝ, (∫ z, exp (-(x - z)) * φ (x - z) ∂μ) =
      ∫ z, exp (-(y - z)) * φ (y - z) ∂μ)
    (hright : ∀ x y : ℝ, (∫ z, exp z * φ (x - z) ∂μ) =
      ∫ z, exp z * φ (y - z) ∂μ) :
    (∫ z, exp z * φ (-z) ∂μ) = 0 := by
  have hc : (∫ z, exp (-(0 - z)) * φ (0 - z) ∂μ) = 0 := by
    apply zero_after_tilt (d := ∫ z, exp z * φ (0 - z) ∂μ)
    intro x
    rw [hleft 0 x, ← tilt_test, hright x 0]
  simpa only [zero_sub, neg_neg] using hc
-- END READER defect_test_zero

/-- A quadratic bound for the energy on a truncated range of log ratios. -/
-- BEGIN READER energy_truncation
theorem energy_truncation {M E K : ℝ} (hm : 1 ≤ M) (he : 0 ≤ E) (hk : 0 ≤ K)
    (h : E ≤ 2 * M * Real.sqrt K * Real.sqrt (E + K)) :
    E ≤ 8 * M ^ 2 * K := by
  by_cases hsmall : E ≤ K
  · exact hsmall.trans (le_mul_of_one_le_left hk (by nlinarith [sq_nonneg (M - 1)]))
  have hp : 0 < E := lt_of_le_of_lt hk (lt_of_not_ge hsmall)
  have hs := pow_le_pow_left₀ he h 2
  rw [mul_pow, mul_pow, sq_sqrt hk, sq_sqrt (add_nonneg he hk)] at hs
  apply le_of_mul_le_mul_left _ hp
  nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (show 0 ≤ M ^ 2 * K by positivity)]
-- END READER energy_truncation

/-- The limiting scalar Stein variable is half the centered observation.
The hypotheses are the integrated variance, divergence and pairing bounds. -/
-- BEGIN READER stein_equality
theorem stein_equality {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Z : Ω → ℝ) (B : ℝ)
    (ix : Integrable (fun w => X w ^ 2) μ) (iz : Integrable (fun w => Z w ^ 2) μ)
    (ic : Integrable (fun w => X w * Z w) μ)
    (hx : ∫ w, X w ^ 2 ∂μ ≤ 2 * B) (hz : ∫ w, Z w ^ 2 ∂μ ≤ B / 2)
    (hc : ∫ w, X w * Z w ∂μ = B) : ∀ᵐ w ∂μ, Z w = X w / 2 := by
  let d (w : Ω) := X w ^ 2 + 4 * Z w ^ 2 - 4 * (X w * Z w)
  have hd (w : Ω) : d w = (X w - 2 * Z w) ^ 2 := by unfold d; ring
  have hn : 0 ≤ d := fun w => (hd w).symm ▸ sq_nonneg _
  have hi : Integrable d μ := (ix.add (iz.const_mul 4)).sub (ic.const_mul 4)
  have he : ∫ w, d w ∂μ = 0 := by
    apply le_antisymm _ (integral_nonneg hn)
    unfold d
    have ia : Integrable (fun w => X w ^ 2 + 4 * Z w ^ 2) μ := ix.add (iz.const_mul 4)
    rw [integral_sub ia (ic.const_mul 4),
      integral_add ix (iz.const_mul 4), integral_const_mul, integral_const_mul]
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp he] with w hw
  have hs : (X w - 2 * Z w) ^ 2 = 0 := (hd w).symm.trans hw
  linarith [sq_eq_zero_iff.mp hs]
-- END READER stein_equality

/-- In log age, the scalar separation satisfies a linear equation.
On every open connected interval of positive overlap it has this solution. -/
-- BEGIN READER inverse_age
theorem inverse_age {U : Set ℝ} (ho : IsOpen U) (hc : IsPreconnected U)
    (B : ℝ → ℝ) (hd : ∀ x ∈ U, HasDerivAt B (-B x) x)
    {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) : exp x * B x = exp y * B y := by
  have he (a : ℝ) (ha : a ∈ U) :
      HasDerivAt (fun w => exp w * B w) 0 a := by
    have ha₁ := (hasDerivAt_exp a).mul (hd a ha)
    rw [mul_neg, add_neg_cancel] at ha₁
    exact ha₁
  exact ho.is_const_of_deriv_eq_zero hc
    (fun a ha => (he a ha).differentiableAt.differentiableWithinAt)
    (fun a ha => (he a ha).deriv) hx hy
-- END READER inverse_age

/-- Unit mass fixes the mean of the limiting normal log likelihood. -/
-- BEGIN READER likelihood_mean
theorem likelihood_mean {m B : ℝ} (h : exp (m + B) = 1) : m = -B := by
  have h0 : m + B = 0 := exp_injective (h.trans exp_zero.symm)
  linarith
-- END READER likelihood_mean

/-- The similarity at the second age is a power of the first similarity. -/
-- BEGIN READER affinity_power
theorem affinity_power {C a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (exp (-(C / a) / 4)) ^ (a / b) = exp (-(C / b) / 4) := by
  rw [← Real.exp_mul]
  congr 1
  field_simp
-- END READER affinity_power

/-- Sum posterior weights over events of large probability under the reference law.
Only the lower bounds on these restricted integrals are required. -/
-- BEGIN READER posterior_count
theorem posterior_count {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset ι) (p : ι → Ω → ℝ) (c : ℝ)
    (hi : ∀ i ∈ s, Integrable (p i) μ)
    (hl : ∀ i ∈ s, c ≤ ∫ w, p i w ∂μ)
    (hs : ∀ᵐ w ∂μ, ∑ i ∈ s, p i w ≤ 1) :
    (s.card : ℝ) * c ≤ 1 := by
  calc
    _ = ∑ _i ∈ s, c := by simp
    _ ≤ ∑ i ∈ s, ∫ w, p i w ∂μ := Finset.sum_le_sum hl
    _ = ∫ w, ∑ i ∈ s, p i w ∂μ := (integral_finsetSum s hi).symm
    _ ≤ ∫ _w, (1 : ℝ) ∂μ :=
      integral_mono_ae (integrable_finsetSum s hi) (integrable_const _) hs
    _ = 1 := by simp
-- END READER posterior_count

end RicciFlow.Bamler.HeatSeparation
