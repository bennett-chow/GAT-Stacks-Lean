/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimates for comparing Fisher deficit and pointed entropy

The hypotheses are scalar or measure theoretic. Identifying the inputs
using Ricci flow and evaluating the heat kernel on a quotient are separate
arguments. In particular no implication from small entropy to regularity
is assumed here or proved in this file.
-/

noncomputable section

open Real Set MeasureTheory Filter
open scoped Topology

namespace RicciFlow.Bamler.FisherScales

/-- Test an exponential moment against a density of mass m.
The logarithm in the conclusion is normalized by that mass. -/
-- BEGIN READER score_cost
theorem score_cost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T X : Ω → ℝ} {m : ℝ} (hm : 0 < m) (hT : ∀ᵐ x ∂μ, 0 ≤ T x)
    (hmass : (∫ x, T x ∂μ) = m) (it : Integrable T μ)
    (ip : Integrable (fun x => T x * X x) μ)
    (il : Integrable (fun x => T x * log (T x / m)) μ)
    (ie : Integrable (fun x => exp (X x)) μ) :
    (∫ x, T x * X x ∂μ) ≤
      (∫ x, T x * log (T x / m) ∂μ) + m * ((∫ x, exp (X x) ∂μ) - 1) := by
  have h : ∀ᵐ x ∂μ, T x * X x ≤
      T x * log (T x / m) + (m * exp (X x) - T x) := by
    filter_upwards [hT] with x hx
    rcases hx.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul, zero_add, sub_zero]
      positivity
    have hp : 0 < exp (X x) / (T x / m) := by positivity
    have hc := log_le_sub_one_of_pos hp
    rw [log_div (exp_pos _).ne' (div_pos h hm).ne', log_exp] at hc
    have hd := mul_le_mul_of_nonneg_left hc hx
    rw [mul_sub (T x) (_ / _), mul_one,
      show T x * (exp (X x) / (T x / m)) = m * exp (X x) by field_simp] at hd
    linarith only [hd]
  have he := integral_mono_ae ip (il.add ((ie.const_mul m).sub it)) h
  rw [integral_add' il ((ie.const_mul m).sub it), integral_sub' (ie.const_mul m) it,
    integral_const_mul, hmass] at he
  simpa only [mul_sub m _ 1, mul_one] using he
-- END READER score_cost

/-- A twice integrated energy. The two lower boundary terms have minus signs. -/
-- BEGIN READER weighted_second
theorem weighted_second {a b : ℝ} {W D Q : ℝ → ℝ} (hab : a ≤ b)
    (cW : ContinuousOn W (Icc a b)) (cD : ContinuousOn D (Icc a b))
    (cQ : ContinuousOn Q (Icc a b))
    (hW : ∀ t ∈ Ioo a b, HasDerivAt W (D t) t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt D (4 * Q t) t) :
    (∫ t in a..b, (b - t) ^ 2 * Q t) =
      (∫ t in a..b, W t) / 2 - (b - a) ^ 2 * D a / 4 - (b - a) * W a / 2 := by
  let P := fun t => (b - t) ^ 2 * D t + 2 * ((b - t) * W t)
  have cl : ContinuousOn (fun t => b - t) (Icc a b) :=
    continuousOn_const.sub continuousOn_id
  have cp : ContinuousOn P (Icc a b) :=
    ((cl.pow 2).mul cD).add (continuousOn_const.mul (cl.mul cW))
  have dp (t) (ht : t ∈ Ioo a b) :
      HasDerivAt P (4 * ((b - t) ^ 2 * Q t) - 2 * W t) t := by
    have h := (hasDerivAt_id' t).const_sub b
    convert (((h.pow 2).mul (hD t ht)).add ((h.mul (hW t ht)).const_mul 2)) using 1
    simp only [Pi.pow_apply]
    ring
  have iw : IntervalIntegrable W volume a b := cW.intervalIntegrable_of_Icc hab
  have iq : IntervalIntegrable (fun t => (b - t) ^ 2 * Q t) volume a b :=
    ((cl.pow 2).mul cQ).intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab cp dp
    ((iq.const_mul 4).sub (iw.const_mul 2))
  rw [intervalIntegral.integral_sub (iq.const_mul 4) (iw.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  unfold P at h
  linarith only [h]
-- END READER weighted_second

/-- The date derivative produces a boundary difference. -/
-- BEGIN READER date_sum
theorem date_sum {a b C : ℝ} {F D A : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F (D t) t)
    (id' : IntervalIntegrable D volume a b)
    (ia : IntervalIntegrable A volume a b)
    (h : ∀ t ∈ Icc a b, A t ≤ -C * D t) :
    (∫ t in a..b, A t) ≤ C * (F a - F b) := by
  have he := intervalIntegral.integral_mono_on hab ia (id'.const_mul (-C)) h
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd id'] at he
  linarith only [he]
-- END READER date_sum
/-- Only the integral of w is required. In the application g and w
are averages under the same conjugate heat laws. -/
-- BEGIN READER heat_average
theorem heat_average {a b K ε : ℝ} {g D w : ℝ → ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (he : 0 ≤ ε)
    (cg : ContinuousOn g (Icc a b)) (cd : ContinuousOn D (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g (D t) t)
    (iw : IntervalIntegrable w volume a b)
    (hw : ∀ t ∈ Icc a b, 0 ≤ w t)
    (h : ∀ t ∈ Icc a b, g t ≤ w t ∧ D t ≤ K * w t + ε) :
    (b - a) * g b ≤ (1 + (b - a) * K) * (∫ t in a..b, w t) + (b - a)^2 * ε := by
  let P := fun t => (t - a) * g t
  let A := fun t => g t + (t - a) * D t
  have cl : ContinuousOn (fun t => t - a) (Icc a b) :=
    continuousOn_id.sub continuousOn_const
  have cp : ContinuousOn P (Icc a b) := cl.mul cg
  have ia : IntervalIntegrable A volume a b :=
    (cg.add (cl.mul cd)).intervalIntegrable_of_Icc hab
  have hp (t) (ht : t ∈ Ioo a b) : HasDerivAt P (A t) t := by
    simpa only [one_mul, P, A, Pi.mul_def] using (((hasDerivAt_id' t).sub_const a).mul (hd t ht))
  have hle (t) (ht : t ∈ Icc a b) :
      A t ≤ (1 + (b - a) * K) * w t + (b - a) * ε := by
    have hn := add_nonneg (mul_nonneg hK (hw t ht)) he
    have hx := (mul_le_mul_of_nonneg_left (h t ht).2 (sub_nonneg.mpr ht.1)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hn)
    unfold A
    linarith only [(h t ht).1, hx]
  have ic := iw.const_mul (1 + (b - a) * K)
  have hu := intervalIntegral.integral_mono_on hab ia
    (ic.add (intervalIntegrable_const (c := (b - a) * ε))) hle
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab cp hp ia,
    intervalIntegral.integral_add ic intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hu
  unfold P at hu
  linarith only [hu]
-- END READER heat_average

/-- Score testing when the variance remainder has a cubic upper bound. -/
-- BEGIN READER projection_loss
theorem projection_loss {u j R A : ℝ} (hu : 0 < u) (hj : j ≤ 1) (hr : 0 ≤ R)
    (htest : 2 * u ≤ j * (2 * u + 4 * R)) (hR : R ≤ u ^ 3 * A) :
    1 - j ≤ 2 * u ^ 2 * A := by
  apply le_of_mul_le_mul_left _ hu
  linarith only [htest, hR, mul_le_mul_of_nonneg_right hj hr]
-- END READER projection_loss

/-- Change the lag to 1 - z / S. The amplitude P includes the normalization
by the original deficit and logarithm. A is the original Gaussian exponent. -/
-- BEGIN READER edge_profile
theorem edge_profile {ι : Type*} {l : Filter ι} (z : ℝ) (A S P : ι → ℝ)
    (hs : Tendsto S l atTop)
    (ha : Tendsto (fun i => A i / S i) l (𝓝 1))
    (hp : Tendsto P l (𝓝 2)) :
    Tendsto (fun i => P i * (exp (-A i / (1 - z / S i)) / exp (-A i)))
      l (𝓝 (2 * exp (-z))) := by
  have hi : Tendsto (fun i => (S i)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have ht : Tendsto (fun i => 1 - z / S i) l (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hi.const_mul z)
  have he : Tendsto (fun i => -A i / (1 - z / S i) - -A i) l (𝓝 (-z)) := by
    have hn : Tendsto (fun i => (-z) * (A i / S i) / (1 - z / S i)) l (𝓝 (-z)) := by
      simpa [Pi.div_def] using (ha.const_mul (-z)).div ht one_ne_zero
    refine hn.congr' ?_
    filter_upwards [hs.eventually (eventually_gt_atTop 0),
      ht.eventually (lt_mem_nhds zero_lt_one)] with i h₁ h₂
    have h₃ : 0 < S i - z := by
      have hz := (div_lt_iff₀ h₁).mp (show z / S i < 1 by linarith)
      linarith
    rw [show 1 - z / S i = (S i - z) / S i by field_simp]
    field_simp
    ring
  simp only [← exp_sub]
  exact hp.mul he.rexp
-- END READER edge_profile

end RicciFlow.Bamler.FisherScales
