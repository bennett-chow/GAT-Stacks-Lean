/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a bound on the spatial derivative to a comparison of two values

The integral comparison uses the ratio of a modulus Q to its argument.
The probability law is arbitrary. The differential estimates on a Ricci flow
and the choice of Q are separate mathematical inputs.
-/

noncomputable section

open Real Set MeasureTheory Filter
open scoped Topology

namespace RicciFlow.Bamler.RelativeEntropy

/-- At a point of equality one can differentiate with the optimizer frozen. -/
-- BEGIN READER frozen_touch
theorem frozen_touch {u v : ℝ → ℝ} {a b x : ℝ}
    (hu : HasDerivAt u a x) (hv : HasDerivAt v b x)
    (h : ∀ᶠ t in 𝓝 x, u t ≤ v t) (he : u x = v x) : a = b := by
  have hm : IsLocalMin (fun t => v t - u t) x := by
    filter_upwards [h] with t ht
    change v x - u x ≤ v t - u t
    rw [he, sub_self]
    exact sub_nonneg.mpr ht
  have hz := hm.hasDerivAt_eq_zero (hv.sub hu)
  exact (sub_eq_zero.mp hz).symm
-- END READER frozen_touch

/-- The energy of a difference, controlled by two increasing second moments. -/
-- BEGIN READER potential_energy
theorem potential_energy {a b : ℝ} {F G U V D : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn F (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (hu : ∀ t ∈ Ioo a b, HasDerivAt F (U t) t)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt G (V t) t)
    (iu : IntervalIntegrable U volume a b) (iv : IntervalIntegrable V volume a b)
    (id' : IntervalIntegrable D volume a b)
    (hd : ∀ t ∈ Icc a b, 16 * D t ≤ U t + V t) :
    16 * (∫ t in a..b, D t) ≤ F b - F a + (G b - G a) := by
  have h := intervalIntegral.integral_mono_on hab (id'.const_mul 16) (iu.add iv) hd
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iu iv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf hu iu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg hv iv] at h
  exact h
-- END READER potential_energy

/-- Combine a concave upper envelope and a bound on the remainder slope. -/
-- BEGIN READER tangent_merge
theorem tangent_merge {w m q r s g h e : ℝ}
    (hs : s ≤ r) (hq : q ≤ w)
    (hg : g ≤ q * r + s * (m - q))
    (hh : h ≤ s * (w - m) + e) :
    g + h ≤ w * r + e := by
  linarith only [hg, hh, mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hs)]
-- END READER tangent_merge

/-- The tangent bound for the primitive of the reciprocal of Q. -/
-- BEGIN READER primitive_tangent
theorem primitive_tangent {Q : ℝ → ℝ} {δ z : ℝ}
    (hp : ∀ x > 0, 0 < Q x) (hc : ContinuousOn Q (Ioi 0))
    (hm : MonotoneOn Q (Ioi 0)) (hd : 0 < δ) (hz : 0 < z) :
    (∫ x in δ..z, (Q x)⁻¹) ≤ (z - δ) / Q δ := by
  have ih (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable (fun x => (Q x)⁻¹) volume a b := by
    have hh : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_le hx.1
    exact ((hc.mono hh).inv₀ fun x hx => (hp x (hh hx)).ne').intervalIntegrable_of_Icc hab
  rcases le_total δ z with h | h
  · have c := intervalIntegral.integral_mono_on h (ih δ z hd h)
      (intervalIntegrable_const (c := (Q δ)⁻¹)) fun x hx =>
        inv_anti₀ (hp δ hd) (hm hd (hd.trans_le hx.1) hx.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using c
  · have c := intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (c := (Q δ)⁻¹)) (ih z δ hz h) fun x hx =>
        inv_anti₀ (hp x (hz.trans_le hx.1)) (hm (hz.trans_le hx.1) hd hx.2)
    rw [intervalIntegral.integral_symm, div_eq_mul_inv]
    rw [intervalIntegral.integral_const, smul_eq_mul] at c
    linarith only [c]
-- END READER primitive_tangent
/-- Pass from the spatial comparison to the mean distance under a probability law. -/
-- BEGIN READER mean_cost
theorem mean_cost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X D : Ω → ℝ} {Q : ℝ → ℝ} {δ w : ℝ}
    (hp : ∀ x > 0, 0 < Q x) (hc : ContinuousOn Q (Ioi 0))
    (hm : MonotoneOn Q (Ioi 0)) (hd : 0 < δ)
    (hw : 0 < w) (hx : ∀ᵐ z ∂μ, 0 < X z)
    (ix : Integrable X μ) (id' : Integrable D μ) (hmass : (∫ z, X z ∂μ) ≤ δ)
    (hstep : ∀ᵐ z ∂μ, (∫ t in X z..w, (Q t)⁻¹) ≤ D z) :
    (∫ t in δ..w, (Q t)⁻¹) ≤ ∫ z, D z ∂μ := by
  have ih (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      IntervalIntegrable (fun x => (Q x)⁻¹) volume a b := by
    have hh : uIcc a b ⊆ Ioi (0 : ℝ) := fun _ hx => (lt_min ha hb).trans_le hx.1
    exact ((hc.mono hh).inv₀ fun x hx => (hp x (hh hx)).ne').intervalIntegrable
  have h : ∀ᵐ z ∂μ, (∫ t in δ..w, (Q t)⁻¹) ≤ (X z - δ) / Q δ + D z := by
    filter_upwards [hx, hstep] with z hz hs
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ih δ (X z) hd hz) (ih (X z) w hz hw)]
    exact add_le_add (primitive_tangent hp hc hm hd hz) hs
  have ia : Integrable (fun z => (X z - δ) / Q δ) μ :=
    (ix.sub (integrable_const δ)).div_const _
  have hi := integral_mono_ae (integrable_const _) (ia.add id') h
  simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at hi
  rw [integral_add ia id', integral_div, integral_sub ix (integrable_const δ),
    integral_const, probReal_univ, one_smul] at hi
  exact hi.trans (add_le_of_nonpos_left
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmass) (hp δ hd).le))
-- END READER mean_cost

/-- A nonincreasing ratio Q(x)/x gives a relative estimate. -/
-- BEGIN READER relative_cost
theorem relative_cost {Q : ℝ → ℝ} {δ w H : ℝ}
    (hp : ∀ x > 0, 0 < Q x) (hc : ContinuousOn Q (Ioi 0))
    (hr : AntitoneOn (fun x => Q x / x) (Ioi 0))
    (hd : 0 < δ) (hh : 0 ≤ H)
    (hcost : (∫ t in δ..w, (Q t)⁻¹) ≤ H) :
    w ≤ δ * exp (H * (Q δ / δ)) := by
  have hd' := hp δ hd
  rcases le_total w δ with hz | hz
  · exact hz.trans (le_mul_of_one_le_right hd.le
      (one_le_exp (mul_nonneg hh (div_pos hd' hd).le)))
  have hw := hd.trans_le hz
  have hs : Icc δ w ⊆ Ioi (0 : ℝ) := fun _ hx => hd.trans_le hx.1
  have ii : IntervalIntegrable (fun x => (Q x)⁻¹) volume δ w :=
    ((hc.mono hs).inv₀ fun x hx => (hp x (hs hx)).ne').intervalIntegrable_of_Icc hz
  have it : IntervalIntegrable (fun t : ℝ => t⁻¹) volume δ w :=
    (continuousOn_id.inv₀ fun x hx => (hd.trans_le hx.1).ne').intervalIntegrable_of_Icc hz
  have h := intervalIntegral.integral_mono_on hz it (ii.mul_const (Q δ / δ)) (by
    intro t ht
    have ht' : 0 < t := hs ht
    have hq := hp t ht'
    have h1 : Q t / t ≤ Q δ / δ := hr hd ht' ht.1
    calc
      t⁻¹ = (Q t)⁻¹ * (Q t / t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hq).le)
  rw [integral_inv_of_pos hd hw, intervalIntegral.integral_mul_const] at h
  have hf := h.trans (mul_le_mul_of_nonneg_right hcost (div_pos hd' hd).le)
  rw [mul_comm δ, ← div_le_iff₀ hd, ← log_le_iff_le_exp (div_pos hw hd)]
  exact hf
-- END READER relative_cost

/-- The quadratic cost in the exponent of a shifted Gaussian integral. -/
-- BEGIN READER shift_gain
theorem shift_gain {a b c D : ℝ} {u v f : ℝ → ℝ}
    (hab : a ≤ b) (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (du : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t)
    (dv : ∀ t ∈ Ioo a b, HasDerivAt v (f t) t)
    (hi : IntervalIntegrable f volume a b)
    (hf : ∀ t ∈ Icc a b, c ≤ f t ∧ f t ≤ D) :
    let E := u b - u a - (b - a) * v a
    c * (b - a) ^ 2 / 2 ≤ E ∧ E ≤ D * (b - a) ^ 2 / 2 := by
  let g := fun t => (b - t) * v t + u t
  have hl : ContinuousOn (fun t => b - t) (Icc a b) := continuousOn_const.sub continuousOn_id
  have dg (t) (ht : t ∈ Ioo a b) : HasDerivAt g ((b - t) * f t) t := by
    convert ((((hasDerivAt_id' t).const_sub b).mul (dv t ht)).add (du t ht)) using 1
    ring
  have il := hl.intervalIntegrable_of_Icc hab (μ := volume)
  have ig := hi.continuousOn_mul (g := fun t => b - t) (by rwa [uIcc_of_le hab])
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((hl.mul hv).add hu) dg ig
  have hv' : (∫ t in a..b, b - t) = (b - a)^2 / 2 := by
    have cid : IntervalIntegrable (fun t : ℝ => t) volume a b :=
      continuous_id.intervalIntegrable a b
    rw [intervalIntegral.integral_sub intervalIntegrable_const cid,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  have h1 := intervalIntegral.integral_mono_on hab (il.mul_const c) ig
    (fun t ht => mul_le_mul_of_nonneg_left (hf t ht).1 (sub_nonneg.mpr ht.2))
  have h2 := intervalIntegral.integral_mono_on hab ig (il.mul_const D)
    (fun t ht => mul_le_mul_of_nonneg_left (hf t ht).2 (sub_nonneg.mpr ht.2))
  rw [intervalIntegral.integral_mul_const, hv', he] at h1 h2
  dsimp [g] at h1 h2 ⊢
  constructor <;> linarith only [h1, h2]
-- END READER shift_gain

end RicciFlow.Bamler.RelativeEntropy
