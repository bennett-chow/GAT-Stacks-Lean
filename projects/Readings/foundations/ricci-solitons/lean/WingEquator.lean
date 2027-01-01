/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The equator of a reflected steady soliton

The radial and level curvature identities are geometric inputs. We check
the scalar reduction, two changes of unknown and comparison of a primitive
with a moving denominator. The real parameter at the end is the curvature
phase minus the term lost when one integrates along the potential levels.
-/

open Set Real Filter
open scoped Topology

namespace RicciFlow.Geometry.WingEquator

-- BEGIN READER orbit
theorem orbit {u b D v k : ℝ} (hu : 0 < u)
    (he : u ^ 2 * k = b * (1 - v) - u * D) :
    D / u + b * v / u ^ 2 + k = b / u ^ 2 := by
  field_simp
  linarith
-- END READER orbit

-- BEGIN READER clock
theorem clock {T Z W q j b : ℝ} (hT : 0 < T)
    (he : q * ((W * T - Z ^ 2) / (2 * T ^ 2)) + Z / (2 * T) - j / (2 * T)
      = b / (2 * T)) :
    q * W + Z = b + j + q * Z ^ 2 / T := by
  field_simp at he ⊢
  linarith
-- END READER clock

-- BEGIN READER primitive
theorem primitive {T Z q J : ℝ → ℝ} {s b j W Q : ℝ}
    (ht : HasDerivAt T (Z s) s) (hz : HasDerivAt Z W s)
    (hq : HasDerivAt q Q s) (hj : HasDerivAt J j s)
    (he : q s * W + Z s = b + j + q s * (Z s) ^ 2 / T s) :
    HasDerivAt (fun t => T t + q t * Z t - b * t - J t)
      (Q * Z s + q s * (Z s) ^ 2 / T s) s := by
  convert ((ht.add (hq.mul hz)).sub ((hasDerivAt_id' s).const_mul b)).sub hj using 1
  linarith
-- END READER primitive

-- BEGIN READER corrected
theorem corrected {T Z q A L : ℝ → ℝ} {s b j W Q : ℝ}
    (hT : 0 < T s) (ht : HasDerivAt T (Z s) s) (hz : HasDerivAt Z W s)
    (hq : HasDerivAt q Q s)
    (ha : HasDerivAt A (Q * Z s + q s * (Z s) ^ 2 / T s) s)
    (hl : HasDerivAt L (j * Z s / T s) s)
    (he : q s * W + Z s = b + j + q s * (Z s) ^ 2 / T s) :
    HasDerivAt (fun t => A t + q t * (Z t) ^ 2 / (2 * T t) - b * log (T t) - L t)
      (Q * (Z s + (Z s) ^ 2 / (2 * T s)) +
        (q s * Z s / 2 - (1 - q s) * T s) * (Z s) ^ 2 / (T s) ^ 2) s := by
  have hk := (hq.mul (hz.fun_pow 2)).div (ht.const_mul 2) (by positivity)
  convert ((ha.add hk).sub ((ht.log hT.ne').const_mul b)).sub hl using 1
  have hm := congrArg (fun y => y * Z s / T s) he
  simp only [Pi.mul_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one]
  field_simp at hm ⊢
  linarith
-- END READER corrected

-- BEGIN READER remainder
theorem remainder {T Z q Q C M : ℝ} (hT : 1 ≤ T)
    (hq : 0 ≤ q) (hQ : 0 ≤ Q) (hq1 : q ≤ 1)
    (hz : 0 ≤ Z) (hm : Z ≤ M) (hc : (1 - q) * T ≤ C) :
    |Q * (Z + Z ^ 2 / (2 * T)) +
      (q * Z / 2 - (1 - q) * T) * Z ^ 2 / T ^ 2| ≤
      Q * (M + M ^ 2 / 2) + (M / 2 + C) * M ^ 2 / T ^ 2 := by
  have hp : 0 < T := by linarith
  have hM : 0 ≤ M := hz.trans hm
  have hC := (mul_nonneg (sub_nonneg.mpr hq1) hp.le).trans hc
  have h1 : |q * Z / 2 - (1 - q) * T| ≤ M / 2 + C := by
    have h0 : q * Z ≤ M := (mul_le_of_le_one_left hz hq1).trans hm
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hq hz, mul_nonneg (sub_nonneg.mpr hq1) hp.le]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]
    gcongr
    linarith
  · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg Z), abs_of_nonneg (sq_nonneg T)]
    gcongr
-- END READER remainder

-- BEGIN READER average
theorem average {f g df dg : ℝ → ℝ}
    (hf : ∀ᶠ x in atTop, HasDerivAt f (df x) x)
    (hg : ∀ᶠ x in atTop, HasDerivAt g (dg x) x)
    (hd : ∀ᶠ x in atTop, 0 < dg x) (hi : Tendsto g atTop atTop)
    (hl : Tendsto (fun x => df x / dg x) atTop (𝓝 0)) :
    Tendsto (fun x => f x / g x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε / 2 := by linarith
  have hv : ∀ᶠ x in atTop, |df x / dg x| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.mp hl (ε / 2) he)
  obtain ⟨a, ha⟩ := eventually_atTop.1
    (hf.and (hg.and (hd.and (hv.and (hi.eventually (eventually_gt_atTop 0))))))
  have hw := hi.eventually (eventually_gt_atTop (|f a| / (ε / 2)))
  filter_upwards [hw, eventually_gt_atTop a, hi.eventually (eventually_gt_atTop (g a))]
    with x hx hax hga
  have c1 : ContinuousOn f (Icc a x) :=
    fun t ht => (ha t ht.1).1.continuousAt.continuousWithinAt
  have c2 : ContinuousOn g (Icc a x) :=
    fun t ht => (ha t ht.1).2.1.continuousAt.continuousWithinAt
  obtain ⟨r, hr, hh⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f df hax c1
    (fun t ht => (ha t ht.1.le).1) g dg c2 (fun t ht => (ha t ht.1.le).2.1)
  obtain ⟨_, _, hrp, hs, _⟩ := ha r hr.1.le
  have hap := (ha a le_rfl).2.2.2.2
  have hgp := hap.trans hga
  have hdiff : f x - f a = (g x - g a) * (df r / dg r) := by
    rw [← mul_div_assoc, eq_div_iff hrp.ne']
    exact hh.symm
  have hupper : |f x - f a| < (g x - g a) * (ε / 2) := by
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hga)]
    exact mul_lt_mul_of_pos_left hs (sub_pos.mpr hga)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hgp, div_lt_iff₀ hgp]
  have hsmall := (div_lt_iff₀ he).mp hx
  have htri : |f x| ≤ |f x - f a| + |f a| := by
    simpa using abs_add_le (f x - f a) (f a)
  nlinarith [mul_pos hap he]
-- END READER average

-- BEGIN READER scaled
theorem scaled {A r D : ℝ → ℝ} {s δ : ℝ}
    (hs : 0 < s) (ha : 0 < A s) (hd : A s + 2 + δ ≠ 0)
    (ha' : HasDerivAt A (D s / s) s)
    (hr : HasDerivAt r (1 / (A s + 2 + δ)) s) :
    HasDerivAt (fun x => r x - x / A x)
      ((D s - (2 + δ) / (1 + (2 + δ) / A s)) / (A s) ^ 2) s ∧
    HasDerivAt (fun x => x / (A x) ^ 2)
      ((1 - 2 * D s / A s) / (A s) ^ 2) s := by
  have hp : 1 + (2 + δ) / A s = (A s + 2 + δ) / A s := by
    field_simp
    ring
  constructor
  · convert hr.sub ((hasDerivAt_id' s).div ha' ha.ne') using 1
    rw [hp, div_div_eq_mul_div]
    field_simp
    ring
  · convert (hasDerivAt_id' s).div (ha'.fun_pow 2) (by positivity) using 1
    field_simp
    ring
-- END READER scaled

-- BEGIN READER integrate
theorem integrate {A r D δ : ℝ → ℝ}
    (ha : Tendsto A atTop atTop) (hd : Tendsto D atTop (𝓝 2))
    (he : Tendsto δ atTop (𝓝 0))
    (hi : Tendsto (fun s => s / (A s) ^ 2) atTop atTop)
    (hda : ∀ᶠ s in atTop, HasDerivAt A (D s / s) s)
    (hdr : ∀ᶠ s in atTop, HasDerivAt r (1 / (A s + 2 + δ s)) s) :
    Tendsto (fun s => (r s - s / A s) / (s / (A s) ^ 2)) atTop (𝓝 0) := by
  let n := fun s => D s - (2 + δ s) / (1 + (2 + δ s) / A s)
  let d := fun s => 1 - 2 * D s / A s
  have hc : Tendsto (fun s => 2 + δ s) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add he
  have hh : Tendsto (fun s => 1 + (2 + δ s) / A s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hc.div_atTop ha)
  have hn : Tendsto n atTop (𝓝 0) := by
    simpa [n] using hd.sub (hc.div hh one_ne_zero)
  have hden : Tendsto d atTop (𝓝 1) := by
    simpa [d] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hd).div_atTop ha)
  have hpos := ha.eventually (eventually_gt_atTop 0)
  have hboth : ∀ᶠ s in atTop,
      HasDerivAt (fun x => r x - x / A x) (n s / (A s) ^ 2) s ∧
      HasDerivAt (fun x => x / (A x) ^ 2) (d s / (A s) ^ 2) s := by
    filter_upwards [hpos, eventually_gt_atTop (0 : ℝ), hc.eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ) < 2)), hda, hdr] with s h1 h2 h3 h4 h5
    exact scaled h2 h1 (by linarith) h4 h5
  refine average (df := fun s => n s / (A s) ^ 2) (dg := fun s => d s / (A s) ^ 2)
    (hboth.mono fun _ h => h.1) (hboth.mono fun _ h => h.2) ?_ hi ?_
  · filter_upwards [hpos, hden.eventually (lt_mem_nhds zero_lt_one)] with s h1 h2
    exact div_pos h2 (by positivity)
  · have ht : Tendsto (fun s => n s / d s) atTop (𝓝 0) := by
      simpa [Pi.div_def] using hn.div hden one_ne_zero
    apply ht.congr'
    filter_upwards [hpos] with s h
    exact (div_div_div_cancel_right₀ (pow_ne_zero 2 h.ne') _ _).symm
-- END READER integrate

-- BEGIN READER invert
theorem invert {A r : ℝ → ℝ} (ha : Tendsto A atTop atTop)
    (he : Tendsto (fun s => (r s - s / A s) / (s / (A s) ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun s => s / r s - A s) atTop (𝓝 0) := by
  let e := fun s => (r s - s / A s) / (s / (A s) ^ 2)
  have hd : Tendsto (fun s => 1 + e s / A s) atTop (𝓝 1) := by
    simpa [e] using (tendsto_const_nhds (x := (1 : ℝ))).add (he.div_atTop ha)
  have hv : Tendsto (fun s => -e s / (1 + e s / A s)) atTop (𝓝 0) := by
    simpa [e, Pi.div_def] using he.neg.div hd one_ne_zero
  apply hv.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 0), eventually_gt_atTop (0 : ℝ),
    hd.eventually (lt_mem_nhds zero_lt_one)] with s h1 h2 h3
  have h4 : 1 + e s / A s = r s * A s / s := by
    dsimp [e]
    field_simp
    ring
  have h5 : r s ≠ 0 := by
    intro h
    rw [h4, h, zero_mul, zero_div] at h3
    exact lt_irrefl _ h3
  rw [h4]
  dsimp [e]
  field_simp
  ring
-- END READER invert

end RicciFlow.Geometry.WingEquator
