/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scalar three-time estimate with an accumulated error

Here Q is a bounded primitive. Its derivative need not be uniformly small.
The application takes P to be the logarithm of a positive truncated energy.
-/

open Set

namespace RicciFlow.IntegratedFrequency

/-- The factor in the comparison of the two secants. -/
noncomputable def factor (C a T : ℝ) : ℝ :=
  C * (Real.exp (C * (T - a)) * (1 + C))

-- BEGIN READER frequency_spread
/-- A correction by the error still to come gives a scalar integrating factor. -/
theorem frequency_spread {N Q n q : ℝ → ℝ} {a T s t C : ℝ}
    (hC : 0 ≤ C) (cN : ContinuousOn N (Icc a T)) (cQ : ContinuousOn Q (Icc a T))
    (dN : ∀ x ∈ Ioo a T, HasDerivAt N (n x) x)
    (dQ : ∀ x ∈ Ioo a T, HasDerivAt Q (q x) x)
    (hN : ∀ x ∈ Icc a T, 0 ≤ N x) (hQ : ∀ x ∈ Icc a T, Q x ∈ Icc (0 : ℝ) 1)
    (hder : ∀ x ∈ Ioo a T, n x ≤ C * (1 + N x + q x))
    (hs : s ∈ Icc a T) (ht : t ∈ Icc a T) (hst : s ≤ t) :
    1 + N t ≤ Real.exp (C * (T - a)) * (1 + C) * (1 + N s) := by
  let G := fun x => 1 + N x + C * (1 - Q x)
  let w := fun x : ℝ => Real.exp (C * (T - x))
  have hG (x : ℝ) (hx : x ∈ Icc a T) : 1 + N x ≤ G x :=
    le_add_of_nonneg_right (mul_nonneg hC (sub_nonneg.mpr (hQ x hx).2))
  have hd (x : ℝ) (hx : x ∈ Ioo a T) :
      HasDerivAt (fun y => w y * G y)
        (w x * (C * (-1)) * G x + w x * (n x + C * (-q x))) x := by
    have hw := (((hasDerivAt_id' x).const_sub T).const_mul C).exp
    have hg := ((dN x hx).const_add 1).add (((dQ x hx).const_sub 1).const_mul C)
    exact hw.mul hg
  have hc : ContinuousOn G (Icc a T) :=
    (continuousOn_const.add cN).add (continuousOn_const.mul (continuousOn_const.sub cQ))
  have hanti : AntitoneOn (fun y => w y * G y) (Icc a T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a T)
    · exact (show Continuous w by unfold w; fun_prop).continuousOn.mul hc
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd x hx).deriv]
      have hcG := mul_le_mul_of_nonneg_left (hG x (Ioo_subset_Icc_self hx)) hC
      have hh : n x - C * q x ≤ C * G x := by linarith only [hcG, hder x hx]
      have hw : 0 ≤ w x := (Real.exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left hh hw]
  have hG0 (x : ℝ) (hx : x ∈ Icc a T) : 0 ≤ G x :=
    le_trans (by linarith only [hN x hx]) (hG x hx)
  have hwt : 1 ≤ w t := Real.one_le_exp_iff.mpr (mul_nonneg hC (sub_nonneg.mpr ht.2))
  have hws : w s ≤ Real.exp (C * (T - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 _) hC)
  have hu : G s ≤ (1 + C) * (1 + N s) := by
    unfold G
    linarith only [mul_nonneg hC (hN s hs), mul_nonneg hC (hQ s hs).1]
  calc
    1 + N t ≤ G t := hG t ht
    _ ≤ w t * G t := le_mul_of_one_le_left (hG0 t ht) hwt
    _ ≤ w s * G s := hanti hs ht hst
    _ ≤ Real.exp (C * (T - a)) * ((1 + C) * (1 + N s)) :=
      mul_le_mul hws hu (hG0 s hs) (Real.exp_pos _).le
    _ = _ := (mul_assoc _ _ _).symm
-- END READER frequency_spread

-- BEGIN READER compare_secants
/-- Compare a late drop with an early drop using two mean value points. -/
theorem compare_secants {U V u v : ℝ → ℝ} {a b T K : ℝ}
    (hab : a < b) (hbt : b < T)
    (cU : ContinuousOn U (Icc a b)) (cV : ContinuousOn V (Icc b T))
    (dU : ∀ s ∈ Ioo a b, HasDerivAt U (u s) s)
    (dV : ∀ t ∈ Ioo b T, HasDerivAt V (v t) t)
    (h : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo b T, -v t ≤ K * (-u s)) :
    (b - a) * (V b - V T) ≤ K * (T - b) * (U a - U b) := by
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope U u hab cU dU
  obtain ⟨t, ht, htslope⟩ := exists_hasDerivAt_eq_slope V v hbt cV dV
  have ha := sub_pos.mpr hab
  have hb := sub_pos.mpr hbt
  have heu := (eq_div_iff ha.ne').mp hslope
  have hev := (eq_div_iff hb.ne').mp htslope
  rw [show V b - V T = -(v t * (T - b)) by linarith only [hev],
    show U a - U b = -(u s * (b - a)) by linarith only [heu]]
  linarith only [mul_le_mul_of_nonneg_right (h s hs t ht) (mul_pos ha hb).le]
-- END READER compare_secants

-- BEGIN READER power_bound
/-- Exponentiate a comparison of weighted logarithms of positive numbers. -/
theorem power_bound {x y z u v B : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (huv : 0 < u + v)
    (h : (u + v) * Real.log y ≤ u * Real.log x + v * Real.log z + (u + v) * B) :
    y ≤ Real.exp B * x ^ (u / (u + v)) * z ^ (v / (u + v)) := by
  have hx' := Real.rpow_pos_of_pos hx (u / (u + v))
  have hz' := Real.rpow_pos_of_pos hz (v / (u + v))
  have he := Real.exp_pos B
  rw [← Real.log_le_log_iff hy (mul_pos (mul_pos he hx') hz'),
    Real.log_mul (mul_pos he hx').ne' hz'.ne', Real.log_mul he.ne' hx'.ne',
    Real.log_exp, Real.log_rpow hx, Real.log_rpow hz]
  field_simp
  linarith only [h]
-- END READER power_bound

-- BEGIN READER three_time_bound
/-- Control the middle energy by the endpoint energies. The differential
inequalities and positivity hold before removing the spatial cutoff. -/
theorem three_time_bound {E N Q p n q : ℝ → ℝ} {a b T C : ℝ}
    (hab : a < b) (hbt : b < T) (hC : 1 ≤ C)
    (hE : ∀ x ∈ Icc a T, 0 < E x)
    (cP : ContinuousOn (fun x => Real.log (E x)) (Icc a T))
    (cN : ContinuousOn N (Icc a T)) (cQ : ContinuousOn Q (Icc a T))
    (dP : ∀ x ∈ Ioo a T, HasDerivAt (fun y => Real.log (E y)) (p x) x)
    (dN : ∀ x ∈ Ioo a T, HasDerivAt N (n x) x)
    (dQ : ∀ x ∈ Ioo a T, HasDerivAt Q (q x) x)
    (hN : ∀ x ∈ Icc a T, 0 ≤ N x) (hQ : ∀ x ∈ Icc a T, Q x ∈ Icc (0 : ℝ) 1)
    (hder : ∀ x ∈ Ioo a T, n x ≤ C * (1 + N x + q x))
    (hlo : ∀ x ∈ Ioo a T, -C * (1 + N x + q x) ≤ p x)
    (hhi : ∀ x ∈ Ioo a T, p x ≤ -N x + C * (1 + q x)) :
    let u := factor C a T * (T - b)
    let v := b - a
    E b ≤ Real.exp ((C + 1) * (T - a) + C) *
      E a ^ (u / (u + v)) * E T ^ (v / (u + v)) := by
  let K := factor C a T
  let P := fun x => Real.log (E x)
  let U := fun x => P x - C * Q x - (C + 1) * x
  let V := fun x => P x + C * Q x
  let du := fun x => p x - C * q x - (C + 1) * 1
  let dv := fun x => p x + C * q x
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hk : 0 ≤ K := mul_nonneg hc
    (mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one hc))
  have cu : ContinuousOn U (Icc a b) := by
    have con : ContinuousOn U (Icc a T) :=
      (cP.sub (continuousOn_const.mul cQ)).sub (continuousOn_const.mul continuousOn_id)
    exact con.mono (Icc_subset_Icc le_rfl hbt.le)
  have cv : ContinuousOn V (Icc b T) := by
    have con : ContinuousOn V (Icc a T) := cP.add (continuousOn_const.mul cQ)
    exact con.mono (Icc_subset_Icc hab.le le_rfl)
  have uder (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt U (du x) x := by
    have hm : x ∈ Ioo a T := ⟨hx.1, hx.2.trans hbt⟩
    exact ((dP x hm).sub ((dQ x hm).const_mul C)).sub ((hasDerivAt_id' x).const_mul _)
  have vder (x : ℝ) (hx : x ∈ Ioo b T) : HasDerivAt V (dv x) x := by
    have hm : x ∈ Ioo a T := ⟨hab.trans hx.1, hx.2⟩
    exact (dP x hm).add ((dQ x hm).const_mul C)
  have point (s : ℝ) (hs : s ∈ Ioo a b) (t : ℝ) (ht : t ∈ Ioo b T) :
      -dv t ≤ K * (-du s) := by
    have si : s ∈ Ioo a T := ⟨hs.1, hs.2.trans hbt⟩
    have ti : t ∈ Ioo a T := ⟨hab.trans ht.1, ht.2⟩
    have spread := frequency_spread hc cN cQ dN dQ hN hQ hder
      (Ioo_subset_Icc_self si) (Ioo_subset_Icc_self ti) (hs.2.trans ht.1).le
    calc
      -dv t ≤ C * (1 + N t) := by unfold dv; linarith only [hlo t ti]
      _ ≤ K * (1 + N s) := by
        unfold K factor
        rw [mul_assoc C]
        exact mul_le_mul_of_nonneg_left spread hc
      _ ≤ K * (-du s) := mul_le_mul_of_nonneg_left (by unfold du; linarith only [hhi s si]) hk
  have drop := compare_secants hab hbt cu cv uder vder point
  let B := (C + 1) * (T - a) + C
  have hat := (hab.trans hbt).le
  have ha : a ∈ Icc a T := left_mem_Icc.mpr hat
  have hb : b ∈ Icc a T := ⟨hab.le, hbt.le⟩
  have ht : T ∈ Icc a T := right_mem_Icc.mpr hat
  have early : U a - U b ≤ P a - P b + B := by
    unfold U B
    linarith only [mul_le_mul_of_nonneg_left (hQ b hb).2 hc,
      mul_nonneg hc (hQ a ha).1, mul_nonneg (add_nonneg hc zero_le_one) (sub_nonneg.mpr hbt.le)]
  have late : P b - P T - B ≤ V b - V T := by
    unfold V B
    linarith only [mul_le_mul_of_nonneg_left (hQ T ht).2 hc,
      mul_nonneg hc (hQ b hb).1, mul_nonneg (add_nonneg hc zero_le_one) (sub_nonneg.mpr hat)]
  have h₁ := mul_le_mul_of_nonneg_left late (sub_nonneg.mpr hab.le)
  have h₂ := mul_le_mul_of_nonneg_left early (mul_nonneg hk (sub_nonneg.mpr hbt.le))
  have hlog : (K * (T - b) + (b - a)) * P b ≤
      K * (T - b) * P a + (b - a) * P T + (K * (T - b) + (b - a)) * B := by
    linarith only [h₁, drop, h₂]
  exact power_bound (hE a ha) (hE b hb) (hE T ht)
    (add_pos_of_nonneg_of_pos (mul_nonneg hk (sub_nonneg.mpr hbt.le)) (sub_pos.mpr hab)) hlog
-- END READER three_time_bound

end RicciFlow.IntegratedFrequency
