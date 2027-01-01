/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A reciprocal scalar comparison on potential levels

Here k is the dimension minus one, w the shifted potential, R the scalar
curvature and q = (1/R - 2/k)/w. We prove a real inequality and an exterior
maximum argument. The differential identities and the second derivative test
at a local maximum are geometric inputs, as is the initial bound at infinity.
-/

namespace RicciFlow.Geometry.ReciprocalLevels

/-- Difference of the two drift bounds at a contact, with d = q + e.
The squared normal component is kept separate from the other k directions. -/
theorem contact_difference {k w R q B C G d e : ℝ} (hk : 0 < k) (hw : 0 < w)
    (hr : 0 < R) (hv : 1 / R = 2 / k + w * q)
    (hb : B = R * w * q) (hc : C = (k - 3 + (3 * k - 1) * B) / 8)
    (hg : G = w + (k - 1) / 2 - R) (hd : d = q + e) :
    -1 / R + 2 * ((R ^ 2 * d / 2) ^ 2 + (R + R ^ 2 * d / 2) ^ 2 / k) / R ^ 2 +
      2 * R * G * d ^ 2 - (q * (1 - w) + e * (1 - w + G / w)) =
    R * (w + 2 * C) * q ^ 2 +
      e * (w - 1 + 1 / (2 * w) + 3 * B * (1 - 1 / (2 * w)) +
        (3 * k - 1) * B ^ 2 / (2 * w)) + e ^ 2 * (2 * R * (w + C)) := by
  have rel : 2 / k * R = 1 - B := by
    rw [hb]
    have h := (div_eq_iff hr.ne').mp hv
    linarith only [h]
  have rk : R = k * (1 - B) / 2 := by
    rw [← rel]
    field_simp
  have norm : 2 * ((R ^ 2 * d / 2) ^ 2 + (R + R ^ 2 * d / 2) ^ 2 / k) / R ^ 2 =
      2 / k + (2 / k * R) * d + (R ^ 2 + (2 / k * R) * R / 2) / 2 * d ^ 2 := by
    field_simp
    ring
  have quad : (R ^ 2 + (1 - B) * R / 2) / 2 + 2 * R * G = 2 * R * (w + C) := by
    rw [hc, hg, rk]
    ring
  have g : G = w - 1 / 2 + k * B / 2 := by
    rw [hg, rk]
    ring
  rw [norm, rel, neg_div, hv]
  rw [show - (2 / k + w * q) + (2 / k + (1 - B) * d +
      (R ^ 2 + (1 - B) * R / 2) / 2 * d ^ 2) + 2 * R * G * d ^ 2 =
      -w * q + (1 - B) * d + 2 * R * (w + C) * d ^ 2 by rw [← quad]; ring]
  have linear : -B + 4 * R * (w + C) * q + w - G / w =
      w - 1 + 1 / (2 * w) + 3 * B * (1 - 1 / (2 * w)) +
        (3 * k - 1) * B ^ 2 / (2 * w) := by
    rw [g, hc, hb]
    field_simp
    ring
  rw [← linear, hd, hb]
  ring

/-- The lower bound strictly exceeds the upper one at every positive interior
contact. The penalty coefficient e may vanish, which gives strict comparison. -/
theorem contact_gap {k w R q e : ℝ} (hk : 1 ≤ k) (hw : 1 / 2 < w)
    (hr : 0 < R) (hq : 0 < q) (he : 0 ≤ e) (hv : 1 / R = 2 / k + w * q) :
    q * (1 - w) + e * (1 - w + (w + (k - 1) / 2 - R) / w) <
      -1 / R + 2 * ((R ^ 2 * (q + e) / 2) ^ 2 +
        (R + R ^ 2 * (q + e) / 2) ^ 2 / k) / R ^ 2 +
        2 * R * (w + (k - 1) / 2 - R) * (q + e) ^ 2 := by
  let B := R * w * q
  let C := (k - 3 + (3 * k - 1) * B) / 8
  have pw : 0 < w := by linarith
  have pk : 0 < k := by linarith
  have pb : 0 < B := by unfold B; positivity
  have pk' : 0 < 3 * k - 1 := by linarith
  have low : -(1 / 4) ≤ C := by
    unfold C
    linarith only [hk, mul_pos pk' pb]
  have pc : 0 < w + C := by linarith
  have pc' : 0 < w + 2 * C := by linarith
  have lead : 0 < w - 1 + 1 / (2 * w) := by
    rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ (by positivity : 0 < 2 * w)]
    nlinarith [sq_nonneg (w - 1 / 2)]
  have linear : 0 < 1 - 1 / (2 * w) := by
    rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 2 * w)]
    linarith
  apply sub_pos.mp
  rw [contact_difference pk pw hr hv (show B = _ from rfl) (show C = _ from rfl) rfl rfl]
  positivity

/-- A bounded function that matches or exceeds a boundary bound at a positive
interior value has a positive interior contact with a logarithmic penalty.
An equality at the bound can require the unpenalized test. -/
theorem logarithmic_contact {X : Type*} [TopologicalSpace X] {w q : X → ℝ} {s A M : ℝ}
    (hs : 0 < s) (cw : Continuous w) (cq : ContinuousOn q {x | s ≤ w x})
    (proper : ∀ b : ℝ, IsCompact {x | w x ≤ b})
    (bound : ∀ x, s ≤ w x → q x ≤ M) (bdry : ∀ x, w x = s → q x ≤ A)
    {p : X} (hp : s < w p) (pos : 0 < q p) (above : A ≤ q p) :
    ∃ (e : ℝ) (x : X), 0 ≤ e ∧ s < w x ∧ 0 < q x ∧
      IsLocalMax (fun y => q y - e * Real.log (w y)) x := by
  by_cases h : ∀ y, s ≤ w y → q y ≤ q p
  · refine ⟨0, p, le_rfl, hp, pos, ?_⟩
    have top : IsMaxOn q {y | s ≤ w y} p := fun y hy => h y hy
    simpa only [zero_mul, sub_zero] using
      top.isLocalMax (cw.continuousAt.eventually (le_mem_nhds hp))
  push Not at h
  obtain ⟨z, hz, hq⟩ := h
  have sz : s < w z := lt_of_le_of_ne hz fun eq =>
    (not_lt_of_ge ((bdry z eq.symm).trans above)) hq
  have gap : 0 < Real.log (w z) - Real.log s :=
    sub_pos.mpr (Real.log_lt_log hs sz)
  let e := (q z - q p) / (2 * (Real.log (w z) - Real.log s))
  have he : 0 < e := div_pos (sub_pos.mpr hq) (by positivity)
  let v := fun y => q y - e * Real.log (w y)
  let a := q p - e * Real.log s
  have start : a < v z := by
    have eq : e * (2 * (Real.log (w z) - Real.log s)) = q z - q p :=
      div_mul_cancel₀ _ (by positivity)
    dsimp [v, a]
    linarith only [eq, hq]
  let b := Real.exp ((M - a) / e)
  have inside (y : X) (hy : s ≤ w y) (hvy : a < v y) : w y < b := by
    apply (Real.log_lt_iff_lt_exp (hs.trans_le hy)).mp
    apply (lt_div_iff₀ he).mpr
    dsimp [v] at hvy
    linarith only [hvy, bound y hy]
  let t := {y | w y ≤ b} ∩ {y | s ≤ w y}
  have compact : IsCompact t := (proper _).inter_right (isClosed_le continuous_const cw)
  have lv : ContinuousOn (fun y => Real.log (w y)) t :=
    cw.continuousOn.log fun _ hy => (hs.trans_le hy.2).ne'
  have cv : ContinuousOn v t :=
    (cq.mono Set.inter_subset_right).sub (continuousOn_const.mul lv)
  have zt : z ∈ t := ⟨(inside z hz start).le, hz⟩
  obtain ⟨x, hx, top⟩ := compact.exists_isMaxOn ⟨z, zt⟩ cv
  have vx : a < v x := start.trans_le (top zt)
  have upper := inside x hx.2 vx
  have win : q p < q x := by
    dsimp [a, v] at vx
    linarith only [vx, mul_le_mul_of_nonneg_left (Real.log_le_log hs hx.2) he.le]
  have lower : s < w x := lt_of_le_of_ne hx.2 fun eq =>
    (not_lt_of_ge ((bdry x eq.symm).trans above)) win
  refine ⟨e, x, he.le, lower, pos.trans win, top.isLocalMax ?_⟩
  exact Filter.inter_mem (cw.continuousAt.eventually (ge_mem_nhds upper))
    (cw.continuousAt.eventually (le_mem_nhds lower))

/-- Strict comparison for positive reciprocal excess. The input Y is the
squared Ricci norm and N the normal Ricci entry. The trace bound is only
needed where the gradient length squared is positive. The test supplies
the two consequences of differentiating at a local maximum. -/
theorem reciprocal_comparison {X : Type*} [TopologicalSpace X]
    {w R q Y N : X → ℝ} {s k A M : ℝ} (hk : 1 ≤ k) (hs : 1 / 2 ≤ s)
    (cw : Continuous w) (cR : Continuous R)
    (proper : ∀ b : ℝ, IsCompact {x | w x ≤ b})
    (hr : ∀ x, s ≤ w x → 0 < R x)
    (formula : ∀ x, s ≤ w x → q x = (1 / R x - 2 / k) / w x)
    (bound : ∀ x, s ≤ w x → q x ≤ M) (bdry : ∀ x, w x = s → q x ≤ A)
    (trace : ∀ x, s < w x → R x < w x + (k - 1) / 2 →
      N x ^ 2 + (R x - N x) ^ 2 / k ≤ Y x)
    (test : ∀ e : ℝ, 0 ≤ e → ∀ x, s < w x → R x < w x + (k - 1) / 2 →
      IsLocalMax (fun y => q y - e * Real.log (w y)) x →
      N x = -(R x ^ 2 * (q x + e) / 2) ∧
      -1 / R x + 2 * Y x / R x ^ 2 +
        2 * R x * (w x + (k - 1) / 2 - R x) * (q x + e) ^ 2 ≤
        q x * (1 - w x) + e * (1 - w x + (w x + (k - 1) / 2 - R x) / w x)) :
    ∀ p, s < w p → 0 < q p → q p < A := by
  have ps : 0 < s := by linarith
  have cq : ContinuousOn q {x | s ≤ w x} := by
    refine ContinuousOn.congr (f := fun x => (1 / R x - 2 / k) / w x) ?_ formula
    exact ((continuousOn_const.div cR.continuousOn fun x hx => (hr x hx).ne').sub
      continuousOn_const).div cw.continuousOn fun _ hx => (ps.trans_le hx).ne'
  intro p hp pos
  by_contra! bad
  obtain ⟨e, x, he, hx, hq, top⟩ :=
    logarithmic_contact ps cw cq proper bound bdry hp pos bad
  have hw := hs.trans_lt hx
  have pw : 0 < w x := ps.trans hx
  have px := hr x hx.le
  have hv : 1 / R x = 2 / k + w x * q x := by
    rw [formula x hx.le, mul_div_cancel₀ _ pw.ne']
    ring
  have small : R x < k / 2 := by
    have h : 2 / k < 1 / R x := by rw [hv]; exact lt_add_of_pos_right _ (mul_pos pw hq)
    rw [div_lt_div_iff₀ (by linarith : 0 < k) px] at h
    linarith
  have reg : R x < w x + (k - 1) / 2 := by linarith
  obtain ⟨normal, upper⟩ := test e he x hx reg top
  have tr := trace x hx reg
  rw [normal, neg_sq, sub_neg_eq_add] at tr
  apply (not_lt_of_ge upper)
  exact (contact_gap hk hw px hq he hv).trans_le (add_le_add_left
    (add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left tr (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg _)) _) _)

end RicciFlow.Geometry.ReciprocalLevels
