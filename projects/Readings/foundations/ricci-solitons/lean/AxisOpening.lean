/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Comparing two solitons with a collapsing circle

Inputs are two positive profiles, their ordinary differential equations,
their initial asymptotics including the free curvature, and the positive
limits of both lengths divided by distance. The noncollapsing Ricci-flat
factor has multiplicity m. The existence of smooth profiles and the
asymptotic and parameter estimates used for the range are separate.
-/

open Set Filter Topology

namespace RicciFlow.Geometry.AxisOpening

structure Radius (a : ℝ → ℝ) (scale : ℝ → ℝ) where
  r : ℝ → ℝ
  slope : ℝ
  pos : ∀ s, 0 < s → 0 < r s
  dr : ∀ s, 0 < s → HasDerivAt r (a s * r s) s
  start : Tendsto (fun s => r s / scale s) (𝓝[>] 0) (𝓝 1)
  endValue : Tendsto (fun s => r s / s) atTop (𝓝 slope)
  positive : 0 < slope

structure Profile (m : ℝ) where
  κ : ℝ
  α : ℝ → ℝ
  β : ℝ → ℝ
  y : ℝ → ℝ
  I : ℝ → ℝ
  A : Radius α id
  B : Radius β (fun _ => 1)
  pa : ∀ t, 0 < t → 0 < α t
  pb : ∀ t, 0 < t → 0 < β t
  weight : ∀ t, 0 < t → 0 < I t
  da : ∀ t, 0 < t → HasDerivAt α (2 - y t * α t) t
  db : ∀ t, 0 < t → HasDerivAt β (2 - y t * β t) t
  dy : ∀ t, 0 < t → HasDerivAt y (2 - α t ^ 2 - m * β t ^ 2) t
  dI : ∀ t, 0 < t → HasDerivAt I (y t * I t) t
  disk : Tendsto (fun s => α s - 1 / s) (𝓝[>] 0) (𝓝 0)
  axis : Tendsto β (𝓝[>] 0) (𝓝 0)
  drift : Tendsto (fun s => (y s - 1 / s) / s) (𝓝[>] 0) (𝓝 (2 + 2 * κ / 3))
  density : Tendsto I (𝓝[>] 0) (𝓝 0)

variable {m t : ℝ} (f g : Profile m)

-- BEGIN READER initial_drift
theorem initial_drift (hκ : f.κ < g.κ) : ∀ᶠ s in 𝓝[>] 0, f.y s < g.y s := by
  have he : 2 + 2 * f.κ / 3 < 2 + 2 * g.κ / 3 := by linarith
  filter_upwards [self_mem_nhdsWithin, f.drift.eventually_lt g.drift he] with s hs h
  exact (sub_lt_sub_iff_right _).mp ((div_lt_div_iff_of_pos_right hs).mp h)
-- END READER initial_drift

private theorem increase {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hc : ContinuousOn w (Icc a b))
    (hd : ∀ s ∈ Ioo a b, ∃ d, 0 < d ∧ HasDerivAt w d s) : w a < w b := by
  obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope w (deriv w) hab hc fun x hx =>
    (hd x hx).choose_spec.2.differentiableAt.hasDerivAt
  obtain ⟨d, hp, dw⟩ := hd s hs
  rw [dw.deriv] at h
  rw [h] at hp
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hp)

-- BEGIN READER integrating_factor
theorem integrating_factor (a b : ℝ → ℝ) (ht : 0 < t)
    (before : ∀ s ∈ Ioo 0 t, f.y s < g.y s)
    (da : ∀ s, 0 < s → HasDerivAt a (2 - f.y s * a s) s)
    (db : ∀ s, 0 < s → HasDerivAt b (2 - g.y s * b s) s)
    (pb : ∀ s, 0 < s → 0 < b s)
    (same : Tendsto (a - b) (𝓝[>] 0) (𝓝 0)) : b t < a t := by
  let w := f.I * (a - b)
  have inc (v u : ℝ) (hv : 0 < v) (hu : u ≤ t) (h : v < u) : w v < w u := by
    apply increase h
    · intro s hs
      have hs' := hv.trans_le hs.1
      exact ((f.dI s hs').mul ((da s hs').sub (db s hs'))).continuousAt.continuousWithinAt
    intro s hs
    have hs' := hv.trans hs.1
    refine ⟨_, ?_, (f.dI s hs').mul ((da s hs').sub (db s hs'))⟩
    simp only [Pi.sub_apply]
    have hpos := mul_pos (f.weight s hs') (mul_pos
      (sub_pos.mpr (before s ⟨hs', hs.2.trans_le hu⟩)) (pb s hs'))
    linarith
  obtain ⟨u, hu, hut⟩ := exists_between ht
  have hw : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have h := f.density.mul same
    rw [mul_zero] at h
    exact h
  have h₀ : 0 ≤ w u := by
    apply le_of_tendsto hw
    filter_upwards [Ioo_mem_nhdsGT hu] with s hs
    exact (inc s u hs.1 hut.le hs.2).le
  exact sub_pos.mp (pos_of_mul_pos_right (h₀.trans_lt (inc u t hu le_rfl hut))
    (f.weight t ht).le)
-- END READER integrating_factor

-- BEGIN READER both_speeds
theorem both_speeds (ht : 0 < t) (before : ∀ s ∈ Ioo 0 t, f.y s < g.y s) :
    g.α t < f.α t ∧ g.β t < f.β t := by
  refine ⟨integrating_factor f g f.α g.α ht before f.da g.da g.pa ?_,
    integrating_factor f g f.β g.β ht before f.db g.db g.pb ?_⟩
  · have e : f.α - g.α =
        (fun s => f.α s - 1 / s) - (fun s => g.α s - 1 / s) := by
      ext s
      simp only [Pi.sub_apply]
      ring
    rw [e]
    have h := f.disk.sub g.disk
    rw [sub_zero] at h
    exact h
  · have h := f.axis.sub g.axis
    rw [sub_zero] at h
    exact h
-- END READER both_speeds

-- BEGIN READER drift_increases
theorem drift_increases (hm : 0 ≤ m) (before : ∀ s ∈ Ioo 0 t, f.y s < g.y s)
    {a : ℝ} (ha : 0 < a) (hat : a < t) :
    g.y a - f.y a < g.y t - f.y t := by
  refine increase hat (g.y - f.y) ?_ ?_
  · intro s hs
    have h := ha.trans_le hs.1
    exact ((g.dy s h).sub (f.dy s h)).continuousAt.continuousWithinAt
  intro s hs
  have h := ha.trans hs.1
  obtain ⟨h₁, h₂⟩ := both_speeds f g h fun u hu => before u ⟨hu.1, hu.2.trans hs.2⟩
  have p : g.α s ^ 2 < f.α s ^ 2 := pow_lt_pow_left₀ h₁ (g.pa s h).le (by decide)
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (g.pb s h).le h₂.le 2) hm
  refine ⟨_, ?_, (g.dy s h).sub (f.dy s h)⟩
  linarith
-- END READER drift_increases

-- BEGIN READER global_order
theorem global_order (hm : 0 ≤ m) (hκ : f.κ < g.κ) (ht : 0 < t) :
    f.y t < g.y t := by
  by_contra! bad
  obtain ⟨b, hb, early⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (initial_drift f g hκ)
  change 0 < b at hb
  have hbt : b ≤ t := le_of_not_gt fun h => bad.not_gt (early ⟨ht, h⟩)
  have cg : ContinuousOn g.y (Icc b t) := fun s hs =>
    (g.dy s (hb.trans_le hs.1)).continuousAt.continuousWithinAt
  have cf : ContinuousOn f.y (Icc b t) := fun s hs =>
    (f.dy s (hb.trans_le hs.1)).continuousAt.continuousWithinAt
  have hcomp : IsCompact {s | s ∈ Icc b t ∧ g.y s ≤ f.y s} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le cg cf) fun _ h => h.1
  obtain ⟨s, ⟨⟨hbs, _⟩, hs⟩, least⟩ := hcomp.exists_isLeast ⟨t, ⟨hbt, le_rfl⟩, bad⟩
  have before (r : ℝ) (hr : r ∈ Ioo 0 s) : f.y r < g.y r := by
    rcases lt_or_ge r b with h | h
    · exact early ⟨hr.1, h⟩
    by_contra! wrong
    have hst : s ≤ t := least ⟨⟨hbt, le_rfl⟩, bad⟩
    exact hr.2.not_ge (least ⟨⟨h, hr.2.le.trans hst⟩, wrong⟩)
  obtain ⟨u, hu, hus⟩ := exists_between (hb.trans_le hbs)
  have h := drift_increases f g hm before hu hus
  exact hs.not_gt (sub_pos.mp ((sub_pos.mpr (before u ⟨hu, hus⟩)).trans h))
-- END READER global_order

variable {a b q : ℝ → ℝ} (A : Radius a q) (B : Radius b q)

-- BEGIN READER ratio_strict
theorem ratio_strict (h : ∀ s, 0 < s → b s < a s) :
    StrictAntiOn (B.r / A.r) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro s hs
    exact ((B.dr s hs).div (A.dr s hs) (A.pos s hs).ne').continuousAt.continuousWithinAt
  intro s hs
  have hp : 0 < s := interior_subset hs
  rw [((B.dr s hp).div (A.dr s hp) (A.pos s hp).ne').deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (A.pos s hp))
  have gap := mul_pos (sub_pos.mpr (h s hp)) (mul_pos (A.pos s hp) (B.pos s hp))
  linarith
-- END READER ratio_strict

-- BEGIN READER ratio_ends
theorem ratio_ends (hq : ∀ s, 0 < s → 0 < q s) (h : ∀ s, 0 < s → b s < a s) :
    B.slope < A.slope := by
  have anti := ratio_strict A B h
  have start : Tendsto (B.r / A.r) (𝓝[>] 0) (𝓝 1) := by
    have e := B.start.div A.start one_ne_zero
    rw [div_self one_ne_zero] at e
    refine e.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (B.r s / q s) / (A.r s / q s) = B.r s / A.r s
    exact div_div_div_cancel_right₀ (hq s hs).ne' _ _
  have finish : Tendsto (B.r / A.r) atTop (𝓝 (B.slope / A.slope)) := by
    refine (B.endValue.div A.endValue A.positive.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact div_div_div_cancel_right₀ hs.ne' (B.r s) (A.r s)
  have m₁ : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr zero_lt_one
  have m₂ : (2 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr zero_lt_two
  have lo : (B.r / A.r) 1 ≤ 1 := by
    apply ge_of_tendsto start
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact (anti hs.1 m₁ hs.2).le
  have hi : B.slope / A.slope ≤ (B.r / A.r) 2 := by
    apply le_of_tendsto finish
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with s hs
    exact (anti m₂ (mem_Ioi.mpr (zero_lt_two.trans hs)) hs).le
  have h₁₂ := anti m₁ m₂ one_lt_two
  exact (div_lt_one A.positive).mp (hi.trans_lt (h₁₂.trans_le lo))
-- END READER ratio_ends

-- BEGIN READER opening_order
theorem opening_order (hm : 0 ≤ m) (hκ : f.κ < g.κ) :
    g.A.slope < f.A.slope ∧ g.B.slope < f.B.slope := by
  have speed (s : ℝ) (hs : 0 < s) :=
    both_speeds f g hs fun u hu => global_order f g hm hκ hu.1
  exact ⟨ratio_ends f.A g.A (fun _ h => h) fun s h => (speed s h).1,
    ratio_ends f.B g.B (fun _ _ => zero_lt_one) fun s h => (speed s h).2⟩
-- END READER opening_order

-- BEGIN READER prescribe_circle
theorem prescribe_circle (hm : 0 ≤ m) (family : ℝ → Profile m)
    (param : ∀ k, m - 2 < k → (family k).κ = k)
    (cont : ContinuousOn (fun k => (family k).A.slope) (Ioi (m - 2)))
    (wide : Tendsto (fun k => (family k).A.slope) (𝓝[>] (m - 2)) atTop)
    (narrow : Tendsto (fun k => (family k).A.slope) atTop (𝓝 0))
    {L : ℝ} (hL : 0 < L) :
    ∃! k, m - 2 < k ∧ (family k).A.slope = L := by
  have valid : ∀ᶠ u in 𝓝[>] (m - 2), m - 2 < u := self_mem_nhdsWithin
  obtain ⟨u, hu, big⟩ := (valid.and (wide.eventually (eventually_gt_atTop L))).exists
  change m - 2 < u at hu
  obtain ⟨v, hv, small⟩ :=
    ((eventually_gt_atTop u).and (narrow.eventually (gt_mem_nhds hL))).exists
  have incl : Icc u v ⊆ Ioi (m - 2) := fun _ h => hu.trans_le h.1
  obtain ⟨s, hs, hit⟩ := intermediate_value_Icc' hv.le (cont.mono incl)
    (show L ∈ Icc (family v).A.slope (family u).A.slope from ⟨small.le, big.le⟩)
  have mono : StrictAntiOn (fun k => (family k).A.slope) (Ioi (m - 2)) := by
    intro x hx y hy h
    exact (opening_order (family x) (family y) hm
      (by rw [param x hx, param y hy]; exact h)).1
  exact ⟨s, ⟨incl hs, hit⟩, fun k hk => mono.injOn hk.1 (incl hs) (hk.2.trans hit.symm)⟩
-- END READER prescribe_circle

end RicciFlow.Geometry.AxisOpening
