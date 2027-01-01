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

/-! # Comparing two expander profiles on a common interval

The forward parameter is log radius and the backwards parameter is distance.
For the first equation in log radius only the square of the slope needs a
derivative at zero. Functions in this file are real functions, with the
equations and sign restrictions imposed only on the interval being tested.
-/

open Set Filter Topology

namespace RicciFlow.Geometry.SliceShooting

variable {T t : ℝ}

-- BEGIN READER first_contact
theorem first_contact (w : ℝ → ℝ) (cont : Continuous w)
    (start : ∀ᶠ s in 𝓝[>] 0, 0 < w s) (ht : 0 < t)
    (rule : ∀ s ∈ Ioc 0 t, (∀ r ∈ Ioo 0 s, 0 < w r) →
      w s ≤ 0 → ∃ d, 0 < d ∧ HasDerivAt w d s) :
    0 < w t := by
  by_contra! h
  obtain ⟨a, ha, hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp start
  change 0 < a at ha
  have hat : a ≤ t := le_of_not_gt fun g => h.not_gt (hpos ⟨ht, g⟩)
  have hcl : IsClosed {s | w s ≤ 0} := isClosed_le cont continuous_const
  obtain ⟨s, ⟨⟨has, hst⟩, hs⟩, hleast⟩ :=
    (isCompact_Icc.inter_right hcl).exists_isLeast ⟨t, ⟨hat, le_rfl⟩, h⟩
  have early (r : ℝ) (hr : r ∈ Ioo 0 s) : 0 < w r := by
    rcases lt_or_ge r a with hra | har
    · exact hpos ⟨hr.1, hra⟩
    by_contra! bad
    exact hr.2.not_ge (hleast ⟨⟨har, hr.2.le.trans hst⟩, bad⟩)
  have h0s := ha.trans_le has
  obtain ⟨d, hd, hdw⟩ := rule s ⟨h0s, hst⟩ early hs
  obtain ⟨u, hu, hu'⟩ := ((hdw.tendsto_slope_zero_left.eventually (lt_mem_nhds hd)).and
    (Ioo_mem_nhdsLT (neg_lt_zero.mpr h0s))).exists
  change 0 < u⁻¹ • (w (s + u) - w s) at hu
  rw [smul_eq_mul] at hu
  have ne : w (s + u) < w s := sub_neg.mp
    (neg_of_mul_pos_right hu (inv_nonpos.mpr hu'.2.le))
  exact (early (s + u) ⟨by linarith [hu'.1], by linarith [hu'.2]⟩).not_ge
    (ne.le.trans hs)
-- END READER first_contact

private theorem start_order (f g : ℝ → ℝ) {a b : ℝ}
    (df : HasDerivAt f a 0) (dg : HasDerivAt g b 0)
    (order : f 0 < g 0 ∨ f 0 = g 0 ∧ a < b) :
    ∀ᶠ s in 𝓝[>] 0, 0 < (g - f) s := by
  rcases order with h | ⟨h, hd⟩
  · exact ((dg.sub df).continuousAt.tendsto.eventually
      (lt_mem_nhds (show 0 < (g - f) 0 from sub_pos.mpr h))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    (dg.sub df).tendsto_slope_zero_right.eventually (lt_mem_nhds (sub_pos.mpr hd))] with s hs gt
  change 0 < s at hs
  change 0 < s⁻¹ • ((g - f) (0 + s) - (g - f) 0) at gt
  have h0 : (g - f) 0 = 0 := sub_eq_zero.mpr h.symm
  rw [h0, sub_zero, zero_add, smul_eq_mul] at gt
  exact pos_of_mul_pos_right gt (inv_pos.mpr hs).le

private theorem grow {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hc : ContinuousOn w (Icc a b))
    (hd : ∀ s ∈ Ioo a b, ∃ d, 0 < d ∧ HasDerivAt w d s) : w a < w b := by
  obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope w (deriv w) hab hc fun x hx =>
    (hd x hx).choose_spec.2.differentiableAt.hasDerivAt
  obtain ⟨d, hp, dw⟩ := hd s hs
  rw [dw.deriv] at h
  rw [h] at hp
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hp)

/-- Squared slope in log radius. The extension of `v` through zero may be negative
on the left when the initial speed vanishes. -/
structure Right (T : ℝ) where
  c : ℝ
  x : ℝ → ℝ
  v : ℝ → ℝ
  y : ℝ → ℝ
  cv : Continuous v
  cy : Continuous y
  zero : y 0 = 0
  square : ∀ u ∈ Icc 0 T, v u = x u ^ 2
  pos : ∀ u ∈ Ioc 0 T, 0 < x u
  dv : ∀ u ∈ Icc 0 T, HasDerivAt v
    (4 - 2 * c * Real.exp (-2 * u) - 2 * y u * x u) u
  dy : ∀ u ∈ Ioc 0 T, HasDerivAt y (2 / x u - 2 * x u) u

variable (f g : Right T)

-- BEGIN READER weight_gap
theorem weight_gap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (before : ∀ u ∈ Ioo a b, f.v u < g.v u) :
    f.y a - g.y a < f.y b - g.y b := by
  refine grow hab (f.y - g.y) (f.cy.sub g.cy).continuousOn ?_
  intro u hu
  have hu' : u ∈ Ioc 0 T := ⟨ha.trans_lt hu.1, hu.2.le.trans hb⟩
  have hi : u ∈ Icc 0 T := ⟨hu'.1.le, hu'.2⟩
  have h := before u hu
  rw [f.square u hi, g.square u hi] at h
  have fx := f.pos u hu'
  have gx := g.pos u hu'
  have ord : f.x u < g.x u := by
    by_contra! hle
    exact h.not_ge (pow_le_pow_left₀ gx.le hle 2)
  refine ⟨_, sub_pos.mpr ?_, (f.dy u hu').sub (g.dy u hu')⟩
  have hr : 2 / g.x u < 2 / f.x u := by
    rw [div_lt_div_iff₀ gx fx]
    linarith
  linarith
-- END READER weight_gap

def Ahead : Prop := g.c ≤ f.c ∧
  (f.v 0 < g.v 0 ∨ f.v 0 = g.v 0 ∧ g.c < f.c)

-- BEGIN READER right_order
theorem right_order (init : Ahead f g) (ht : t ∈ Ioc 0 T) :
    f.x t < g.x t ∧ g.y t < f.y t := by
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.le.trans ht.2⟩
  have start : ∀ᶠ s in 𝓝[>] 0, 0 < (g.v - f.v) s := by
    apply start_order f.v g.v (f.dv 0 ht0) (g.dv 0 ht0)
    rcases init.2 with h | ⟨h, h'⟩
    · exact Or.inl h
    refine Or.inr ⟨h, ?_⟩
    simp only [f.zero, g.zero, mul_zero, Real.exp_zero, mul_one, zero_mul, sub_zero]
    linarith
  have gap (s : ℝ) (hs : s ∈ Ioc 0 T)
      (before : ∀ u ∈ Ioo 0 s, 0 < (g.v - f.v) u) : g.y s < f.y s := by
    have h := weight_gap f g le_rfl hs.1 hs.2 (fun u hu => sub_pos.mp (before u hu))
    rw [g.zero, f.zero, sub_zero] at h
    exact sub_pos.mp h
  have order (r : ℝ) (hr : r ∈ Ioc 0 T) : f.v r < g.v r := by
    apply sub_pos.mp
    refine first_contact (g.v - f.v) (g.cv.sub f.cv) start hr.1 ?_
    intro s hs before bad
    have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
    have hi : s ∈ Icc 0 T := ⟨hs.1.le, hs'.2⟩
    have hit : g.v s = f.v s := by
      have hle : f.v s ≤ g.v s := by
        apply le_of_tendsto_of_tendsto
          (f.cv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s)))
          (g.cv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        filter_upwards [Ioo_mem_nhdsLT hs.1] with u hu
        exact (sub_pos.mp (before u hu)).le
      exact le_antisymm (sub_nonpos.mp bad) hle
    rw [g.square s hi, f.square s hi] at hit
    have hx : g.x s = f.x s := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hit with h | h
      · exact h
      linarith [f.pos s hs', g.pos s hs']
    refine ⟨_, sub_pos.mpr ?_, (g.dv s hi).sub (f.dv s hi)⟩
    rw [hx]
    have h₁ := mul_lt_mul_of_pos_right (gap s hs' before) (f.pos s hs')
    have h₂ := mul_le_mul_of_nonneg_right init.1 (Real.exp_pos (-2 * s)).le
    linarith
  refine ⟨?_, gap t ht fun u hu => sub_pos.mpr (order u ⟨hu.1, hu.2.le.trans ht.2⟩)⟩
  have h := order t ht
  have hi : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  rw [f.square t hi, g.square t hi] at h
  by_contra! bad
  exact h.not_ge (pow_le_pow_left₀ (g.pos t ht).le bad 2)
-- END READER right_order

-- BEGIN READER right_spread
theorem right_spread (init : Ahead f g) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ T) : f.y a - g.y a < f.y b - g.y b := by
  apply weight_gap f g ha hab hb
  intro s hs
  have hs' : s ∈ Ioc 0 T := ⟨ha.trans_lt hs.1, hs.2.le.trans hb⟩
  have hi : s ∈ Icc 0 T := ⟨hs'.1.le, hs'.2⟩
  rw [f.square s hi, g.square s hi]
  exact pow_lt_pow_left₀ (right_order f g init hs').1 (f.pos s hs').le (by decide)
-- END READER right_spread

/-- The backward integration variable is positive distance to the left.
The slope is kept in its original orientation. -/
structure Left (T : ℝ) where
  x : ℝ → ℝ
  b : ℝ → ℝ
  z : ℝ → ℝ
  cx : Continuous x
  cb : Continuous b
  cz : Continuous z
  zero : z 0 = 0
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ x t ∧ 0 ≤ z t
  pos : ∀ t ∈ Icc 0 T, 0 < b t
  dx : ∀ t ∈ Icc 0 T, HasDerivAt x (b t - 2 - z t * x t) t
  db : ∀ t ∈ Ioc 0 T, HasDerivAt b (2 * x t * b t) t
  dz : ∀ t ∈ Ioc 0 T, HasDerivAt z (2 * (1 - x t ^ 2)) t

variable (l r : Left T)

def Higher : Prop := l.b 0 ≤ r.b 0 ∧
  (l.x 0 < r.x 0 ∨ l.x 0 = r.x 0 ∧ l.b 0 < r.b 0)

-- BEGIN READER ratio_growth
theorem ratio_growth {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (before : ∀ s ∈ Ioo a b, l.x s < r.x s) :
    r.b a / l.b a < r.b b / l.b b := by
  refine grow hab (r.b / l.b) (r.cb.continuousOn.div l.cb.continuousOn ?_) ?_
  · intro s hs
    exact (l.pos s ⟨ha.trans hs.1, hs.2.trans hb⟩).ne'
  intro s hs
  have hs' : s ∈ Ioc 0 T := ⟨ha.trans_lt hs.1, hs.2.le.trans hb⟩
  have hi : s ∈ Icc 0 T := ⟨hs'.1.le, hs'.2⟩
  refine ⟨_, div_pos ?_ (sq_pos_of_pos (l.pos s hi)),
    (r.db s hs').div (l.db s hs') (l.pos s hi).ne'⟩
  have h := mul_pos (sub_pos.mpr (before s hs)) (mul_pos (l.pos s hi) (r.pos s hi))
  linarith
-- END READER ratio_growth

-- BEGIN READER left_drift
theorem left_drift {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (before : ∀ s ∈ Ioo a b, l.x s < r.x s) :
    l.z a - r.z a < l.z b - r.z b := by
  refine grow hab (l.z - r.z) (l.cz.sub r.cz).continuousOn ?_
  intro s hs
  have hs' : s ∈ Ioc 0 T := ⟨ha.trans_lt hs.1, hs.2.le.trans hb⟩
  have hi : s ∈ Icc 0 T := ⟨hs'.1.le, hs'.2⟩
  refine ⟨_, ?_, (l.dz s hs').sub (r.dz s hs')⟩
  have sq : l.x s ^ 2 < r.x s ^ 2 :=
    pow_lt_pow_left₀ (before s hs) (l.nonneg s hi).1 (by decide)
  linarith
-- END READER left_drift

-- BEGIN READER left_order
theorem left_order (init : Higher l r) (ht : t ∈ Ioc 0 T) :
    l.x t < r.x t ∧ l.b t < r.b t ∧ r.z t < l.z t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.le.trans ht.2⟩
  have start : ∀ᶠ s in 𝓝[>] 0, 0 < (r.x - l.x) s := by
    apply start_order l.x r.x (l.dx 0 h0) (r.dx 0 h0)
    rcases init.2 with h | ⟨h, h'⟩
    · exact Or.inl h
    refine Or.inr ⟨h, ?_⟩
    rw [l.zero, r.zero, zero_mul, zero_mul]
    linarith
  have gap (s : ℝ) (hs : s ∈ Ioc 0 T)
      (before : ∀ u ∈ Ioo 0 s, 0 < (r.x - l.x) u) :
      l.b s < r.b s ∧ r.z s < l.z s := by
    have h₁ := left_drift l r le_rfl hs.1 hs.2 fun u hu => sub_pos.mp (before u hu)
    have h₂ := ratio_growth l r le_rfl hs.1 hs.2 fun u hu => sub_pos.mp (before u hu)
    rw [l.zero, r.zero, sub_zero] at h₁
    have lo : 1 ≤ r.b 0 / l.b 0 := (one_le_div (l.pos 0 h0)).mpr init.1
    exact ⟨(one_lt_div (l.pos s ⟨hs.1.le, hs.2⟩)).mp (lo.trans_lt h₂), sub_pos.mp h₁⟩
  have order (v : ℝ) (hv : v ∈ Ioc 0 T) : l.x v < r.x v := by
    apply sub_pos.mp
    refine first_contact (r.x - l.x) (r.cx.sub l.cx) start hv.1 ?_
    intro s hs before bad
    have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans hv.2⟩
    have hi : s ∈ Icc 0 T := ⟨hs'.1.le, hs'.2⟩
    obtain ⟨hb, hz⟩ := gap s hs' before
    have hp := mul_le_mul hz.le (show r.x s ≤ l.x s from sub_nonpos.mp bad)
      (r.nonneg s hi).1 (l.nonneg s hi).2
    refine ⟨_, ?_, (r.dx s hi).sub (l.dx s hi)⟩
    linarith
  exact ⟨order t ht, gap t ht fun s hs => sub_pos.mpr (order s ⟨hs.1, hs.2.le.trans ht.2⟩)⟩
-- END READER left_order

-- BEGIN READER left_spread
theorem left_spread (init : Higher l r) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ T) : r.b a / l.b a < r.b b / l.b b := by
  exact ratio_growth l r ha hab hb fun s hs =>
    (left_order l r init ⟨ha.trans_lt hs.1, hs.2.le.trans hb⟩).1
-- END READER left_spread

private theorem gap_limit (w : ℝ → ℝ) {c : ℝ} (init : c ≤ w 0)
    (more : ∀ a b, 0 ≤ a → a < b → w a < w b) (limit : Tendsto w atTop (𝓝 c)) :
    False := by
  have big : c < w 1 := init.trans_lt (more 0 1 le_rfl zero_lt_one)
  obtain ⟨s, hs, hs'⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (limit.eventually (gt_mem_nhds big))).exists
  exact (more 1 s zero_le_one hs).not_ge hs'.le

-- BEGIN READER hyperbolic_unique
theorem hyperbolic_unique (Y₁ Y₂ : ℝ → ℝ) {limit : ℝ}
    (shots : ∀ b, 0 < b → ∃ f g : Right b, Ahead f g ∧
      ∀ s ∈ Icc 0 b, f.y s = Y₁ s ∧ g.y s = Y₂ s)
    (h₁ : Tendsto Y₁ atTop (𝓝 limit)) (h₂ : Tendsto Y₂ atTop (𝓝 limit)) :
    False := by
  apply gap_limit (Y₁ - Y₂) _ _ (h₁.sub h₂)
  · obtain ⟨f, g, _, agree⟩ := shots 1 zero_lt_one
    obtain ⟨h, k⟩ := agree 0 ⟨le_rfl, zero_le_one⟩
    rw [Pi.sub_apply, ← h, ← k, f.zero, g.zero, sub_self, sub_zero]
  intro a b ha hab
  obtain ⟨f, g, init, agree⟩ := shots b (ha.trans_lt hab)
  obtain ⟨af, ag⟩ := agree a ⟨ha, hab.le⟩
  obtain ⟨bf, bg⟩ := agree b ⟨ha.trans hab.le, le_rfl⟩
  rw [Pi.sub_apply, Pi.sub_apply, ← af, ← ag, ← bf, ← bg]
  exact right_spread f g init ha hab le_rfl
-- END READER hyperbolic_unique

-- BEGIN READER cylinder_unique
theorem cylinder_unique (B₁ B₂ : ℝ → ℝ) {limit : ℝ} (positive : 0 < limit)
    (shots : ∀ b, 0 < b → ∃ l r : Left b, Higher l r ∧
      ∀ s ∈ Icc 0 b, l.b s = B₁ s ∧ r.b s = B₂ s)
    (h₁ : Tendsto B₁ atTop (𝓝 limit)) (h₂ : Tendsto B₂ atTop (𝓝 limit)) :
    False := by
  apply gap_limit (B₂ / B₁) _ _ (h₂.div h₁ positive.ne')
  · obtain ⟨l, r, init, agree⟩ := shots 1 zero_lt_one
    obtain ⟨h, k⟩ := agree 0 ⟨le_rfl, zero_le_one⟩
    rw [Pi.div_apply, ← h, ← k, div_self positive.ne']
    exact (one_le_div (l.pos 0 ⟨le_rfl, zero_le_one⟩)).mpr init.1
  intro a b ha hab
  obtain ⟨l, r, init, agree⟩ := shots b (ha.trans_lt hab)
  obtain ⟨al, ar⟩ := agree a ⟨ha, hab.le⟩
  obtain ⟨bl, br⟩ := agree b ⟨ha.trans hab.le, le_rfl⟩
  rw [Pi.div_apply, Pi.div_apply, ← al, ← ar, ← bl, ← br]
  exact left_spread l r init ha hab le_rfl
-- END READER cylinder_unique

end RicciFlow.Geometry.SliceShooting
