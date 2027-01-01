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

/-! # Comparing the openings of rotational expanders

On either side of the flat solution set u = σ (h - 1) where h is the
squared slope and x the squared orbit radius. The input describes the
positive half-line, with a continuous extension across zero for convenience.
The ODE is multiplied by σ x to avoid a denominator at the pole.
-/

open Set Filter Topology

namespace RicciFlow.Geometry.OpeningSlide

noncomputable def quadratic (m σ p : ℝ) : ℝ :=
  p * (m * σ * p - 1 / 2) / (m + 3)

noncomputable def tailCoeff (m σ U : ℝ) : ℝ :=
  2 * (m - 1) * (1 + σ * U) * U

noncomputable def eqn (m σ x u v a : ℝ) : ℝ :=
  2 * x ^ 2 * (1 + σ * u) * a - σ * x ^ 2 * v ^ 2 +
  (m - 1 + x / 2) * x * v - (m - 1) * (1 + σ * u) * u

structure Shot (m σ : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  a : ℝ → ℝ
  p : ℝ
  U : ℝ
  hp : 0 < p
  hU : 0 < U
  final : 0 < 1 + σ * U
  cont : Continuous u
  du : ∀ x, 0 < x → HasDerivAt u (v x) x
  dv : ∀ x, 0 < x → HasDerivAt v (a x) x
  pos : ∀ x, 0 < x → 0 < 1 + σ * u x
  inc : ∀ x, 0 < x → 0 < v x
  ode : ∀ x, 0 < x → eqn m σ x (u x) (v x) (a x) = 0
  tip : Tendsto (fun x => (u x - p * x) / x ^ 2) (𝓝[>] 0) (𝓝 (quadratic m σ p))
  endValue : Tendsto u atTop (𝓝 U)
  tail : Tendsto (fun x => x * (U - u x)) atTop (𝓝 (tailCoeff m σ U))

variable {m σ c x : ℝ} (f g : Shot m σ)

def slides : Set ℝ := {c | 1 ≤ c ∧ ∀ x, 0 < x → g.u x ≤ f.u (c * x)}

-- BEGIN READER increasing
theorem increasing : StrictMonoOn f.u (Ioi 0) := by
  intro x hx y hy h
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f.u f.v h f.cont.continuousOn
    fun s hs => f.du s (lt_trans hx hs.1)
  have hp := f.inc s (lt_trans hx hs.1)
  rw [he] at hp
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp hp)
-- END READER increasing

-- BEGIN READER below_limit
theorem below_limit (hx : 0 < x) : f.u x < f.U := by
  have ha := increasing f (show x ∈ Ioi 0 from hx)
    (show x + 1 ∈ Ioi 0 from by change 0 < x + 1; positivity) (by linarith)
  refine ha.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds f.endValue ?_)
  filter_upwards [eventually_gt_atTop (x + 1)] with y hy
  exact (increasing f (show x + 1 ∈ Ioi 0 from by change 0 < x + 1; positivity)
    (show y ∈ Ioi 0 from by change 0 < y; linarith) hy).le
-- END READER below_limit

private theorem second_test {u v : ℝ → ℝ} {a : ℝ}
    (hu : Continuous u) (hd : ∀ y, 0 < y → HasDerivAt u (v y) y)
    (hx : 0 < x) (hdv : HasDerivAt v a x) (hmin : IsLocalMin u x) :
    v x = 0 ∧ 0 ≤ a := by
  have he := hmin.hasDerivAt_eq_zero (hd x hx)
  refine ⟨he, ?_⟩
  by_contra! ha
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), v (x + t) < 0 := by
    filter_upwards [hdv.tendsto_slope_zero_right.eventually (gt_mem_nhds ha),
      self_mem_nhdsWithin] with t ht ht'
    change 0 < t at ht'
    change t⁻¹ • (v (x + t) - v x) < 0 at ht
    rw [smul_eq_mul, he, sub_zero] at ht
    exact neg_of_mul_neg_right ht (inv_pos.mpr ht').le
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  change 0 < b at hb
  have hbound : ∀ᶠ y in 𝓝[>] x, u x ≤ u y := hmin.filter_mono nhdsWithin_le_nhds
  obtain ⟨y, hy, hy'⟩ := (hbound.and (Ioo_mem_nhdsGT (show x < x + b by linarith))).exists
  obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope u v hy'.1 hu.continuousOn
    fun s hs => hd s (hx.trans hs.1)
  have hsneg : v (x + (s - x)) < 0 :=
    hb' (show s - x ∈ Ioo 0 b from ⟨sub_pos.mpr hs.1, by linarith [hs.2, hy'.2]⟩)
  rw [add_sub_cancel, hs'] at hsneg
  exact (div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy'.1.le)).not_gt hsneg

-- BEGIN READER scale_defect
theorem scale_defect (hc : 1 < c) (hx : 0 < x) :
    eqn m σ x (f.u (c * x)) (f.v (c * x) * c) (f.a (c * x) * c * c) < 0 := by
  have hcx := mul_pos (show 0 < c by linarith) hx
  have he := f.ode (c * x) hcx
  have he' : 0 < (c - 1) * x ^ 2 * c * f.v (c * x) :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr hc) (sq_pos_of_pos hx)) (by linarith))
      (f.inc _ hcx)
  unfold eqn at *
  linarith only [he, he']
-- END READER scale_defect

-- BEGIN READER strict_inside
theorem strict_inside (h : c ∈ slides f g) (hc : 1 < c) (hx : 0 < x) :
    g.u x < f.u (c * x) := by
  have hc0 : 0 < c := by linarith
  apply (h.2 x hx).lt_of_ne
  intro he
  have hmin : IsLocalMin (fun y => f.u (c * y) - g.u y) x := by
    filter_upwards [lt_mem_nhds hx] with y hy
    change f.u (c * x) - g.u x ≤ f.u (c * y) - g.u y
    rw [← he, sub_self]
    exact sub_nonneg.mpr (h.2 y hy)
  have dc (t : ℝ) : HasDerivAt (fun y => c * y) c t := by
    simpa using (hasDerivAt_id' t).const_mul c
  obtain ⟨he', ha⟩ := second_test
    ((f.cont.comp (continuous_const.mul continuous_id)).sub g.cont)
    (fun y hy => ((f.du _ (mul_pos hc0 hy)).comp y (dc y)).sub (g.du y hy))
    hx ((((f.dv _ (mul_pos hc0 hx)).comp x (dc x)).mul_const c).sub (g.dv x hx)) hmin
  have hdef := scale_defect f hc hx
  change f.v (c * x) * c - g.v x = 0 at he'
  rw [← he, sub_eq_zero.mp he'] at hdef
  have hg := g.ode x hx
  have hn := mul_nonneg (show 0 ≤ 2 * x ^ 2 * (1 + σ * g.u x)
    from mul_nonneg (by positivity) (g.pos x hx).le) ha
  unfold eqn at *
  linarith only [hdef, hg, hn]
-- END READER strict_inside

private theorem stretch_tip (hc : 0 < c) :
    Tendsto (fun x => c * x) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) (continuousAt_id (x := (0 : ℝ)))).const_mul c
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_pos hc hx

-- BEGIN READER scaled_terms
theorem scaled_terms (hc : 0 < c) :
    Tendsto (fun x => (f.u (c * x) - c * f.p * x) / x ^ 2) (𝓝[>] 0)
      (𝓝 (c ^ 2 * quadratic m σ f.p)) ∧
    Tendsto (fun x => f.u (c * x) / x) (𝓝[>] 0) (𝓝 (c * f.p)) := by
  have h : Tendsto (fun x => (f.u (c * x) - c * f.p * x) / x ^ 2) (𝓝[>] 0)
      (𝓝 (c ^ 2 * quadratic m σ f.p)) := by
    apply ((f.tip.comp (stretch_tip hc)).const_mul (c ^ 2)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    change c ^ 2 * ((f.u (c * x) - f.p * (c * x)) / (c * x) ^ 2) = _
    field_simp
  refine ⟨h, ?_⟩
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h' := (h.mul h0).add_const (c * f.p)
  rw [mul_zero, zero_add] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  field_simp
  ring
-- END READER scaled_terms

-- BEGIN READER pole_order
theorem pole_order (h : c ∈ slides f g) : g.p ≤ c * f.p := by
  have hs := (scaled_terms g one_pos).2
  simp only [one_mul] at hs
  apply le_of_tendsto_of_tendsto hs (scaled_terms f (zero_lt_one.trans_le h.1)).2
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_le_div_of_nonneg_right (h.2 x hx) (le_of_lt hx)
-- END READER pole_order

-- BEGIN READER pole_strict
theorem pole_strict (hm : 1 < m) (h : c ∈ slides f g) (hc : 1 < c) :
    g.p < c * f.p := by
  apply (pole_order f g h).lt_of_ne
  intro he
  have hs := (scaled_terms g one_pos).1
  simp only [one_mul, one_pow, he] at hs
  have hq : quadratic m σ (c * f.p) ≤ c ^ 2 * quadratic m σ f.p := by
    apply le_of_tendsto_of_tendsto hs (scaled_terms f (zero_lt_one.trans hc)).1
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_le_div_of_nonneg_right (sub_le_sub (h.2 x hx) le_rfl) (sq_nonneg x)
  have hdiff : quadratic m σ (c * f.p) - c ^ 2 * quadratic m σ f.p =
      c * f.p * (c - 1) / (2 * (m + 3)) := by
    unfold quadratic
    have : 0 < m + 3 := by linarith
    field_simp
    ring
  have hn : 0 < c * f.p * (c - 1) / (2 * (m + 3)) :=
    div_pos (mul_pos (mul_pos (by linarith) f.hp) (sub_pos.mpr hc)) (by linarith)
  exact (sub_nonpos.mpr hq).not_gt (hdiff.symm ▸ hn)
-- END READER pole_strict

-- BEGIN READER infinity_gap
theorem infinity_gap (hc : 0 < c) (he : g.U = f.U) :
    Tendsto (fun x => x * (f.u (c * x) - g.u x)) atTop
      (𝓝 (tailCoeff m σ f.U * (1 - 1 / c))) := by
  have h : Tendsto (fun x => c * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 tendsto_id
  have hg := g.tail
  rw [he] at hg
  have hb := hg.sub ((f.tail.comp h).div_const c)
  rw [show tailCoeff m σ f.U - tailCoeff m σ f.U / c =
    tailCoeff m σ f.U * (1 - 1 / c) by ring] at hb
  apply hb.congr
  intro x
  change x * (f.U - g.u x) - c * x * (f.U - f.u (c * x)) / c = _
  field_simp
  ring
-- END READER infinity_gap

-- BEGIN READER at_both_ends
theorem at_both_ends (hm : 1 < m) (ho : g.U ≤ f.U) (hc : 1 < c)
    (hp : g.p < c * f.p) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ x, 0 < x → x ∉ Icc a b → g.u x < f.u (c * x) := by
  have hc0 := zero_lt_one.trans hc
  have hs := (scaled_terms g one_pos).2
  simp only [one_mul] at hs
  have htip := hs.eventually_lt (scaled_terms f hc0).2 hp
  obtain ⟨a, ha, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp htip
  have hend : ∀ᶠ x in atTop, g.u x < f.u (c * x) := by
    rcases ho.eq_or_lt with he | hlt
    · have hpos : 0 < tailCoeff m σ f.U * (1 - 1 / c) :=
        mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hm)) f.final) f.hU)
          (sub_pos.mpr ((div_lt_iff₀ hc0).mpr (by linarith)))
      filter_upwards [(infinity_gap f g hc0 he).eventually (lt_mem_nhds hpos),
        eventually_gt_atTop 0] with x hx hx'
      exact sub_pos.mp (pos_of_mul_pos_right hx hx'.le)
    exact g.endValue.eventually_lt (f.endValue.comp
      ((tendsto_const_mul_atTop_of_pos hc0).mpr tendsto_id)) hlt
  obtain ⟨b, hb⟩ := eventually_atTop.1 hend
  refine ⟨a, max a b, ha, le_max_left _ _, fun x hx hx' => ?_⟩
  rcases lt_or_ge x a with h | h
  · exact (div_lt_div_iff_of_pos_right hx).mp (ht ⟨hx, h⟩)
  exact hb x (le_max_right _ _ |>.trans (lt_of_not_ge (fun h' => hx' ⟨h, h'⟩)).le)
-- END READER at_both_ends

private theorem dominates {d y : ℝ} (hd : 0 < d) (hy : 0 < y) (h : d ≤ c) :
    f.u (d * y) ≤ f.u (c * y) :=
  (increasing f).monotoneOn (mul_pos hd hy) (mul_pos (hd.trans_le h) hy)
    (mul_le_mul_of_nonneg_right h hy.le)

-- BEGIN READER start_slide
theorem start_slide (hm : 1 < m) (ho : g.U ≤ f.U) : (slides f g).Nonempty := by
  obtain ⟨d, hd'⟩ := exists_gt (max 1 (g.p / f.p))
  obtain ⟨hd, hp⟩ := max_lt_iff.mp hd'
  obtain ⟨a, b, ha, hab, h⟩ :=
    at_both_ends f g hm ho hd ((div_lt_iff₀ f.hp).mp hp)
  have hlim : Tendsto (fun c => f.u (c * a)) atTop (𝓝 f.U) :=
    f.endValue.comp ((tendsto_mul_const_atTop_of_pos ha).mpr tendsto_id)
  obtain ⟨c, hc, hc'⟩ := ((eventually_ge_atTop d).and
    (hlim.eventually (lt_mem_nhds ((below_limit g (ha.trans_le hab)).trans_le ho)))).exists
  refine ⟨c, hd.le.trans hc, fun x hx => ?_⟩
  by_cases hmid : x ∈ Icc a b
  · refine ((increasing g).monotoneOn hx (ha.trans_le hab) hmid.2).trans ?_
    have hc0 := zero_lt_one.trans_le (hd.le.trans hc)
    exact (show g.u b < f.u (c * a) from hc').le.trans
      ((increasing f).monotoneOn (mul_pos hc0 ha) (mul_pos hc0 hx)
        (mul_le_mul_of_nonneg_left hmid.1 hc0.le))
  exact (h x hx hmid).le.trans (dominates f (zero_lt_one.trans hd) hx hc)
-- END READER start_slide

-- BEGIN READER least_scale
theorem least_scale (hm : 1 < m) (ho : g.U ≤ f.U) :
    ∃ c, IsLeast (slides f g) c := by
  have hclosed : IsClosed (slides f g) := by
    have he : slides f g = Ici 1 ∩ ⋂ x ∈ Ioi (0 : ℝ), {d | g.u x ≤ f.u (d * x)} := by
      ext d
      simp [slides]
    rw [he]
    exact isClosed_Ici.inter (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (f.cont.comp (continuous_id.mul continuous_const)))
  have hb : BddBelow (slides f g) := ⟨1, fun _ h => h.1⟩
  exact ⟨_, hclosed.csInf_mem (start_slide f g hm ho) hb, fun _ h => csInf_le hb h⟩
-- END READER least_scale

-- BEGIN READER compact_gap
theorem compact_gap (h : c ∈ slides f g) (hc : 1 < c) {a b : ℝ}
    (ha : 0 < a) :
    ∀ᶠ d in 𝓝 c, ∀ x ∈ Icc a b, g.u x < f.u (d * x) := by
  have ho : IsOpen {z : ℝ × ℝ | g.u z.2 < f.u (z.1 * z.2)} :=
    isOpen_lt (g.cont.comp continuous_snd) (f.cont.comp (continuous_fst.mul continuous_snd))
  have hsub : ({c} : Set ℝ) ×ˢ Icc a b ⊆ {z : ℝ × ℝ | g.u z.2 < f.u (z.1 * z.2)} := by
    rintro ⟨d, x⟩ ⟨hd, hx⟩
    change d = c at hd
    subst d
    exact strict_inside f g h hc (ha.trans_le hx.1)
  obtain ⟨u, v, hu, _, hcu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho hsub
  filter_upwards [hu.mem_nhds (hcu (mem_singleton c))] with d hd x hx
  exact huv (show (d, x) ∈ u ×ˢ v from ⟨hd, hv hx⟩)
-- END READER compact_gap

-- BEGIN READER no_sticking
theorem no_sticking (hm : 1 < m) (ho : g.U ≤ f.U)
    (h : IsLeast (slides f g) c) : c = 1 := by
  have hc1 := h.1.1
  by_contra hne
  have hc := hc1.lt_of_ne (Ne.symm hne)
  obtain ⟨d, hd, hdc⟩ := exists_between (max_lt hc
    ((div_lt_iff₀ f.hp).mpr (pole_strict f g hm h.1 hc)))
  obtain ⟨hd1, hdp⟩ := max_lt_iff.mp hd
  obtain ⟨a, b, ha, _, he⟩ := at_both_ends f g hm ho hd1 ((div_lt_iff₀ f.hp).mp hdp)
  have hg := (compact_gap f g h.1 hc (b := b) ha).filter_mono
    (show 𝓝[<] c ≤ 𝓝 c from nhdsWithin_le_nhds)
  obtain ⟨r, hr, hr'⟩ := (hg.and (Ioo_mem_nhdsLT hdc)).exists
  apply hr'.2.not_ge
  apply h.2
  refine ⟨(hd1.trans hr'.1).le, fun x hx => ?_⟩
  by_cases hin : x ∈ Icc a b
  · exact (hr x hin).le
  exact (he x hx hin).le.trans (dominates f (zero_lt_one.trans hd1) hx hr'.1.le)
-- END READER no_sticking

-- BEGIN READER comparison
theorem comparison (hm : 1 < m) (ho : g.U ≤ f.U) :
    g.p ≤ f.p ∧ ∀ x, 0 < x → g.u x ≤ f.u x := by
  obtain ⟨c, hc⟩ := least_scale f g hm ho
  have he := no_sticking f g hm ho hc
  subst c
  exact ⟨by simpa using pole_order f g hc.1, fun x hx => by simpa using hc.1.2 x hx⟩
-- END READER comparison

-- BEGIN READER same_opening
theorem same_opening (hm : 1 < m) (ho : f.U = g.U) :
    f.p = g.p ∧ ∀ x, 0 < x → f.u x = g.u x := by
  obtain ⟨h, h'⟩ := comparison f g hm ho.ge
  obtain ⟨k, k'⟩ := comparison g f hm ho.le
  exact ⟨le_antisymm k h, fun x hx => le_antisymm (k' x hx) (h' x hx)⟩
-- END READER same_opening

-- BEGIN READER ordered_openings
theorem ordered_openings (hm : 1 < m) (hp : f.p < g.p) : f.U < g.U := by
  exact lt_of_not_ge fun h => hp.not_ge (comparison f g hm h).1
-- END READER ordered_openings

end RicciFlow.Geometry.OpeningSlide
