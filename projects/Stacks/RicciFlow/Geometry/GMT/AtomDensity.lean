/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # An atom of first variation at the center does not spoil the density

Source: "Monotonicity under integral curvature bounds",
<https://ricciflow.org/threetheorems/geometric-measure-theory/power-error.html>,
sections "Exercise in dimension one" and "Why does an atom of first variation at the center
cause no problem?".

Fix a center `x₀`, radii `0 < s < b`, and let `r` be the distance to `x₀`. The page tests the
first variation with the cut-off radial field `X = r (1/max(r, s) - 1/b)₊ ∂_r`, whose length is
`radialLength s b r = r (1/max(r, s) - 1/b)₊`. This length is at most `1` and vanishes for
`r ≥ b`; it is `0` at the center `r = 0`, so an atom of first variation there is not seen.
Granting the varifold radial identity, which gives `A(s) ≤ A(b) + β(B_b ∖ {x₀})` with `A` the
density ratio and `β` the total variation of the first variation (not formalized here), the
scalar lemma below yields `limsup_{s↓0} A(s) ≤ liminf_{b↓0} A(b)`, since `β(B_{b₀}) < ∞`
makes the measure of the punctured ball tend to `0` as `b ↓ 0`. So the density exists. For the
end of a half-ray the mass of `B_t` is `t` and the density is `1/2`.

This file proves:

* `0 ≤ radialLength s b r ≤ 1` for `r > 0`, and `radialLength s b r = 0` for `r ≥ b`;
* an almost monotone nonnegative function with error tending to `0` has a limit at `0⁺`;
* `β(B_b(x) ∖ {x}) → 0` as `b ↓ 0` for a measure finite on some closed ball about `x`;
* the half-line `[0, ∞)` has mass `t` in `B_t(0)` and density `1/2` at `0` (the unit atom of
  first variation at its end point is the page's and is not formalized).

The varifold radial identity itself, which turns the test field into the inequality
`A(s) ≤ A(b) + β(B_b ∖ {x₀})`, is not formalized here. Lean checks the scalar and measure
ingredients only.
-/

open Filter Topology MeasureTheory Set

namespace RicciFlow.Geometry.GMT.AtomDensity

/-- Length `r (1/max(r, s) - 1/b)₊` of the cut-off radial field at distance `r` from the
center, for cut-off radii `0 < s < b`. -/
noncomputable def radialLength (s b r : ℝ) : ℝ := r * max (1 / max r s - 1 / b) 0

/-- The cut-off radial field is nonnegative in length. -/
theorem radialLength_nonneg :
    ∀ s b r : ℝ, 0 ≤ r → 0 ≤ RicciFlow.Geometry.GMT.AtomDensity.radialLength s b r := by
  intro s b r hr
  exact mul_nonneg hr (le_max_right _ _)

/-- The cut-off radial field vanishes outside the ball of radius `b`. -/
theorem radialLength_eq_zero :
    ∀ s b r : ℝ, 0 < s → s < b → b ≤ r →
      RicciFlow.Geometry.GMT.AtomDensity.radialLength s b r = 0 := by
  intro s b r hs hsb hbr
  have hr : max r s = r := max_eq_left (by linarith)
  have h : 1 / r - 1 / b ≤ 0 := by
    rw [sub_nonpos]; exact one_div_le_one_div_of_le (by linarith) hbr
  rw [radialLength, hr, max_eq_right h, mul_zero]

/-- The cut-off radial field has length at most one. -/
theorem radialLength_le_one :
    ∀ s b r : ℝ, 0 < s → s < b → 0 < r →
      RicciFlow.Geometry.GMT.AtomDensity.radialLength s b r ≤ 1 := by
  intro s b r hs hsb hr
  have hb : 0 < b := hs.trans hsb
  unfold radialLength
  rcases le_total r s with hrs | hsr
  · rw [max_eq_right hrs]
    rcases le_total (1 / s - 1 / b) 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]
      have : r * (1 / s - 1 / b) ≤ r * (1 / s) :=
        mul_le_mul_of_nonneg_left (by have := one_div_pos.mpr hb; linarith) hr.le
      have h2 : r * (1 / s) ≤ 1 := by
        rw [mul_one_div, div_le_one hs]; exact hrs
      linarith
  · rw [max_eq_left hsr]
    rcases le_total (1 / r - 1 / b) 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h, mul_sub, mul_one_div_cancel hr.ne']
      have : 0 ≤ r * (1 / b) := mul_nonneg hr.le (one_div_pos.mpr hb).le
      linarith

/-- If `β` is finite on some closed ball `B_{b₀}(x)`, then `β(B_b(x) ∖ {x}) → 0` as `b ↓ 0`:
the punctured balls decrease to the empty set. An atom of `β` at `x` is removed. -/
theorem punctured_ball_tendsto_zero :
    ∀ {X : Type} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
      (β : MeasureTheory.Measure X) (x : X) (b₀ : ℝ), 0 < b₀ →
      β (Metric.closedBall x b₀) ≠ ⊤ →
      Filter.Tendsto (fun b => β (Metric.closedBall x b \ {x}))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro X _ _ _ β x b₀ hb₀ hfin
  have key := tendsto_measure_biInter_gt (μ := β) (s := fun b => Metric.closedBall x b \ {x})
    (a := (0 : ℝ)) (fun r _ => (Metric.isClosed_closedBall.measurableSet.diff
      (measurableSet_singleton x)).nullMeasurableSet)
    (fun i j _ hij => sdiff_subset_sdiff_left (Metric.closedBall_subset_closedBall hij))
    ⟨b₀, hb₀, measure_ne_top_of_subset sdiff_subset hfin⟩
  have hempty : (⋂ r > (0 : ℝ), Metric.closedBall x r \ {x}) = ∅ := by
    ext y
    simp only [mem_iInter, Set.mem_sdiff, Metric.mem_closedBall, mem_singleton_iff,
      mem_empty_iff_false, iff_false, not_forall]
    by_cases hy : y = x
    · exact ⟨1, one_pos, fun h => h.2 hy⟩
    · have hd : 0 < dist y x := dist_pos.mpr hy
      refine ⟨dist y x / 2, half_pos hd, fun h => ?_⟩
      linarith [h.1]
  rw [hempty, measure_empty] at key
  exact key

/-- The half-line `[0, ∞)` with Lebesgue measure has mass `t` in the ball `B_t(0)`. -/
theorem half_ray_mass :
    ∀ t : ℝ, 0 ≤ t → (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ)))
      (Metric.closedBall 0 t) = ENNReal.ofReal t := by
  intro t ht
  have hset : Metric.closedBall (0 : ℝ) t ∩ Ici 0 = Icc 0 t := by
    ext y
    simp only [Real.closedBall_eq_Icc, zero_sub, zero_add, mem_inter_iff, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨by linarith, h⟩, h'⟩
  rw [Measure.restrict_apply measurableSet_closedBall, hset, Real.volume_Icc, sub_zero]

/-- The half-line `[0, ∞)` has density `μ(B_t)/(2t) → 1/2` at its end point. -/
theorem half_ray_density :
    Filter.Tendsto (fun t : ℝ => ((MeasureTheory.volume.restrict (Set.Ici (0 : ℝ)))
      (Metric.closedBall 0 t)).toReal / (2 * t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [half_ray_mass t ht.le, ENNReal.toReal_ofReal ht.le]
  field_simp

/-- If `A ≥ 0` and `A(s) ≤ A(b) + e(b)` for `0 < s < b ≤ b₀`, with `e(b) → 0` as `b ↓ 0`, then
`A` has a limit `L ≥ 0` at `0⁺`. The hypothesis gives `limsup_{s↓0} A ≤ A(b) + e(b)`, hence
`limsup A ≤ liminf A`. -/
theorem tendsto_of_almost_monotone :
    ∀ (A e : ℝ → ℝ) (b₀ : ℝ), 0 < b₀ → (∀ s, 0 < s → 0 ≤ A s) →
      (∀ s b, 0 < s → s < b → b ≤ b₀ → A s ≤ A b + e b) →
      Filter.Tendsto e (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto A (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  intro A e b₀ hb₀ hA hmono he
  set F : Filter ℝ := nhdsWithin 0 (Set.Ioi 0) with hF
  have hpos : ∀ᶠ s in F, 0 < s := self_mem_nhdsWithin
  have hlt : ∀ b, 0 < b → ∀ᶠ s in F, 0 < s ∧ s < b := fun b hb => by
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs using hs
  have hbelow : IsBoundedUnder (· ≥ ·) F A :=
    isBoundedUnder_of_eventually_ge (hpos.mono fun s hs => hA s hs)
  have habove : IsBoundedUnder (· ≤ ·) F A :=
    isBoundedUnder_of_eventually_le ((hlt b₀ hb₀).mono fun s hs =>
      hmono s b₀ hs.1 hs.2 le_rfl)
  have hco : IsCoboundedUnder (· ≤ ·) F A := hbelow.isCoboundedUnder_le
  have hco' : IsCoboundedUnder (· ≥ ·) F A := habove.isCoboundedUnder_ge
  -- limsup A ≤ A b + e b for 0 < b ≤ b₀
  have h1 : ∀ b, 0 < b → b ≤ b₀ → limsup A F ≤ A b + e b := fun b hb hbb =>
    limsup_le_of_le hco ((hlt b hb).mono fun s hs => hmono s b hs.1 hs.2 hbb)
  have h2 : limsup A F ≤ liminf A F := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ b in F, limsup A F - ε ≤ A b := by
      have he' : ∀ᶠ b in F, e b < ε := (he.eventually (gt_mem_nhds hε))
      have hle : ∀ᶠ b in F, b ≤ b₀ := (hlt b₀ hb₀).mono fun s hs => hs.2.le
      filter_upwards [he', hle, hpos] with b hb1 hb2 hb3
      linarith [h1 b hb3 hb2]
    have := le_liminf_of_le hco' hev
    linarith
  refine ⟨liminf A F, ?_, ?_⟩
  · exact le_liminf_of_le hco' (hpos.mono fun s hs => hA s hs)
  · exact tendsto_of_le_liminf_of_limsup_le le_rfl h2 habove hbelow

end RicciFlow.Geometry.GMT.AtomDensity
