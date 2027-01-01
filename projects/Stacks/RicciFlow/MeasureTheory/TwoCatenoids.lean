/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Two catenoids for the same rings

Source: DG Stacks, geometric measure theory, "Two catenoids for the same rings"
(`/threetheorems/geometric-measure-theory/catenoid.html`).

A catenoid is the surface of revolution of a profile `r(x) = a cosh((x - x₀)/a)` with neck
radius `a > 0` about the `x`-axis. Its profile solves the minimal-surface equation of a
surface of revolution, `r r'' = 1 + r'²` (`catenary_ode`): here `r' = sinh((x - x₀)/a)` and
`r'' = cosh((x - x₀)/a)/a`, so `r r'' = cosh² = 1 + sinh²`.

Fix two coaxial rings of radius `1` at `x = ±d`, `d > 0`. A catenoid passes through both iff
`x₀ = 0` and `a cosh(d/a) = 1`; with `h = d/a` this says `a = 1/cosh h` and
`d = φ(h) := h / cosh h` (`rings_match_iff`; `φ` is `halfGap`).

Shape of `φ` (`halfGap_shape`): `φ'(h) = (1 - h tanh h)/cosh h`. The function
`g(h) = cosh h - h sinh h` has `g' = -h cosh h < 0` for `h > 0`, `g(0) = 1`, `g(2) < 0`, and
`1 - h tanh h = g(h)/cosh h`. So there is a unique `h* > 0` with `h* tanh h* = 1` (`hStar`);
`φ` increases strictly on `[0, h*]`, decreases strictly on `[h*, ∞)`, tends to `0` at `∞`, and
its maximum is `d_max = φ(h*) = 1/sinh h*`.

Count (`catenoid_count`): for `0 < d < d_max` there are exactly two parameters
`0 < h₁ < h* < h₂` with `φ(h) = d` (two catenoids; the one with smaller `h` has the wider
neck `a = 1/cosh h`); for `d = d_max` exactly one, `h*`; for `d > d_max` none.
We do not certify the numerical value `d_max ≈ 0.6627`; the checks prove only
`0.5081 < d_max < 1`.
-/

namespace RicciFlow.MeasureTheory.TwoCatenoids

open Real Set Filter

/-- The half-gap `φ(h) = h / cosh h`: rings of radius `1` at `x = ±d` lie on the catenoid of
neck radius `a = 1/cosh h` exactly when `d = φ(h)`, where `h = d/a > 0`. -/
noncomputable def halfGap (h : ℝ) : ℝ := h / Real.cosh h

/-- The critical parameter `h*`, chosen as a positive root of `h tanh h = 1`. The choice is
well defined because such a root exists and is unique (`halfGap_shape`). -/
noncomputable def hStar : ℝ := Classical.epsilon fun h : ℝ => 0 < h ∧ h * Real.tanh h = 1

/-- The catenary `r(x) = a cosh((x - x₀)/a)`, `a ≠ 0`, solves `r r'' = 1 + r'²`, the profile
equation of a minimal surface of revolution. `a ≠ 0` is used to cancel `a · (1/a)`. -/
theorem catenary_ode (a x₀ x : ℝ) (ha : a ≠ 0) :
    a * Real.cosh ((x - x₀) / a) *
        deriv (deriv fun y => a * Real.cosh ((y - x₀) / a)) x =
      1 + deriv (fun y => a * Real.cosh ((y - x₀) / a)) x ^ 2 := by
  have hu : ∀ y, HasDerivAt (fun y => (y - x₀) / a) (1 / a) y := fun y => by
    simpa using ((hasDerivAt_id y).sub_const x₀).div_const a
  have h1 : deriv (fun y => a * Real.cosh ((y - x₀) / a)) = fun y => Real.sinh ((y - x₀) / a) := by
    funext y
    refine (((hu y).cosh).const_mul a).deriv.trans ?_
    field_simp
  have h2 : deriv (fun y => Real.sinh ((y - x₀) / a)) x = Real.cosh ((x - x₀) / a) * (1 / a) :=
    ((hu x).sinh).deriv
  rw [h1, h2]
  beta_reduce
  have e : a * Real.cosh ((x - x₀) / a) * (Real.cosh ((x - x₀) / a) * (1 / a)) =
      Real.cosh ((x - x₀) / a) ^ 2 := by
    field_simp
  rw [e, Real.cosh_sq]
  ring

/-- `g(h) = cosh h - h sinh h`; its sign is the sign of `φ'(h)`, as `cosh h > 0`. -/
noncomputable def g (h : ℝ) : ℝ := Real.cosh h - h * Real.sinh h

/-- `g'(h) = -h cosh h`. -/
theorem hasDerivAt_g (h : ℝ) : HasDerivAt g (-(h * Real.cosh h)) h := by
  change HasDerivAt (fun x => Real.cosh x - x * Real.sinh x) _ h
  exact ((Real.hasDerivAt_cosh h).sub
    ((hasDerivAt_id' (x := h)).mul (Real.hasDerivAt_sinh h))).congr_deriv (by ring)

/-- `g` is strictly decreasing on `[0, ∞)`, since `g' = -h cosh h < 0` for `h > 0`. -/
theorem g_strictAntiOn : StrictAntiOn g (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun x _ => (hasDerivAt_g x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_g x).deriv]
  have := Real.cosh_pos x
  have hx' : (0:ℝ) < x := hx
  nlinarith

/-- `h tanh h = 1` iff `g(h) = 0` (multiply by `cosh h > 0`). -/
theorem mul_tanh_eq_one_iff (h : ℝ) : h * Real.tanh h = 1 ↔ g h = 0 := by
  have hc := (Real.cosh_pos h).ne'
  rw [Real.tanh_eq_sinh_div_cosh, g, mul_div_assoc', div_eq_one_iff_eq hc, sub_eq_zero, eq_comm]

/-- `g(2) = (3e⁻² - e²)/2 < 0`, using `e² ≥ 3`. -/
theorem g_two_neg : g 2 < 0 := by
  have h1 := Real.add_one_le_exp 2
  have h2 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-2)
  rw [g, Real.cosh_eq, Real.sinh_eq]
  nlinarith

/-- A root of `h tanh h = 1` with `h > 0` exists, by the intermediate value theorem for `g` on
`[0, 2]` (`g(0) = 1 > 0 > g(2)`). -/
theorem exists_root : ∃ h : ℝ, 0 < h ∧ h * Real.tanh h = 1 := by
  have hc : ContinuousOn g (Icc 0 2) :=
    fun x _ => (hasDerivAt_g x).continuousAt.continuousWithinAt
  have h0 : g 0 = 1 := by simp [g]
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 2) hc
    (show (0:ℝ) ∈ Icc (g 2) (g 0) from ⟨g_two_neg.le, by rw [h0]; norm_num⟩)
  refine ⟨c, lt_of_le_of_ne hc.1 ?_, (mul_tanh_eq_one_iff c).2 hgc⟩
  rintro rfl
  rw [h0] at hgc
  norm_num at hgc

/-- `h* > 0` and `h* tanh h* = 1`. -/
theorem hStar_spec : 0 < hStar ∧ hStar * Real.tanh hStar = 1 :=
  Classical.epsilon_spec exists_root

/-- `g(h*) = 0`. -/
theorem g_hStar : g hStar = 0 := (mul_tanh_eq_one_iff _).1 hStar_spec.2

/-- `g > 0` on `[0, h*)`, as `g` decreases strictly to `g(h*) = 0`. -/
theorem g_pos_of_lt {x : ℝ} (hx : 0 ≤ x) (hxs : x < hStar) : 0 < g x := by
  rw [← g_hStar]; exact g_strictAntiOn hx hStar_spec.1.le hxs

/-- `g < 0` on `(h*, ∞)`. -/
theorem g_neg_of_lt {x : ℝ} (hxs : hStar < x) : g x < 0 := by
  rw [← g_hStar]
  exact g_strictAntiOn hStar_spec.1.le (hStar_spec.1.le.trans hxs.le) hxs

/-- `φ'(h) = (1 - h tanh h)/cosh h`, by the quotient rule. -/
theorem hasDerivAt_halfGap (h : ℝ) :
    HasDerivAt halfGap ((1 - h * Real.tanh h) / Real.cosh h) h := by
  have hc := (Real.cosh_pos h).ne'
  change HasDerivAt (fun x => x / Real.cosh x) _ h
  refine ((hasDerivAt_id' (x := h)).div (Real.hasDerivAt_cosh h) hc).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- `φ'(h) = g(h)/cosh² h`. -/
theorem deriv_halfGap (h : ℝ) : deriv halfGap h = g h / Real.cosh h ^ 2 := by
  rw [(hasDerivAt_halfGap h).deriv, g, Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos h).ne'
  field_simp

/-- `φ` is continuous, since `cosh > 0`. -/
theorem continuous_halfGap : Continuous halfGap :=
  continuous_id.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-- `φ` is strictly increasing on `[0, h*]`, since `φ' = g/cosh² > 0` inside. -/
theorem halfGap_strictMonoOn : StrictMonoOn halfGap (Icc 0 hStar) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 hStar) continuous_halfGap.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_halfGap]
  exact div_pos (g_pos_of_lt hx.1.le hx.2) (pow_pos (Real.cosh_pos x) 2)

/-- The derivative `φ' = g/cosh²` is negative for `h > h*` (at `h*` itself it is `0`), so `φ` is
strictly decreasing on `[h*, ∞)`. -/
theorem halfGap_strictAntiOn : StrictAntiOn halfGap (Ici hStar) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici hStar) continuous_halfGap.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [deriv_halfGap]
  exact div_neg_of_neg_of_pos (g_neg_of_lt hx) (pow_pos (Real.cosh_pos x) 2)

/-- `φ(h) → 0` as `h → ∞`, from `0 ≤ φ(h) ≤ 2 h e⁻ʰ` for `h ≥ 0` (as `cosh h ≥ eʰ/2`). -/
theorem tendsto_halfGap : Tendsto halfGap atTop (nhds 0) := by
  have hup : Tendsto (fun x : ℝ => 2 * (x ^ 1 * Real.exp (-x))) atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg hx (Real.cosh_pos x).le
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [halfGap, div_le_iff₀ (Real.cosh_pos x)]
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 : 2 * (x ^ 1 * Real.exp (-x)) * Real.cosh x
        = x * (Real.exp (-x) * Real.exp x) + x * Real.exp (-x) ^ 2 := by
      rw [Real.cosh_eq]; ring
    rw [h3, h2]
    have := mul_nonneg hx (sq_nonneg (Real.exp (-x)))
    linarith

/-- `d_max = φ(h*) = 1/sinh h*`, from `h* sinh h* = cosh h*` and `sinh h* > 0`. -/
theorem halfGap_hStar : halfGap hStar = 1 / Real.sinh hStar := by
  have hs : 0 < Real.sinh hStar := Real.sinh_pos_iff.2 hStar_spec.1
  have hg := g_hStar
  rw [g, sub_eq_zero] at hg
  rw [halfGap, div_eq_div_iff (Real.cosh_pos _).ne' hs.ne']
  linarith

/-- The shape of the half-gap function: `h*` is the unique positive root of `h tanh h = 1`;
`φ'(h) = (1 - h tanh h)/cosh h`; `φ` rises strictly on `[0, h*]`, falls strictly on `[h*, ∞)`,
tends to `0`, and has maximum `φ(h*) = 1/sinh h*`. -/
theorem halfGap_shape :
    (0 < hStar ∧ hStar * Real.tanh hStar = 1 ∧
      ∀ h : ℝ, 0 < h → h * Real.tanh h = 1 → h = hStar) ∧
    (∀ h : ℝ, HasDerivAt halfGap ((1 - h * Real.tanh h) / Real.cosh h) h) ∧
    StrictMonoOn halfGap (Set.Icc 0 hStar) ∧
    StrictAntiOn halfGap (Set.Ici hStar) ∧
    Filter.Tendsto halfGap Filter.atTop (nhds 0) ∧
    halfGap hStar = 1 / Real.sinh hStar := by
  refine ⟨⟨hStar_spec.1, hStar_spec.2, fun h hh ht => ?_⟩, hasDerivAt_halfGap,
    halfGap_strictMonoOn, halfGap_strictAntiOn, tendsto_halfGap, halfGap_hStar⟩
  exact g_strictAntiOn.injOn hh.le hStar_spec.1.le
    (((mul_tanh_eq_one_iff h).1 ht).trans g_hStar.symm)

/-- For `a, d > 0`, the catenary `a cosh((x - x₀)/a)` passes through rings of radius `1` at
`x = ±d` iff it is centred (`x₀ = 0`) and `a = 1/cosh h`, `d = φ(h)` for some `h > 0`
(namely `h = d/a`). `d > 0` forces `x₀ = 0`; `a > 0` lets us cancel `a` and take `h > 0`. -/
theorem rings_match_iff (a d x₀ : ℝ) (ha : 0 < a) (hd : 0 < d) :
    (a * Real.cosh ((d - x₀) / a) = 1 ∧ a * Real.cosh ((-d - x₀) / a) = 1) ↔
      x₀ = 0 ∧ ∃ h : ℝ, 0 < h ∧ a = 1 / Real.cosh h ∧ halfGap h = d := by
  constructor
  · rintro ⟨h1, h2⟩
    have hc : Real.cosh ((d - x₀) / a) = Real.cosh ((-d - x₀) / a) :=
      mul_left_cancel₀ ha.ne' (h1.trans h2.symm)
    have habs : |(d - x₀) / a| = |(-d - x₀) / a| :=
      le_antisymm (Real.cosh_le_cosh.1 hc.le) (Real.cosh_le_cosh.1 hc.ge)
    rw [abs_div, abs_div, div_left_inj' (abs_pos.2 ha.ne').ne'] at habs
    have hx : x₀ = 0 := by
      rcases abs_eq_abs.1 habs with h | h
      · linarith
      · linarith
    subst hx
    refine ⟨rfl, d / a, div_pos hd ha, ?_, ?_⟩
    · simpa using eq_one_div_of_mul_eq_one_left h1
    · have h1' : a * Real.cosh (d / a) = 1 := by simpa using h1
      have hc' := (Real.cosh_pos (d / a)).ne'
      rw [halfGap]
      field_simp
      linarith
  · rintro ⟨rfl, h, hh, rfl, rfl⟩
    have hc := (Real.cosh_pos h).ne'
    have hq : h / Real.cosh h / (1 / Real.cosh h) = h := by field_simp
    have hk : 1 / Real.cosh h * Real.cosh h = 1 := by field_simp
    simp only [halfGap, sub_zero, neg_div, hq, Real.cosh_neg, hk, and_self]

/-- `φ(h) ≤ φ(h*)` for `h ≥ 0`: `d_max` is the maximum. -/
theorem halfGap_le (h : ℝ) (hh : 0 ≤ h) : halfGap h ≤ halfGap hStar := by
  rcases le_total h hStar with h' | h'
  · exact halfGap_strictMonoOn.monotoneOn ⟨hh, h'⟩ ⟨hStar_spec.1.le, le_rfl⟩ h'
  · exact halfGap_strictAntiOn.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h') h'

/-- Counting catenoids spanning rings of radius `1` at `x = ±d`: two parameters
`0 < h₁ < h* < h₂` if `0 < d < d_max`, only `h*` if `d = d_max`, none if `d > d_max`. -/
theorem catenoid_count (d : ℝ) :
    (0 < d → d < halfGap hStar →
      ∃ h₁ h₂ : ℝ, 0 < h₁ ∧ h₁ < hStar ∧ hStar < h₂ ∧
        {h : ℝ | 0 < h ∧ halfGap h = d} = {h₁, h₂}) ∧
    (d = halfGap hStar → {h : ℝ | 0 < h ∧ halfGap h = d} = {hStar}) ∧
    (halfGap hStar < d → {h : ℝ | 0 < h ∧ halfGap h = d} = ∅) := by
  have hs := hStar_spec.1
  have h0 : halfGap 0 = 0 := by simp [halfGap]
  refine ⟨fun hd hdM => ?_, fun hdM => ?_, fun hdM => ?_⟩
  · obtain ⟨h₁, hm₁, he₁⟩ := intermediate_value_Icc hs.le continuous_halfGap.continuousOn
      (show d ∈ Icc (halfGap 0) (halfGap hStar) from ⟨by rw [h0]; exact hd.le, hdM.le⟩)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_halfGap.eventually (gt_mem_nhds hd))
    set b := max N (hStar + 1) with hb
    have hb1 : halfGap b < d := hN b (le_max_left _ _)
    have hb2 : hStar ≤ b := (by linarith : hStar ≤ hStar + 1).trans (le_max_right _ _)
    obtain ⟨h₂, hm₂, he₂⟩ := intermediate_value_Icc' hb2 continuous_halfGap.continuousOn
      (show d ∈ Icc (halfGap b) (halfGap hStar) from ⟨hb1.le, hdM.le⟩)
    have p₁ : 0 < h₁ := lt_of_le_of_ne hm₁.1 (by rintro rfl; rw [h0] at he₁; linarith)
    have q₁ : h₁ < hStar := lt_of_le_of_ne hm₁.2 (by rintro rfl; linarith)
    have q₂ : hStar < h₂ := lt_of_le_of_ne hm₂.1 (by rintro rfl; linarith)
    refine ⟨h₁, h₂, p₁, q₁, q₂, ?_⟩
    ext h
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hh, he⟩
      rcases le_total h hStar with h' | h'
      · left
        exact halfGap_strictMonoOn.injOn ⟨hh.le, h'⟩ ⟨p₁.le, q₁.le⟩ (he.trans he₁.symm)
      · right
        exact halfGap_strictAntiOn.injOn (mem_Ici.2 h') (mem_Ici.2 q₂.le) (he.trans he₂.symm)
    · rintro (rfl | rfl)
      · exact ⟨p₁, he₁⟩
      · exact ⟨hs.trans q₂, he₂⟩
  · subst hdM
    ext h
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hh, he⟩
      rcases le_total h hStar with h' | h'
      · exact halfGap_strictMonoOn.injOn ⟨hh.le, h'⟩ ⟨hs.le, le_rfl⟩ he
      · exact halfGap_strictAntiOn.injOn (mem_Ici.2 h') (mem_Ici.2 le_rfl) he
    · rintro rfl
      exact ⟨hs, rfl⟩
  · ext h
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hh he
    have := halfGap_le h hh.le
    linarith

end RicciFlow.MeasureTheory.TwoCatenoids
