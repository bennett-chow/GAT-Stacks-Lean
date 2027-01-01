/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.AlmostMonotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The limit of a frequency (decay rate) and a two-wave model

Source: Differential Geometry Stacks Project, geometric analysis, harmonic maps,
`frequency.html#limit` and `#waves`.

**The limit.** Let `ρ(t) ≥ 0` be a decay rate (a frequency) on `(a, ∞)`, differentiable with
`ρ'(t) ≤ g(t)`, where `g` is integrable on `(a, ∞)`. Then `ρ(t)` converges to some `λ ≥ 0`, and
for every `t > a`
`λ - ∫_{(t,∞)} g ≤ ρ(t)`.
The limit exists by `RicciFlow.Analysis.tendsto_of_hasDerivAt_le_integrable` (the lower bound
`ρ ≥ 0` supplies the boundedness below); `λ ≥ 0` because each `ρ(t) ≥ 0`. For the bound, the
fundamental theorem of calculus with `ρ' ≤ g` gives `ρ(b) - ρ(t) ≤ ∫_t^b g` for `a < t ≤ b`; let
`b → ∞`. The split `λ > 0` or `λ = 0` is only a statement about the logarithmic
rate: if `ρ = -(log S)'` with `S > 0`, then `log S(t) = -λt + o(t)`, i.e.
`S = e^{-λt + o(t)}`. It does not give `S = O(e^{-λt})`, nor convergence of the rescaled
solution `e^{λt} S` to a nonzero profile: `S(t) = t e^{-t}` on `(1, ∞)` has
`ρ = 1 - 1/t ≥ 0`, `ρ' = 1/t²` integrable and `λ = 1`, yet `e^t S(t) = t`. The page's two
geometric alternatives need more than these scalar hypotheses. The terminal-positivity
statement on the same page (`#stop`) is Qin's
`terminal_positive_of_dirichlet_quotient_bounds` in `DifferentialGeometry`; it is not redone here.

**Two waves.** With `α = 1/3`, `β = 4/3`, take the amplitude `S(t)` with
`S(t)² = α² e^{-2αt} + β² e^{-2βt}`. Its decay rate is
`ρ = -(log S)' = (α³ e^{-2αt} + β³ e^{-2βt}) / S²`.
Put `u = e^{-2t}` and `p = 16u / (1 + 16u)`, the share of the fast wave. Dividing numerator and
denominator by `α² e^{-2αt}` (note `β²/α² = 16` and `e^{-2βt}/e^{-2αt} = u`) gives
`ρ = α(1 - p) + βp = 1/3 + p`. Since `u' = -2u`, `p' = -2p(1 - p)`, hence also
`ρ' = -2p(1 - p)`, and `ρ → 1/3` because `p → 0`. At `t = log 4`, `16u = 1`, so `p = 1/2`,
`ρ = 5/6` and `ρ' = -1/2`: the rate drops fastest when the two waves carry equal weight.
-/

namespace RicciFlow.Analysis.FrequencyRate

open MeasureTheory Set Filter Topology Real

/-- **Limit of a frequency with an integrable upper derivative bound.** If `ρ ≥ 0` on `(a, ∞)`
(used for the limit to exist and to be `≥ 0`), `ρ` is differentiable there with `ρ' ≤ g`, and `g`
is integrable on `(a, ∞)` (used both for convergence and for the tail integral), then
`ρ(t) → λ` for some `λ ≥ 0`, and `ρ(t) ≥ λ - ∫_{(t,∞)} g` for every `t > a`. -/
theorem tendsto_and_lower_bound {ρ ρ' g : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t ∈ Ioi a, HasDerivAt ρ (ρ' t) t) (hle : ∀ t ∈ Ioi a, ρ' t ≤ g t)
    (h0 : ∀ t ∈ Ioi a, 0 ≤ ρ t) (hg : IntegrableOn g (Ioi a)) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto ρ atTop (𝓝 L) ∧
      ∀ t ∈ Ioi a, L - ∫ s in Ioi t, g s ≤ ρ t := by
  obtain ⟨L, hL⟩ := tendsto_of_hasDerivAt_le_integrable hd hle hg
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact h0 t ht⟩
  refine ⟨L, ge_of_tendsto hL ?_, hL, ?_⟩
  · filter_upwards [eventually_gt_atTop a] with t ht using h0 t ht
  intro t ht
  have hgt : IntegrableOn g (Ioi t) := hg.mono_set (Ioi_subset_Ioi (le_of_lt ht))
  -- the increment bound `ρ b - ρ t ≤ ∫_t^b g` for `t ≤ b`
  have hinc : ∀ b, t ≤ b → ρ b - ρ t ≤ ∫ u in t..b, g u := by
    intro b htb
    have hI : Icc t b ⊆ Ioi a := fun x hx => lt_of_lt_of_le ht hx.1
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := ρ') htb ?_ ?_
      (hg.mono_set hI) ?_
    · exact fun x hx => (hd x (hI hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (hI (Ioo_subset_Icc_self hx))).hasDerivWithinAt
    · exact fun x hx => hle x (hI (Ioo_subset_Icc_self hx))
  have hlim : Tendsto (fun b => ρ b - ρ t - ∫ u in t..b, g u) atTop
      (𝓝 (L - ρ t - ∫ u in Ioi t, g u)) :=
    (hL.sub_const _).sub (intervalIntegral_tendsto_integral_Ioi t hgt tendsto_id)
  have hle0 : L - ρ t - ∫ u in Ioi t, g u ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with b hb
    linarith [hinc b hb]
  linarith

/-- The squared amplitude `S(t)² = α² e^{-2αt} + β² e^{-2βt}` of two decaying waves with rates
`α = 1/3` and `β = 4/3`. It is positive. -/
noncomputable def twoWaveSq (t : ℝ) : ℝ :=
  (1 / 3 : ℝ) ^ 2 * exp (-2 * (1 / 3) * t) + (4 / 3 : ℝ) ^ 2 * exp (-2 * (4 / 3) * t)

/-- The decay rate `ρ = -(log S)' = (α³ e^{-2αt} + β³ e^{-2βt}) / S²` of the two-wave amplitude,
with `α = 1/3`, `β = 4/3`. It is a weighted average of `α` and `β`. -/
noncomputable def twoWaveRate (t : ℝ) : ℝ :=
  ((1 / 3 : ℝ) ^ 3 * exp (-2 * (1 / 3) * t) + (4 / 3 : ℝ) ^ 3 * exp (-2 * (4 / 3) * t)) /
    twoWaveSq t

/-- The weight `p(t) = 16 e^{-2t} / (1 + 16 e^{-2t})` of the fast wave (rate `β = 4/3`) in the
two-wave rate; `0 < p < 1` and `p → 0` as `t → ∞`. -/
noncomputable def twoWaveWeight (t : ℝ) : ℝ :=
  16 * exp (-2 * t) / (1 + 16 * exp (-2 * t))

/-- The fast exponential factors through the slow one: `e^{-2βt} = e^{-2αt} e^{-2t}`. -/
lemma exp_fast (t : ℝ) :
    exp (-2 * (4 / 3) * t) = exp (-2 * (1 / 3) * t) * exp (-2 * t) := by
  rw [← exp_add]; ring_nf

/-- `ρ = 1/3 + p`: dividing by `α² e^{-2αt}` turns the rate into `(1 + 64u) / (3(1 + 16u))`
with `u = e^{-2t}`. -/
lemma twoWaveRate_eq (t : ℝ) : twoWaveRate t = 1 / 3 + twoWaveWeight t := by
  have hE := exp_pos (-2 * (1 / 3) * t)
  have hu := exp_pos (-2 * t)
  unfold twoWaveRate twoWaveSq twoWaveWeight
  rw [exp_fast]
  field_simp
  ring

/-- `p' = -2p(1 - p)`, from `u' = -2u` with `u = e^{-2t}`. -/
lemma hasDerivAt_twoWaveWeight (t : ℝ) :
    HasDerivAt twoWaveWeight (-2 * twoWaveWeight t * (1 - twoWaveWeight t)) t := by
  have hu := exp_pos (-2 * t)
  have h1 : HasDerivAt (fun s => exp (-2 * s)) (exp (-2 * t) * (-2 * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-2)).exp
  have h := (h1.const_mul 16).div ((h1.const_mul 16).const_add 1) (by positivity)
  convert h using 1
  · rfl
  · unfold twoWaveWeight
    field_simp
    ring

/-- The derivative of the squared amplitude: `(S²)' = -2(α³ e^{-2αt} + β³ e^{-2βt})`. -/
lemma hasDerivAt_twoWaveSq (t : ℝ) :
    HasDerivAt twoWaveSq
      (-2 * ((1 / 3 : ℝ) ^ 3 * exp (-2 * (1 / 3) * t) +
        (4 / 3 : ℝ) ^ 3 * exp (-2 * (4 / 3) * t))) t := by
  have hα : HasDerivAt (fun s => exp (-2 * (1 / 3) * s))
      (exp (-2 * (1 / 3) * t) * (-2 * (1 / 3) * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-2 * (1 / 3))).exp
  have hβ : HasDerivAt (fun s => exp (-2 * (4 / 3) * s))
      (exp (-2 * (4 / 3) * t) * (-2 * (4 / 3) * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-2 * (4 / 3))).exp
  convert (hα.const_mul ((1 / 3 : ℝ) ^ 2)).add (hβ.const_mul ((4 / 3 : ℝ) ^ 2)) using 1
  · rfl
  · ring

/-- `e^{-2 log 4} = 1/16`, so `16 e^{-2t} = 1` at `t = log 4`. -/
lemma exp_neg_two_log_four : exp (-2 * log 4) = 1 / 16 := by
  have : -2 * log 4 = log (1 / 16) := by
    rw [one_div, log_inv, show (16 : ℝ) = 4 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  rw [this, exp_log (by norm_num)]

/-- **The two-wave model.** For `S² = α² e^{-2αt} + β² e^{-2βt}` with `α = 1/3`, `β = 4/3`:
the rate `ρ = (α³ e^{-2αt} + β³ e^{-2βt}) / S²` is `-(log S)'`; with the fast-wave weight
`p = 16 e^{-2t} / (1 + 16 e^{-2t})`, `ρ = α(1 - p) + βp = 1/3 + p`; `p' = ρ' = -2p(1 - p)`;
`ρ → 1/3`; and at `t = log 4`, `p = 1/2`, `ρ = 5/6`, `ρ' = -1/2`. -/
theorem twoWave_spec :
    (∀ t : ℝ, HasDerivAt (fun s => -log (sqrt (twoWaveSq s))) (twoWaveRate t) t) ∧
    (∀ t : ℝ, twoWaveRate t = 1 / 3 * (1 - twoWaveWeight t) + 4 / 3 * twoWaveWeight t) ∧
    (∀ t : ℝ, twoWaveRate t = 1 / 3 + twoWaveWeight t) ∧
    (∀ t : ℝ, HasDerivAt twoWaveWeight
      (-2 * twoWaveWeight t * (1 - twoWaveWeight t)) t) ∧
    (∀ t : ℝ, HasDerivAt twoWaveRate (-2 * twoWaveWeight t * (1 - twoWaveWeight t)) t) ∧
    Tendsto twoWaveRate atTop (𝓝 (1 / 3)) ∧
    twoWaveWeight (log 4) = 1 / 2 ∧
    twoWaveRate (log 4) = 5 / 6 ∧
    HasDerivAt twoWaveRate (-1 / 2) (log 4) := by
  have hfun : twoWaveRate = fun t => 1 / 3 + twoWaveWeight t := funext twoWaveRate_eq
  have hrate : ∀ t : ℝ,
      HasDerivAt twoWaveRate (-2 * twoWaveWeight t * (1 - twoWaveWeight t)) t := by
    intro t
    rw [hfun]
    exact (hasDerivAt_twoWaveWeight t).const_add _
  have hp4 : twoWaveWeight (log 4) = 1 / 2 := by
    unfold twoWaveWeight
    rw [exp_neg_two_log_four]
    norm_num
  refine ⟨?_, ?_, twoWaveRate_eq, hasDerivAt_twoWaveWeight, hrate, ?_, hp4, ?_, ?_⟩
  · intro t
    have hpos : 0 < twoWaveSq t := by unfold twoWaveSq; positivity
    have hsq := sqrt_pos.2 hpos
    have h := (((hasDerivAt_twoWaveSq t).sqrt hpos.ne').log hsq.ne').neg
    convert h using 1
    rw [div_div, mul_assoc (2 : ℝ), mul_self_sqrt hpos.le, twoWaveRate]
    field_simp
  · intro t
    rw [twoWaveRate_eq]
    ring
  · -- `u = e^{-2t} → 0`, hence `p → 0` and `ρ = 1/3 + p → 1/3`
    have hu : Tendsto (fun t : ℝ => exp (-2 * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have hp : Tendsto twoWaveWeight atTop (𝓝 0) := by
      have := (hu.const_mul 16).div ((hu.const_mul 16).const_add 1) (by norm_num)
      rw [show (16 : ℝ) * 0 / (1 + 16 * 0) = 0 by norm_num] at this
      exact this
    rw [hfun]
    simpa using hp.const_add (1 / 3 : ℝ)
  · rw [twoWaveRate_eq, hp4]
    norm_num
  · convert hrate (log 4) using 1
    rw [hp4]
    norm_num

end RicciFlow.Analysis.FrequencyRate
