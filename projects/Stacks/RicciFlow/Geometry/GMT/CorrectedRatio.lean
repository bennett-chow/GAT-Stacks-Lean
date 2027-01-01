/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Monotonicity of a corrected area ratio with a linear error bound

Source: DG Stacks Project, Geometric Measure Theory, "Correcting the area ratio"
(<https://ricciflow.org/threetheorems/geometric-measure-theory/curved-balls.html>), the result
"Monotonicity with a linear error bound" and its proof "How to allow jumps in the mass ratio",
together with the circle example ("Why must we correct the ratio?", "Check the exact identity
as the radius passes through one", "What does the continuous bound look like on the circle?").
The page cites L. Simon, *Introduction to Geometric Measure Theory*, Chapter 8, §3, (3.4),
(3.5) and Lemma 3.8.

For an `m`-varifold with weight `μ` and a centre `p`, the mass ratio is
`A(t) = μ(B_t(p)) / t^m`, and `T(t, b) ≥ 0` is the tilt integral over the annulus
`t < |x - p| ≤ b`. If the total variation of first variation on each ball `B_t(p)` is at most
`Λ ≥ 0` times its mass, the first variation formula gives, for `0 < t < b ≤ R`,

  `A(t) + T(t, b) ≤ A(b) + Λ ∫_t^b A(r) dr`.                                        (∗)

**What is formalized.** Everything after (∗). The geometric derivation of (∗) from the first
variation formula is *not* formalized here: the theorems below take (∗), the sign `T ≥ 0` and
local integrability of `A` as hypotheses about real functions. From (∗) we prove

* `jump_gronwall`: `A(s) + T(s) ≤ e^{Λ(b-s)} A(b)`. The ratio `A` may jump; the proof works
  with the continuous right side `F(t) = A(b) + Λ ∫_t^b A` and a Grönwall argument.
* `corrected_ratio_increment`: `e^{Λ s} T(s, b) ≤ e^{Λ b} A(b) - e^{Λ s} A(s)`.
* `corrected_ratio_monotoneOn`: `t ↦ e^{Λ t} A(t)` is nondecreasing on `(0, R]`.
* `ratio_limit_exists`: if also `A ≥ 0`, then `A(t)` has a finite limit `L ≥ 0` as `t → 0⁺`
  (the page divides by `ω_m` to get the density; that step is not formalized).

The unit circle in the plane, centred at the origin, has `A(t) = 0` for `t < 1` and
`A(t) = 2π/t` for `t ≥ 1` (`circleRatio`). We check `e^t A(t)` is nondecreasing
(`circle_corrected_monotoneOn`), the arithmetic of the jump identity
`A(b) - A(s) = 2π - 2π(1 - 1/b) = 2π/b` (the tilt and first-variation terms are not computed)
for `0 < s < 1 ≤ b` (`circle_jump_identity`), and the closed form of the continuous bound
`A(b) + ∫_t^b A = 2π (1/b + log (b / max(t, 1)))` (`circle_continuous_bound`).
-/

open Set Filter Topology

namespace RicciFlow.Geometry.GMT.CorrectedRatio

/-- **The continuous bound grows at most exponentially.** Fix radii `s < b` and a rate
`Λ ≥ 0`, and let `A` be integrable on `[s, b]`. Put `F(t) = A(b) + Λ ∫_t^b A(r) dr`, the
continuous right side of the integral inequality. If `A(t) ≤ F(t)` for `s ≤ t < b`, then
`F(s) ≤ e^{Λ(b-s)} A(b)`.

No sign of `A` is needed. The proof applies Mathlib's Grönwall inequality
`le_gronwallBound_of_liminf_deriv_right_le` to `G(τ) = F(b - τ)` on `[0, b - s]`. The slope of
`G` over `[τ, z]` is `Λ` times the average of `A` over `[b - z, b - τ]`; the hypothesis
`A ≤ F` and continuity of `F` bound that average by `F(b - τ) + ε` (this step uses `Λ ≥ 0`).
Hence the right lower Dini derivative of `G` is at most `Λ G`, and `G(0) = A(b)`. -/
theorem continuousBound_le_exp {A : ℝ → ℝ} {Λ s b : ℝ} (hΛ : 0 ≤ Λ) (hsb : s < b)
    (hA : IntervalIntegrable A MeasureTheory.volume s b)
    (hle : ∀ t ∈ Set.Ico s b, A t ≤ A b + Λ * ∫ r in t..b, A r) :
    A b + Λ * ∫ r in s..b, A r ≤ Real.exp (Λ * (b - s)) * A b := by
  set F : ℝ → ℝ := fun t => A b + Λ * ∫ r in t..b, A r with hF
  have hFc : ContinuousOn F (Icc s b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval_left
      (f := A) (μ := MeasureTheory.volume) (a := s) (b := b)
      (by
        rw [uIcc_of_le hsb.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsb.le).1 hA)
    rw [uIcc_of_le hsb.le] at h1
    exact continuousOn_const.add (continuousOn_const.mul h1)
  have hAF : ∀ t ∈ Icc s b, A t ≤ F t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · subst h; simp [F]
    · exact hle t ⟨ht.1, h⟩
  have hint : ∀ u v, u ∈ Icc s b → v ∈ Icc s b →
      IntervalIntegrable A MeasureTheory.volume u v :=
    fun u v hu hv => hA.mono_set (by
      rw [uIcc_of_le hsb.le]; exact uIcc_subset_Icc hu hv)
  set G : ℝ → ℝ := fun τ => F (b - τ) with hG
  have hGc : ContinuousOn G (Icc 0 (b - s)) := by
    refine hFc.comp (continuousOn_const.sub continuousOn_id) ?_
    intro τ hτ
    exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hdiff : ∀ τ z, τ ∈ Icc 0 (b - s) → z ∈ Icc 0 (b - s) →
      G z - G τ = Λ * ∫ r in b - z..b - τ, A r := by
    intro τ z hτ hz
    simp only [G, F]
    have hbz : b - z ∈ Icc s b := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hbt : b - τ ∈ Icc s b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ _ hbz hbt)
      (hint _ _ hbt ⟨hsb.le, le_rfl⟩)]
    ring
  have hslope : ∀ τ ∈ Ico 0 (b - s), ∀ r, Λ * G τ < r →
      ∃ᶠ z in 𝓝[>] τ, (z - τ)⁻¹ * (G z - G τ) < r := by
    intro τ hτ r hr
    apply Eventually.frequently
    set ε := (r - Λ * G τ) / (2 * (Λ + 1)) with hε
    have hεpos : 0 < ε := by apply div_pos <;> linarith
    have hτI : τ ∈ Icc 0 (b - s) := Ico_subset_Icc_self hτ
    obtain ⟨δ, hδ, hδG⟩ := Metric.continuousOn_iff.1 hGc τ hτI ε hεpos
    have hmem : Ioo τ (min (τ + δ) (b - s)) ∈ 𝓝[>] τ :=
      Ioo_mem_nhdsGT (lt_min (by linarith) hτ.2)
    filter_upwards [hmem] with z hz
    have hzτ : 0 < z - τ := by linarith [hz.1]
    have hzI : z ∈ Icc 0 (b - s) :=
      ⟨by linarith [hτ.1, hz.1], (hz.2.trans_le (min_le_right _ _)).le⟩
    have hbz : b - z ∈ Icc s b := ⟨by linarith [hzI.2], by linarith [hzI.1]⟩
    have hbt : b - τ ∈ Icc s b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hbound : ∀ y ∈ Icc (b - z) (b - τ), A y ≤ G τ + ε := by
      intro y hy
      have hyI : y ∈ Icc s b := ⟨by linarith [hy.1, hbz.1], by linarith [hy.2, hbt.2]⟩
      have hw : b - y ∈ Icc 0 (b - s) := ⟨by linarith [hyI.2], by linarith [hyI.1]⟩
      have hd : dist (b - y) τ < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;>
          linarith [hy.1, hy.2, hz.2.trans_le (min_le_left _ _)]
      have := hδG (b - y) hw hd
      rw [Real.dist_eq, abs_lt] at this
      have hGy : G (b - y) = F y := by simp [G]
      linarith [hAF y hyI]
    have hI : (∫ r in b - z..b - τ, A r) ≤ (z - τ) * (G τ + ε) := by
      have := intervalIntegral.integral_mono_on (by linarith) (hint _ _ hbz hbt)
        intervalIntegrable_const hbound
      simp only [intervalIntegral.integral_const, smul_eq_mul,
        show b - τ - (b - z) = z - τ by ring] at this
      exact this
    rw [hdiff τ z hτI hzI, inv_mul_lt_iff₀ hzτ]
    have hΛε : Λ * ε < r - Λ * G τ := by
      have h2 : Λ * ε = (r - Λ * G τ) * (Λ / (2 * (Λ + 1))) := by rw [hε]; ring
      have h3 : Λ / (2 * (Λ + 1)) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      rw [h2]; nlinarith
    calc Λ * ∫ r in b - z..b - τ, A r ≤ Λ * ((z - τ) * (G τ + ε)) :=
          mul_le_mul_of_nonneg_left hI hΛ
      _ = (z - τ) * (Λ * G τ + Λ * ε) := by ring
      _ < (z - τ) * r := mul_lt_mul_of_pos_left (by linarith) hzτ
  have hG0 : G 0 ≤ A b := by simp [G, F]
  have := le_gronwallBound_of_liminf_deriv_right_le hGc hslope hG0
    (fun x _ => le_of_eq (add_zero _).symm) (b - s) ⟨by linarith, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at this
  have hGs : G (b - s) = A b + Λ * ∫ r in s..b, A r := by simp [G, F]
  rw [hGs] at this
  linarith [this]

/-- **Jump Grönwall inequality.** Let `Λ ≥ 0`, `s < b`, and let `A` be integrable on `[s, b]`.
Suppose `T ≥ 0` on `[s, b)` and, for every `t ∈ [s, b)`,
`A(t) + T(t) ≤ A(b) + Λ ∫_t^b A(r) dr`. Then `A(s) + T(s) ≤ e^{Λ(b-s)} A(b)`.

Here `A` is the mass ratio and `T(t)` the tilt integral `T(t, b)` with the outer radius `b`
fixed. No sign or continuity of `A` is assumed. The sign `T ≥ 0` turns the hypothesis into
`A ≤ F` for `F(t) = A(b) + Λ ∫_t^b A`, so `continuousBound_le_exp` gives `F(s) ≤ e^{Λ(b-s)} A(b)`;
the hypothesis at `t = s` then keeps the tilt term. -/
theorem jump_gronwall {A T : ℝ → ℝ} {Λ s b : ℝ} (hΛ : 0 ≤ Λ) (hsb : s < b)
    (hA : IntervalIntegrable A MeasureTheory.volume s b) (hT : ∀ t ∈ Set.Ico s b, 0 ≤ T t)
    (hineq : ∀ t ∈ Set.Ico s b, A t + T t ≤ A b + Λ * ∫ r in t..b, A r) :
    A s + T s ≤ Real.exp (Λ * (b - s)) * A b := by
  have hF := continuousBound_le_exp hΛ hsb hA fun t ht => by linarith [hT t ht, hineq t ht]
  linarith [hineq s ⟨le_rfl, hsb⟩]

/-- **Increment of the corrected ratio.** Assume the integral inequality (∗) for
`0 < t < b ≤ R`, with `Λ ≥ 0`, `T(t, b) ≥ 0` and `A` integrable on each `[s, b] ⊆ (0, R]`.
Then for `0 < s < b ≤ R` the corrected ratio `e^{Λ t} A(t)` increases from `s` to `b` by at
least `e^{Λ s} T(s, b)`.

Proof: apply `jump_gronwall` with the outer radius `b` fixed and tilt `t ↦ T(t, b)`, then
multiply by `e^{Λ s} > 0`. -/
theorem corrected_ratio_increment {A : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {Λ R : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ s b, 0 < s → s < b → b ≤ R → IntervalIntegrable A MeasureTheory.volume s b)
    (hT : ∀ t b, 0 < t → t < b → b ≤ R → 0 ≤ T t b)
    (hineq : ∀ t b, 0 < t → t < b → b ≤ R → A t + T t b ≤ A b + Λ * ∫ r in t..b, A r) :
    ∀ s b, 0 < s → s < b → b ≤ R →
      Real.exp (Λ * s) * T s b ≤ Real.exp (Λ * b) * A b - Real.exp (Λ * s) * A s := by
  intro s b hs hsb hbR
  have h := jump_gronwall (T := fun t => T t b) hΛ hsb (hA s b hs hsb hbR)
    (fun t ht => hT t b (hs.trans_le ht.1) ht.2 hbR)
    (fun t ht => hineq t b (hs.trans_le ht.1) ht.2 hbR)
  have hexp : Real.exp (Λ * s) * Real.exp (Λ * (b - s)) = Real.exp (Λ * b) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (Λ * s)
  have := mul_le_mul_of_nonneg_left h hpos.le
  rw [← mul_assoc, hexp] at this
  linarith

/-- **Monotonicity of the corrected ratio.** Under the hypotheses of
`corrected_ratio_increment`, the corrected ratio `t ↦ e^{Λ t} A(t)` is nondecreasing on
`(0, R]`. The tilt sign `T ≥ 0` is what makes the increment nonnegative. -/
theorem corrected_ratio_monotoneOn {A : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {Λ R : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ s b, 0 < s → s < b → b ≤ R → IntervalIntegrable A MeasureTheory.volume s b)
    (hT : ∀ t b, 0 < t → t < b → b ≤ R → 0 ≤ T t b)
    (hineq : ∀ t b, 0 < t → t < b → b ≤ R → A t + T t b ≤ A b + Λ * ∫ r in t..b, A r) :
    MonotoneOn (fun t => Real.exp (Λ * t) * A t) (Set.Ioc 0 R) := by
  intro s hs b hb hsb
  rcases eq_or_lt_of_le hsb with h | h
  · rw [h]
  · have h1 := corrected_ratio_increment hΛ hA hT hineq s b hs.1 h hb.2
    have h2 := mul_nonneg (Real.exp_pos (Λ * s)).le (hT s b hs.1 h hb.2)
    simp only
    linarith

/-- **The ratio has a limit at radius zero.** Under the hypotheses of
`corrected_ratio_increment`, with `R > 0` and `A ≥ 0` on `(0, R]` (a mass ratio is
nonnegative), the ratio `A(t)` has a finite limit `L ≥ 0` as `t → 0⁺`.

The corrected ratio `e^{Λ t} A(t)` is nondecreasing (`corrected_ratio_monotoneOn`) and
nonnegative on `(0, R)`, so it tends to its infimum `L ≥ 0`; and `A(t) = e^{-Λ t} · e^{Λ t} A(t)`
with `e^{-Λ t} → 1`. -/
theorem ratio_limit_exists {A : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 < R)
    (hA0 : ∀ t ∈ Set.Ioc 0 R, 0 ≤ A t)
    (hA : ∀ s b, 0 < s → s < b → b ≤ R → IntervalIntegrable A MeasureTheory.volume s b)
    (hT : ∀ t b, 0 < t → t < b → b ≤ R → 0 ≤ T t b)
    (hineq : ∀ t b, 0 < t → t < b → b ≤ R → A t + T t b ≤ A b + Λ * ∫ r in t..b, A r) :
    ∃ L, 0 ≤ L ∧ Filter.Tendsto A (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  set g : ℝ → ℝ := fun t => Real.exp (Λ * t) * A t with hg
  have hmono : MonotoneOn g (Ioo 0 R) :=
    (corrected_ratio_monotoneOn hΛ hA hT hineq).mono Ioo_subset_Ioc_self
  have hg0 : ∀ t ∈ Ioo 0 R, 0 ≤ g t := fun t ht =>
    mul_nonneg (Real.exp_pos _).le (hA0 t (Ioo_subset_Ioc_self ht))
  have hbdd : BddBelow (g '' Ioo 0 R) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩; exact hg0 t ht⟩
  have hlim := hmono.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hR) hbdd
  refine ⟨sInf (g '' Ioo 0 R), Real.sInf_nonneg (by rintro _ ⟨t, ht, rfl⟩; exact hg0 t ht), ?_⟩
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(Λ * t))) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun t : ℝ => Real.exp (-(Λ * t)) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have := hexp.mul hlim
  rw [one_mul] at this
  refine this.congr' (Eventually.of_forall fun t => ?_)
  simp only [g]
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The mass ratio `A(t) = length(C ∩ B_t(0)) / t` of the unit circle `C` in the plane, centred
at the origin: it is `0` for `t < 1` and `2π/t` for `t ≥ 1` (the whole circle lies in the
closed ball of radius `t ≥ 1`). Here `m = 1`. The formula is taken from the page; it is not
derived from arclength measure in Lean. -/
noncomputable def circleRatio (t : ℝ) : ℝ := if t < 1 then 0 else 2 * Real.pi / t

/-- Below radius one the ball misses the circle, so the ratio is `0`. -/
lemma circleRatio_of_lt {t : ℝ} (ht : t < 1) : circleRatio t = 0 := ite_eq_left ht

/-- From radius one on, the ball contains the whole circle, so the ratio is `2π/t`. -/
lemma circleRatio_of_le {t : ℝ} (ht : 1 ≤ t) : circleRatio t = 2 * Real.pi / t :=
  ite_eq_right (not_lt.2 ht)

/-- The circle's mass ratio is nonnegative. -/
lemma circleRatio_nonneg (t : ℝ) : 0 ≤ circleRatio t := by
  unfold circleRatio; split_ifs with h
  · exact le_rfl
  · exact div_nonneg (by positivity) (by linarith [not_lt.1 h])

/-- **The circle's corrected ratio is nondecreasing.** With `Λ = 1` (the curvature of the
unit circle), `t ↦ e^t A(t)` is nondecreasing on `(0, ∞)`, despite the upward jump of `A` at
`t = 1`. For `1 ≤ s ≤ t` this is `e^s t ≤ e^t s`, which follows from
`e^{t-s} ≥ 1 + (t - s)` and `(t - s)(s - 1) ≥ 0`. -/
theorem circle_corrected_monotoneOn :
    MonotoneOn (fun t => Real.exp t * circleRatio t) (Set.Ioi 0) := by
  intro s _ t _ hst
  simp only
  by_cases hs : s < 1
  · rw [circleRatio_of_lt hs, mul_zero]
    exact mul_nonneg (Real.exp_pos t).le (circleRatio_nonneg t)
  · have hs1 : 1 ≤ s := not_lt.1 hs
    have ht1 : 1 ≤ t := hs1.trans hst
    rw [circleRatio_of_le hs1, circleRatio_of_le ht1]
    have hspos : 0 < s := by linarith
    have htpos : 0 < t := by linarith
    have he : Real.exp t = Real.exp s * Real.exp (t - s) := by
      rw [← Real.exp_add]; ring_nf
    have h1 := Real.add_one_le_exp (t - s)
    have hes := Real.exp_pos s
    have key : Real.exp s * t ≤ Real.exp t * s := by
      rw [he]
      have : t ≤ (t - s + 1) * s := by nlinarith
      calc Real.exp s * t ≤ Real.exp s * ((t - s + 1) * s) :=
            mul_le_mul_of_nonneg_left this hes.le
        _ ≤ Real.exp s * (Real.exp (t - s) * s) := by gcongr
        _ = Real.exp s * Real.exp (t - s) * s := by ring
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hspos htpos]
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith

/-- **The jump identity on the circle, arithmetic part.** For `0 < s < 1 ≤ b`,
`A(b) - A(s) = 2π - 2π(1 - 1/b)`, and both equal `2π/b`. The page reads `2π` as the tilt
integral `T(s, b)` and `2π(1 - 1/b)` as the radial first-variation term. Neither is computed
here; this checks only the arithmetic on `circleRatio`. -/
theorem circle_jump_identity :
    ∀ s b : ℝ, 0 < s → s < 1 → 1 ≤ b →
      circleRatio b - circleRatio s = 2 * Real.pi - 2 * Real.pi * (1 - 1 / b) ∧
        circleRatio b - circleRatio s = 2 * Real.pi / b := by
  intro s b _ hs hb
  rw [circleRatio_of_lt hs, circleRatio_of_le hb]
  constructor <;> ring

/-- The circle's mass ratio is bounded by `2π` and measurable, hence interval integrable on
every interval. -/
lemma circleRatio_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable circleRatio MeasureTheory.volume a b := by
  have hmeas : Measurable circleRatio :=
    Measurable.ite measurableSet_Iio measurable_const (measurable_const.div measurable_id)
  refine (intervalIntegrable_const (c := 2 * Real.pi)).mono_fun
    hmeas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hpi : 0 < 2 * Real.pi := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg (circleRatio_nonneg t), abs_of_pos hpi]
  unfold circleRatio; split_ifs with h
  · exact hpi.le
  · exact div_le_self hpi.le (not_lt.1 h)

/-- **The continuous bound on the circle.** With `Λ = 1`, the bound
`F(t) = A(b) + ∫_t^b A` satisfies, for `1 ≤ b` and `0 < t ≤ b`,
`A(b) + ∫_t^b A(r) dr = 2π (1/b + log (b / max(t, 1)))`. The page takes `b = 2.5`; here any
`b ≥ 1`. The integrand vanishes below
radius one and equals `2π/r` above it. -/
theorem circle_continuous_bound :
    ∀ b t : ℝ, 1 ≤ b → 0 < t → t ≤ b →
      circleRatio b + ∫ r in t..b, circleRatio r =
        2 * Real.pi * (1 / b + Real.log (b / max t 1)) := by
  intro b t hb ht htb
  set m := max t 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hmb : m ≤ b := max_le htb hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (circleRatio_intervalIntegrable t m)
    (circleRatio_intervalIntegrable m b)]
  have hlow : (∫ r in t..m, circleRatio r) = 0 := by
    rcases le_or_gt 1 t with h | h
    · rw [hm, max_eq_left h, intervalIntegral.integral_same]
    · rw [hm, max_eq_right h.le]
      apply le_antisymm
      · have := intervalIntegral.integral_mono_on_of_le_Ioo h.le
          (circleRatio_intervalIntegrable t 1) (intervalIntegrable_const (c := (0 : ℝ)))
          (fun x hx => (circleRatio_of_lt hx.2).le)
        simpa using this
      · exact intervalIntegral.integral_nonneg h.le fun x _ => circleRatio_nonneg x
  have hhigh : (∫ r in m..b, circleRatio r) = 2 * Real.pi * Real.log (b / m) := by
    have hmpos : 0 < m := by linarith
    rw [intervalIntegral.integral_congr (g := fun r => 2 * Real.pi * r⁻¹)]
    · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hmpos (by linarith)]
    · intro x hx
      rw [uIcc_of_le hmb] at hx
      simp only [circleRatio_of_le (hm1.trans hx.1), div_eq_mul_inv]
  rw [hlow, hhigh, circleRatio_of_le hb]
  ring

end RicciFlow.Geometry.GMT.CorrectedRatio
