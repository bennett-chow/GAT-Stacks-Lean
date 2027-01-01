/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Two movable ramps: from continuous tests to sublevel limits

Let `ν_T` be finite measures on `ℝ` whose integrals over `[0,1]` of every continuous test
converge to `L ∫₀¹ φ`. The test `x⁻¹ 1_[a,1]` jumps at `a > 0`. It lies between the
continuous ramps

* `up x = clamp((x - (a - ε))/ε) / x`, which rises on `[a - ε, a]`, and
* `lo x = clamp((x - a)/ε) / x`, which rises on `[a, a + ε]`.

Both vanish near zero. (The code divides by `max x (a - ε)`; where a ramp is nonzero this
equals `x`.) Positivity of `ν_T` gives `∫ lo dν_T ≤ ∫_s x⁻¹ dν_T ≤ ∫ up dν_T` for every set
`s` between `(a,1]` and `[a,1]`, so the strict and closed sublevels are both covered, even
if `ν_T` has an atom at `a`. Against `dx` the two ramps differ in integral by at most
`ε/(a-ε)`, and they bracket `∫_a^1 dx/x = log(1/a)`. Pass to the limit in `T` for fixed `ε`,
then let `ε → 0`.

In the volume dichotomy, `ν_T` is the pushforward of `T⁻¹ H dμ` by `x = e^{-f/T}` and
`a = e⁻¹`. Then `∫_{[a,1]} x⁻¹ dν_T = T⁻¹ ∫_{f ≤ T} H`, and the limit is `L`.
-/

namespace RicciFlow.Geometry.QuadraticDensity

open MeasureTheory Filter Set
open scoped Topology

/-- The clamped linear ramp rising from `0` at `c` to `1` at `c + ε`. -/
noncomputable def ramp (c ε x : ℝ) : ℝ := min 1 (max 0 ((x - c) / ε))

lemma ramp_nonneg (c ε x : ℝ) : 0 ≤ ramp c ε x := le_min zero_le_one (le_max_left _ _)

lemma ramp_le_one (c ε x : ℝ) : ramp c ε x ≤ 1 := min_le_left _ _

lemma ramp_eq_zero {c ε x : ℝ} (hε : 0 < ε) (hx : x ≤ c) : ramp c ε x = 0 := by
  have : (x - c) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  simp [ramp, max_eq_left this]

lemma ramp_eq_one {c ε x : ℝ} (hε : 0 < ε) (hx : c + ε ≤ x) : ramp c ε x = 1 := by
  have : 1 ≤ (x - c) / ε := by rw [le_div_iff₀ hε]; linarith
  simp [ramp, max_eq_right (by linarith : (0:ℝ) ≤ (x - c) / ε), this]

lemma continuous_ramp (c ε : ℝ) : Continuous (ramp c ε) := by
  unfold ramp; fun_prop

/-- Shifting a ramp by its width. -/
lemma ramp_shift (c ε x : ℝ) : ramp (c - ε) ε x = ramp c ε (x + ε) := by
  simp only [ramp]; ring_nf

/-- A ramp test divided by `x`, with the denominator kept away from zero. -/
noncomputable def rampTest (a ε c x : ℝ) : ℝ := ramp c ε x / max x (a - ε)

lemma continuous_rampTest {a ε : ℝ} (h : ε < a) (c : ℝ) : Continuous (rampTest a ε c) :=
  (continuous_ramp c ε).div (continuous_id.max continuous_const)
    fun x => (lt_of_lt_of_le (sub_pos.2 h) (le_max_right x _)).ne'

lemma rampTest_nonneg {a ε : ℝ} (h : ε < a) (c x : ℝ) : 0 ≤ rampTest a ε c x :=
  div_nonneg (ramp_nonneg _ _ _) ((sub_pos.2 h).le.trans (le_max_right _ _))

section Pointwise

variable {a ε : ℝ}

lemma max_eq_self_of_ge (hε : 0 < ε) {x : ℝ} (hx : a ≤ x) : max x (a - ε) = x :=
  max_eq_left (by linarith)

/-- The upper ramp equals `x⁻¹` from `a` on. -/
lemma up_eq_inv (hε : 0 < ε) {x : ℝ} (hx : a ≤ x) : rampTest a ε (a - ε) x = x⁻¹ := by
  rw [rampTest, ramp_eq_one hε (by linarith), max_eq_self_of_ge hε hx, one_div]

/-- The lower ramp vanishes up to `a`. -/
lemma lo_eq_zero (hε : 0 < ε) {x : ℝ} (hx : x ≤ a) : rampTest a ε a x = 0 := by
  rw [rampTest, ramp_eq_zero hε hx, zero_div]

/-- The lower ramp is at most `x⁻¹` from `a` on. -/
lemma lo_le_inv (hε : 0 < ε) (ha : 0 < a) {x : ℝ} (hx : a ≤ x) :
    rampTest a ε a x ≤ x⁻¹ := by
  rw [rampTest, max_eq_self_of_ge hε hx, ← one_div]
  exact div_le_div_of_nonneg_right (ramp_le_one _ _ _) (by linarith)

lemma ramp_anti (hε : 0 < ε) (x : ℝ) : ramp a ε x ≤ ramp (a - ε) ε x := by
  unfold ramp
  gcongr
  linarith

/-- Where the two ramps disagree, their difference is at most `(a - ε)⁻¹` times the
difference of the clamped numerators. -/
lemma up_sub_lo_le (hε : 0 < ε) (h : ε < a) (x : ℝ) :
    rampTest a ε (a - ε) x - rampTest a ε a x ≤
      (a - ε)⁻¹ * (ramp (a - ε) ε x - ramp a ε x) := by
  have hm : 0 < a - ε := sub_pos.2 h
  have hd : a - ε ≤ max x (a - ε) := le_max_right _ _
  rw [rampTest, rampTest, ← sub_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (sub_nonneg.2 (ramp_anti hε x)) hm hd

end Pointwise

section Lebesgue

variable {a ε : ℝ}

/-- Against `dx`, the shifted ramp gains at most `ε`. -/
lemma integral_ramp_shift_le (hε : 0 < ε) (c : ℝ) :
    (∫ x in (0:ℝ)..1, ramp (c - ε) ε x) - ∫ x in (0:ℝ)..1, ramp c ε x ≤ ε := by
  have hc := continuous_ramp c ε
  have hi : ∀ u v : ℝ, IntervalIntegrable (ramp c ε) volume u v :=
    fun u v => hc.intervalIntegrable u v
  have hshift : (∫ x in (0:ℝ)..1, ramp (c - ε) ε x) = ∫ x in ε..1 + ε, ramp c ε x := by
    simp_rw [ramp_shift]
    rw [intervalIntegral.integral_comp_add_right (ramp c ε) ε, zero_add]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 ε) (hi ε (1 + ε))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 (1 + ε))
  have h3 : (∫ x in (1:ℝ)..1 + ε, ramp c ε x) ≤ ∫ x in (1:ℝ)..1 + ε, (1:ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const
      fun x _ => ramp_le_one _ _ _
  have h4 : 0 ≤ ∫ x in (0:ℝ)..ε, ramp c ε x :=
    intervalIntegral.integral_nonneg hε.le fun x _ => ramp_nonneg _ _ _
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h3
  rw [hshift]
  linarith

/-- The two ramps differ in `dx`-integral by at most `ε / (a - ε)`. -/
lemma integral_up_sub_lo_le (hε : 0 < ε) (h : ε < a) :
    (∫ x in (0:ℝ)..1, rampTest a ε (a - ε) x) - ∫ x in (0:ℝ)..1, rampTest a ε a x ≤
      ε / (a - ε) := by
  have hm : 0 < a - ε := sub_pos.2 h
  rw [← intervalIntegral.integral_sub ((continuous_rampTest h _).intervalIntegrable _ _)
    ((continuous_rampTest h _).intervalIntegrable _ _)]
  calc _ ≤ ∫ x in (0:ℝ)..1, (a - ε)⁻¹ * (ramp (a - ε) ε x - ramp a ε x) :=
        intervalIntegral.integral_mono_on zero_le_one
          (((continuous_rampTest h _).sub (continuous_rampTest h _)).intervalIntegrable _ _)
          ((continuous_const.mul ((continuous_ramp _ _).sub (continuous_ramp _ _))
            ).intervalIntegrable _ _)
          fun x _ => up_sub_lo_le hε h x
    _ = (a - ε)⁻¹ * ((∫ x in (0:ℝ)..1, ramp (a - ε) ε x) - ∫ x in (0:ℝ)..1, ramp a ε x) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          ((continuous_ramp _ _).intervalIntegrable _ _)
          ((continuous_ramp _ _).intervalIntegrable _ _)]
    _ ≤ (a - ε)⁻¹ * ε := by
        gcongr
        exact integral_ramp_shift_le hε a
    _ = ε / (a - ε) := by rw [inv_mul_eq_div]

lemma integral_inv_a (ha : 0 < a) :
    (∫ x in a..1, x⁻¹) = Real.log a⁻¹ := by
  rw [integral_inv_of_pos ha one_pos, one_div]

/-- The lower ramp's `dx`-integral is at most `log (1/a)`. -/
lemma integral_lo_le (hε : 0 < ε) (h : ε < a) (ha1 : a ≤ 1) :
    (∫ x in (0:ℝ)..1, rampTest a ε a x) ≤ Real.log a⁻¹ := by
  have ha : 0 < a := hε.trans h
  have hc := continuous_rampTest h a
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a 1)]
  have h0 : (∫ x in (0:ℝ)..a, rampTest a ε a x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [uIcc_of_le ha.le] at hx
    exact lo_eq_zero hε hx.2
  have h1 : (∫ x in a..1, rampTest a ε a x) ≤ ∫ x in a..1, x⁻¹ :=
    intervalIntegral.integral_mono_on ha1 (hc.intervalIntegrable _ _)
      (intervalIntegral.intervalIntegrable_inv (fun x hx => by
        rw [uIcc_of_le ha1] at hx; exact (ha.trans_le hx.1).ne') continuousOn_id)
      fun x hx => lo_le_inv hε ha hx.1
  rw [h0, zero_add, ← integral_inv_a ha]
  exact h1

/-- The upper ramp's `dx`-integral is at least `log (1/a)`. -/
lemma le_integral_up (hε : 0 < ε) (h : ε < a) (ha1 : a ≤ 1) :
    Real.log a⁻¹ ≤ ∫ x in (0:ℝ)..1, rampTest a ε (a - ε) x := by
  have ha : 0 < a := hε.trans h
  have hc := continuous_rampTest h (a - ε)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a 1)]
  have h0 : 0 ≤ ∫ x in (0:ℝ)..a, rampTest a ε (a - ε) x :=
    intervalIntegral.integral_nonneg ha.le fun x _ => rampTest_nonneg h _ _
  have h1 : (∫ x in a..1, rampTest a ε (a - ε) x) = ∫ x in a..1, x⁻¹ := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ha1] at hx
    exact up_eq_inv hε hx.1
  rw [h1, integral_inv_a ha]
  linarith

end Lebesgue

section Measure

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a ε : ℝ} {s : Set ℝ}

/-- Positivity of the measure traps the sublevel integral between the two ramp tests. -/
lemma ramp_sandwich (hε : 0 < ε) (h : ε < a) (hs : MeasurableSet s)
    (hs1 : Ioc a 1 ⊆ s) (hs2 : s ⊆ Icc a 1) :
    (∫ x in Icc (0:ℝ) 1, rampTest a ε a x ∂μ) ≤ ∫ x in s, x⁻¹ ∂μ ∧
      ∫ x in s, x⁻¹ ∂μ ≤ ∫ x in Icc (0:ℝ) 1, rampTest a ε (a - ε) x ∂μ := by
  have ha : 0 < a := hε.trans h
  have hsI : s ⊆ Icc (0:ℝ) 1 := hs2.trans (Icc_subset_Icc_left ha.le)
  have hup : IntegrableOn (rampTest a ε (a - ε)) (Icc (0:ℝ) 1) μ :=
    (continuous_rampTest h _).integrableOn_Icc
  have hlo : IntegrableOn (rampTest a ε a) (Icc (0:ℝ) 1) μ :=
    (continuous_rampTest h _).integrableOn_Icc
  have heq : EqOn (rampTest a ε (a - ε)) (fun x => x⁻¹) s :=
    fun x hx => up_eq_inv hε (hs2 hx).1
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) s μ := (hup.mono_set hsI).congr_fun heq hs
  have hsup : (∫ x in s, x⁻¹ ∂μ) = ∫ x in s, rampTest a ε (a - ε) x ∂μ :=
    (setIntegral_congr_fun hs heq).symm
  constructor
  · have hind : (∫ x in Icc (0:ℝ) 1, rampTest a ε a x ∂μ) = ∫ x in s, rampTest a ε a x ∂μ := by
      rw [← inter_eq_right.2 hsI, ← setIntegral_indicator hs]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      by_cases hxs : x ∈ s
      · rw [indicator_of_mem hxs]
      · rw [indicator_of_notMem hxs]
        refine lo_eq_zero hε (not_lt.1 fun hax => hxs (hs1 ⟨hax, hx.2⟩))
    rw [hind]
    exact setIntegral_mono_on (hlo.mono_set hsI) hinv hs fun x hx =>
      lo_le_inv hε ha (hs2 hx).1
  · rw [hsup]
    exact setIntegral_mono_set hup
      (Eventually.of_forall fun x => rampTest_nonneg h _ x) (Eventually.of_forall hsI)

end Measure

/-- **Two movable ramps.** If the finite measures `ν T` converge on `[0,1]` to `L dx` against
every continuous test, then for `0 < a ≤ 1` and any measurable `s` between `(a,1]` and
`[a,1]`, `∫_s x⁻¹ dν_T → L log(1/a)`. With `ν_T` the pushforward of `T⁻¹ H dμ` by `e^{-f/T}`
and `a = e⁻¹`, this is `T⁻¹ ∫_{f ≤ T} H → L` and its strict version. -/
-- BEGIN READER sublevel_ramps
theorem sublevel_ramps {ν : ℝ → Measure ℝ} [∀ T, IsFiniteMeasure (ν T)]
    {L a : ℝ} {s : Set ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hs : MeasurableSet s)
    (hs1 : Ioc a 1 ⊆ s) (hs2 : s ⊆ Icc a 1)
    (hν : ∀ φ : ℝ → ℝ, Continuous φ →
      Tendsto (fun T => ∫ x in Icc (0 : ℝ) 1, φ x ∂ν T) atTop
        (𝓝 (L * ∫ x in (0 : ℝ)..1, φ x))) :
    Tendsto (fun T => ∫ x in s, x⁻¹ ∂ν T) atTop (𝓝 (L * Real.log a⁻¹)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  -- Choose the ramp width so that `|L| ε / (a - ε) < δ / 2`.
  set ε := min (a / 2) (δ * a / (4 * (|L| + 1))) with hεdef
  have hL : 0 < |L| + 1 := by positivity
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hεa2 : ε ≤ a / 2 := min_le_left _ _
  have hεδ : ε ≤ δ * a / (4 * (|L| + 1)) := min_le_right _ _
  have h : ε < a := by linarith
  have hgap : |L| * (ε / (a - ε)) < δ / 2 := by
    have hm : a / 2 ≤ a - ε := by linarith
    have h1 : ε / (a - ε) ≤ ε / (a / 2) := div_le_div_of_nonneg_left hε.le (by linarith) hm
    have h2 : ε / (a / 2) ≤ δ / (2 * (|L| + 1)) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have := mul_le_mul_of_nonneg_right hεδ (by positivity : (0:ℝ) ≤ 2 * (|L| + 1))
      calc ε * (2 * (|L| + 1)) ≤ δ * a / (4 * (|L| + 1)) * (2 * (|L| + 1)) := this
        _ = δ * (a / 2) := by field_simp; ring
    calc |L| * (ε / (a - ε)) ≤ |L| * (δ / (2 * (|L| + 1))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg L)
      _ < δ / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith [abs_nonneg L]
  -- The `dx`-integrals of the ramps bracket `log (1/a)` within the gap.
  set Jp := ∫ x in (0:ℝ)..1, rampTest a ε (a - ε) x
  set Jm := ∫ x in (0:ℝ)..1, rampTest a ε a x
  have hJm := integral_lo_le hε h ha1
  have hJp := le_integral_up hε h ha1
  have hJ := integral_up_sub_lo_le hε h
  have hp : |L * Jp - L * Real.log a⁻¹| ≤ |L| * (ε / (a - ε)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (a := Jp - Real.log a⁻¹) (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg L)
  have hm : |L * Jm - L * Real.log a⁻¹| ≤ |L| * (ε / (a - ε)) := by
    rw [← mul_sub, abs_mul, abs_of_nonpos (a := Jm - Real.log a⁻¹) (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg L)
  -- Pass to the limit in `T` for this fixed width.
  have hup := Metric.tendsto_nhds.1 (hν _ (continuous_rampTest h (a - ε))) (δ / 2) (by linarith)
  have hlo := Metric.tendsto_nhds.1 (hν _ (continuous_rampTest h a)) (δ / 2) (by linarith)
  filter_upwards [hup, hlo] with T hTu hTl
  obtain ⟨h1, h2⟩ := ramp_sandwich (μ := ν T) hε h hs hs1 hs2
  rw [Real.dist_eq] at hTu hTl ⊢
  rw [abs_lt] at hTu hTl ⊢
  rw [abs_le] at hp hm
  constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]
-- END READER sublevel_ramps

end RicciFlow.Geometry.QuadraticDensity
