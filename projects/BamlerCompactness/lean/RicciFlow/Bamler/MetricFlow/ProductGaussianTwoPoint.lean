/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianIsoperimetric

/-!
# Two-point mixtures of Gaussian profiles

Write `Φ` for Bamler's profile `gaussianProfile` (the CDF of `N(0, 2)`) and `K` for the inverse
profile on `(0, 1)`. For `1/2 ≤ p < 1` and reals `a, b` this file bounds the gap between the
two mixtures

`K (p Φ(a) + (1 - p) Φ(b))` and `K ((1 - p) Φ(a) + p Φ(b))`

by `(2p - 1) |a - b|` and by `K(p) - K(1 - p)` (`abs_twoPointMixture_sub_le`). These two bounds
give the Gaussian regularization law of the two-point metric flows used in
`ProductGaussianCounterexample.lean`. The calculus of `K` behind them (concavity of the
isoperimetric profile, convexity of `K'`, and the two quantile gap bounds) is in
`RicciFlow.Bamler.MetricFlow.GaussianIsoperimetric`.
-/

open Set Filter Topology

noncomputable section

namespace Bamler

/-! ### Two-point mixtures -/

/-- The profile preimage `K(p Φ(a) + (1 - p) Φ(b))` of a two-point mixture of profile values. -/
def twoPointMixture (p a b : ℝ) : ℝ :=
  gaussianQuantileReal (p * gaussianProfile a + (1 - p) * gaussianProfile b)

/-- A two-point mixture of profile values lies in the open unit interval. -/
theorem twoPointMixture_arg_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    p * gaussianProfile a + (1 - p) * gaussianProfile b ∈ Ioo (0 : ℝ) 1 := by
  have ha := gaussianProfile_mem_Ioo a
  have hb := gaussianProfile_mem_Ioo b
  constructor
  · rcases hp0.eq_or_lt with h | h
    · rw [← h]
      simpa using hb.1
    · nlinarith [mul_pos h ha.1, mul_nonneg (sub_nonneg.mpr hp1) hb.1.le]
  · rcases hp0.eq_or_lt with h | h
    · rw [← h]
      simpa using hb.2
    · nlinarith [mul_lt_mul_of_pos_left ha.2 h, mul_le_mul_of_nonneg_left hb.2.le
        (sub_nonneg.mpr hp1)]

/-- The profile of a two-point mixture is the mixture of the profile values. -/
theorem gaussianProfile_twoPointMixture {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    gaussianProfile (twoPointMixture p a b) =
      p * gaussianProfile a + (1 - p) * gaussianProfile b :=
  gaussianProfile_gaussianQuantileReal (twoPointMixture_arg_mem hp0 hp1 a b)

private theorem twoPointMixture_gap_of_le {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) {a b : ℝ}
    (hba : b ≤ a) :
    0 ≤ twoPointMixture p a b - twoPointMixture p b a ∧
      twoPointMixture p a b - twoPointMixture p b a ≤ (2 * p - 1) * (a - b) ∧
      twoPointMixture p a b - twoPointMixture p b a ≤
        gaussianQuantileReal p - gaussianQuantileReal (1 - p) := by
  set u := gaussianProfile a with hu
  set v := gaussianProfile b with hv
  have hv0 : 0 < v := (gaussianProfile_mem_Ioo b).1
  have hu1 : u < 1 := (gaussianProfile_mem_Ioo a).2
  have hvu : v ≤ u := strictMono_gaussianProfile.monotone hba
  have e1 : p * u + (1 - p) * v = (u + v) / 2 + (2 * p - 1) * ((u - v) / 2) := by ring
  have e2 : p * v + (1 - p) * u = (u + v) / 2 - (2 * p - 1) * ((u - v) / 2) := by ring
  have e3 : p * u + (1 - p) * v = v + p * (u - v) := by ring
  have e4 : p * v + (1 - p) * u = v + (1 - p) * (u - v) := by ring
  have mem (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : v + t * (u - v) ∈ Ioo (0 : ℝ) 1 := by
    have := mul_le_of_le_one_left (sub_nonneg.mpr hvu) ht1
    constructor <;> nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hvu)]
  unfold twoPointMixture
  rw [← hu, ← hv]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_nonneg, e3, e4]
    refine monotoneOn_gaussianQuantileReal (mem _ (by linarith) (by linarith))
      (mem _ (by linarith) (by linarith)) ?_
    nlinarith [mul_nonneg (show 0 ≤ 2 * p - 1 by linarith) (sub_nonneg.mpr hvu)]
  · rw [e1, e2]
    have h := quantile_central_gap_le hv0 hvu hu1 (l := 2 * p - 1) (by linarith) (by linarith)
    rwa [hu, hv, gaussianQuantileReal_gaussianProfile, gaussianQuantileReal_gaussianProfile]
      at h
  · rw [e3, e4]
    exact quantile_mixture_gap_le hv0 hvu hu1 hp hp1

/-- **The two-point gap bounds.** For `1/2 ≤ p < 1` and reals `a, b`, the two mixtures
`K(p Φ(a) + (1 - p) Φ(b))` and `K((1 - p) Φ(a) + p Φ(b))` differ by at most `(2p - 1)|a - b|`
and by at most `K(p) - K(1 - p)`. -/
theorem abs_twoPointMixture_sub_le {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) (a b : ℝ) :
    |twoPointMixture p a b - twoPointMixture p b a| ≤ (2 * p - 1) * |a - b| ∧
      |twoPointMixture p a b - twoPointMixture p b a| ≤
        gaussianQuantileReal p - gaussianQuantileReal (1 - p) := by
  rcases le_total b a with hba | hab
  · obtain ⟨h0, h1, h2⟩ := twoPointMixture_gap_of_le hp hp1 hba
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact ⟨h1, h2⟩
  · obtain ⟨h0, h1, h2⟩ := twoPointMixture_gap_of_le hp hp1 hab
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact ⟨h1, h2⟩

end Bamler
