/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Consequences of volume-ratio monotonicity

Source: Differential Geometry Stacks, *Bishop–Gromov volume comparison*,
`threetheorems/geometric-analysis/harmonic-functions/volume.html#shift`,
"Does a complete noncompact example have infinite volume?".

Let `X` be a (pseudo)metric space with a measure `μ`, and write
`V_x(r) = μ(B(x, r))` for the volume of the open ball of radius `r` about `x`.
Assume every ball has finite volume and that, for a fixed `n : ℕ`,
the volume ratio is nonincreasing in the radius:
`V_x(R) / Rⁿ ≤ V_x(r) / rⁿ` whenever `0 < r ≤ R`.
On a complete Riemannian `n`-manifold with `Ric ≥ 0` this is the Bishop–Gromov
inequality; here it is an explicit hypothesis, so the results below apply to
every space where it has been proved.
Volumes are the real numbers `(μ (Metric.ball x r)).toReal`; the finiteness
hypothesis makes this the actual volume.

From this hypothesis alone we prove:

* (a) `volume_ball_ge_of_mem_ball`: if `x ∈ B(p, R)` and `0 < r ≤ 2R`, then
  `V_x(r) ≥ (r / 2R)ⁿ V_p(R)`. The ball `B(p, R)` lies in `B(x, 2R)`.
* (b) `volume_ball_two_mul_le`: volume doubling, `V_x(2r) ≤ 2ⁿ V_x(r)`.
* (c) `volume_ball_one_le`: if `d(p, q) = R > 1`, then
  `V_p(1) ≤ (2n / (R + 1)) V_p(2R + 1)`. The unit ball about `p` lies in the
  annulus `B(q, R + 1) \ B(q, R - 1)`, whose volume is at most a fraction
  `1 - ((R - 1)/(R + 1))ⁿ ≤ 2n/(R + 1)` of `V_q(R + 1)`, and
  `B(q, R + 1) ⊆ B(p, 2R + 1)`.
* (d) `measure_univ_eq_top`: if `X` is unbounded and `V_p(1) > 0`, then `X`
  has infinite total volume. In fact (c) gives the linear growth
  `V_p(2R + 1) ≥ (R + 1) V_p(1) / (2n)`.
-/

namespace RicciFlow.Geometry.Comparison.VolumeRatio

open MeasureTheory Metric

/-- The ratio hypothesis in multiplied form: if the volume ratio `V_x(ρ) / ρⁿ` is
nonincreasing in `ρ > 0`, then `(r / R)ⁿ V_x(R) ≤ V_x(r)` for `0 < r ≤ R`.
Only the ratio hypothesis at the pair `r ≤ R` is used. -/
theorem pow_div_mul_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (n : ℕ)
    (hratio : ∀ (x : X) (r R : ℝ), 0 < r → r ≤ R →
      (μ (ball x R)).toReal / R ^ n ≤ (μ (ball x r)).toReal / r ^ n)
    (x : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (r / R) ^ n * (μ (ball x R)).toReal ≤ (μ (ball x r)).toReal := by
  have hR : 0 < R := hr.trans_le hrR
  have hrn : 0 < r ^ n := pow_pos hr n
  calc (r / R) ^ n * (μ (ball x R)).toReal
      = r ^ n * ((μ (ball x R)).toReal / R ^ n) := by rw [div_pow]; ring
    _ ≤ r ^ n * ((μ (ball x r)).toReal / r ^ n) := 
          mul_le_mul_of_nonneg_left (hratio x r R hr hrR) hrn.le
    _ = (μ (ball x r)).toReal := by field_simp

/-- **Comparison of balls with different centres** (a). Let `V_x(r) = μ(B(x, r))`.
If every ball has finite volume and `V_x(ρ) / ρⁿ` is nonincreasing in `ρ > 0`, then
for `x ∈ B(p, R)` and `0 < r ≤ 2R`,
`(r / 2R)ⁿ V_p(R) ≤ V_x(r)`.
The triangle inequality gives `B(p, R) ⊆ B(x, 2R)`; finiteness of `V_x(2R)` turns
this inclusion into `V_p(R) ≤ V_x(2R)` for real volumes; the ratio hypothesis at
`r ≤ 2R` gives `(r / 2R)ⁿ V_x(2R) ≤ V_x(r)`. -/
theorem volume_ball_ge_of_mem_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (n : ℕ)
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ⊤)
    (hratio : ∀ (x : X) (r R : ℝ), 0 < r → r ≤ R →
      (μ (ball x R)).toReal / R ^ n ≤ (μ (ball x r)).toReal / r ^ n)
    {p x : X} {r R : ℝ} (hx : x ∈ ball p R) (hr : 0 < r) (hr2R : r ≤ 2 * R) :
    (r / (2 * R)) ^ n * (μ (ball p R)).toReal ≤ (μ (ball x r)).toReal := by
  have hxp : dist x p < R := hx
  have hR : 0 < R := by linarith
  have hsub : ball p R ⊆ ball x (2 * R) :=
    ball_subset_ball' (by rw [dist_comm]; linarith)
  have hle : (μ (ball p R)).toReal ≤ (μ (ball x (2 * R))).toReal :=
    ENNReal.toReal_mono (hfin x (2 * R)) (measure_mono hsub)
  calc (r / (2 * R)) ^ n * (μ (ball p R)).toReal
      ≤ (r / (2 * R)) ^ n * (μ (ball x (2 * R))).toReal :=
          mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ (μ (ball x r)).toReal := pow_div_mul_le μ n hratio x hr hr2R

/-- **Volume doubling** (b). Let `V_x(r) = μ(B(x, r))`. If `V_x(ρ) / ρⁿ` is
nonincreasing in `ρ > 0`, then `V_x(2r) ≤ 2ⁿ V_x(r)` for every real `r`.
For `r > 0` this is the ratio hypothesis at `r ≤ 2r`; for `r ≤ 0` the ball
`B(x, 2r)` is empty. -/
theorem volume_ball_two_mul_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (n : ℕ)
    (hratio : ∀ (x : X) (r R : ℝ), 0 < r → r ≤ R →
      (μ (ball x R)).toReal / R ^ n ≤ (μ (ball x r)).toReal / r ^ n)
    (x : X) (r : ℝ) :
    (μ (ball x (2 * r))).toReal ≤ 2 ^ n * (μ (ball x r)).toReal := by
  rcases lt_or_ge 0 r with hr | hr
  · have h := pow_div_mul_le μ n hratio x hr (by linarith : r ≤ 2 * r)
    have hhalf : r / (2 * r) = 1 / 2 := by field_simp
    rw [hhalf] at h
    calc (μ (ball x (2 * r))).toReal
        = 2 ^ n * ((1 / 2) ^ n * (μ (ball x (2 * r))).toReal) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ 2 ^ n * (μ (ball x r)).toReal := by gcongr
  · rw [ball_eq_empty.mpr (by linarith : 2 * r ≤ 0)]
    simp only [measure_empty, ENNReal.toReal_zero]
    positivity

/-- **The unit ball against a far ball** (c). Let `V_x(r) = μ(B(x, r))` on a space
with a Borel measure, finite on balls, whose volume ratio `V_x(ρ) / ρⁿ` is
nonincreasing in `ρ > 0`. If `d(p, q) = R > 1`, then
`V_p(1) ≤ (2n / (R + 1)) V_p(2R + 1)`.
By the triangle inequality `B(p, 1)` lies in `B(q, R + 1)` and misses `B(q, R - 1)`,
so (balls are measurable, and finite) `V_p(1) + V_q(R - 1) ≤ V_q(R + 1)`.
The ratio hypothesis at `q`, used at `0 < R - 1 ≤ R + 1` (this is where `R > 1`
enters), gives `V_q(R - 1) ≥ aⁿ V_q(R + 1)` with `a = (R - 1)/(R + 1)`, and
Bernoulli's inequality gives `1 - aⁿ ≤ n (1 - a) = 2n / (R + 1)`.
Finally `B(q, R + 1) ⊆ B(p, 2R + 1)`. -/
theorem volume_ball_one_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) (n : ℕ)
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ⊤)
    (hratio : ∀ (x : X) (r R : ℝ), 0 < r → r ≤ R →
      (μ (ball x R)).toReal / R ^ n ≤ (μ (ball x r)).toReal / r ^ n)
    {p q : X} {R : ℝ} (hpq : dist p q = R) (hR : 1 < R) :
    (μ (ball p 1)).toReal ≤ 2 * n / (R + 1) * (μ (ball p (2 * R + 1))).toReal := by
  -- The unit ball about `p` sits in the annulus about `q`.
  have hsub1 : ball p 1 ⊆ ball q (R + 1) := ball_subset_ball' (by rw [hpq]; linarith)
  have hsub2 : ball q (R - 1) ⊆ ball q (R + 1) := ball_subset_ball (by linarith)
  have hdisj : Disjoint (ball p 1) (ball q (R - 1)) := by
    rw [Set.disjoint_left]
    intro y hy hy'
    have h1 : dist y p < 1 := hy
    have h2 : dist y q < R - 1 := hy'
    have h3 := dist_triangle p y q
    rw [dist_comm p y] at h3
    linarith
  have hunion : μ (ball p 1) + μ (ball q (R - 1)) ≤ μ (ball q (R + 1)) := by
    rw [← measure_union hdisj measurableSet_ball]
    exact measure_mono (Set.union_subset hsub1 hsub2)
  have hreal : (μ (ball p 1)).toReal + (μ (ball q (R - 1))).toReal
      ≤ (μ (ball q (R + 1))).toReal := by
    rw [← ENNReal.toReal_add (hfin p 1) (hfin q (R - 1))]
    exact ENNReal.toReal_mono (hfin q (R + 1)) hunion
  -- The ratio hypothesis at `q` and Bernoulli's inequality.
  have hR1 : 0 < R + 1 := by linarith
  have hratio' := pow_div_mul_le μ n hratio q (by linarith : 0 < R - 1)
    (by linarith : R - 1 ≤ R + 1)
  have hbern : 1 - ((R - 1) / (R + 1)) ^ n ≤ 2 * n / (R + 1) := by
    have hneg : (-1 : ℝ) ≤ (R - 1) / (R + 1) := by
      rw [le_div_iff₀ hR1]; linarith
    have h := one_add_mul_sub_le_pow hneg n
    have ha : (R - 1) / (R + 1) - 1 = -(2 / (R + 1)) := by field_simp; ring
    rw [ha] at h
    have : (n : ℝ) * (2 / (R + 1)) = 2 * n / (R + 1) := by ring
    linarith
  -- The far ball sits in a larger ball about `p`.
  have hsub3 : ball q (R + 1) ⊆ ball p (2 * R + 1) :=
    ball_subset_ball' (by rw [dist_comm, hpq]; linarith)
  have hbig : (μ (ball q (R + 1))).toReal ≤ (μ (ball p (2 * R + 1))).toReal :=
    ENNReal.toReal_mono (hfin p (2 * R + 1)) (measure_mono hsub3)
  have hc : 0 ≤ (μ (ball q (R + 1))).toReal := ENNReal.toReal_nonneg
  have hcoef : 0 ≤ 2 * (n : ℝ) / (R + 1) := by positivity
  calc (μ (ball p 1)).toReal
      ≤ (μ (ball q (R + 1))).toReal - (μ (ball q (R - 1))).toReal := by linarith
    _ ≤ (μ (ball q (R + 1))).toReal
          - ((R - 1) / (R + 1)) ^ n * (μ (ball q (R + 1))).toReal := by linarith
    _ = (1 - ((R - 1) / (R + 1)) ^ n) * (μ (ball q (R + 1))).toReal := by ring
    _ ≤ 2 * n / (R + 1) * (μ (ball q (R + 1))).toReal :=
          mul_le_mul_of_nonneg_right hbern hc
    _ ≤ 2 * n / (R + 1) * (μ (ball p (2 * R + 1))).toReal := by gcongr

/-- **Unbounded spaces have infinite volume** (d). Let `V_x(r) = μ(B(x, r))` on a
space with a Borel measure, finite on balls, whose volume ratio `V_x(ρ) / ρⁿ` is
nonincreasing in `ρ > 0`. If `X` contains points arbitrarily far from `p` and
`V_p(1) > 0`, then `μ(X) = ∞`.
If `μ(X)` were finite, (c) at a point `q` with `d(p, q) = R > 1` would give
`(R + 1) V_p(1) ≤ 2n μ(X)`, which fails once `R` is large; here positivity of
`V_p(1)` is used, and finiteness of `V_p(1)` makes its real value positive. -/
theorem measure_univ_eq_top {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) (n : ℕ)
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ⊤)
    (hratio : ∀ (x : X) (r R : ℝ), 0 < r → r ≤ R →
      (μ (ball x R)).toReal / R ^ n ≤ (μ (ball x r)).toReal / r ^ n)
    (p : X) (hunb : ∀ R : ℝ, ∃ q : X, R < dist p q) (hpos : μ (ball p 1) ≠ 0) :
    μ Set.univ = ⊤ := by
  by_contra htop
  set M := (μ Set.univ).toReal with hM
  set a := (μ (ball p 1)).toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos hpos (hfin p 1)
  obtain ⟨q, hq⟩ := hunb (max 1 (2 * n * M / a))
  have hd1 : 1 < dist p q := (le_max_left _ _).trans_lt hq
  have hdM : 2 * n * M / a < dist p q := (le_max_right _ _).trans_lt hq
  have hc := volume_ball_one_le μ n hfin hratio rfl hd1
  have hle : (μ (ball p (2 * dist p q + 1))).toReal ≤ M :=
    ENNReal.toReal_mono htop (measure_mono (Set.subset_univ _))
  have hd0 : 0 < dist p q + 1 := by linarith
  have h1 : a ≤ 2 * n * M / (dist p q + 1) := by
    calc a ≤ 2 * n / (dist p q + 1) * (μ (ball p (2 * dist p q + 1))).toReal := hc
      _ ≤ 2 * n / (dist p q + 1) * M := by gcongr
      _ = 2 * n * M / (dist p q + 1) := by ring
  rw [le_div_iff₀ hd0] at h1
  rw [div_lt_iff₀ ha0] at hdM
  nlinarith

end RicciFlow.Geometry.Comparison.VolumeRatio
