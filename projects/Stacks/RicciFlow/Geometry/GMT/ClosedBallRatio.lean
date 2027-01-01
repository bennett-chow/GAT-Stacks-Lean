/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Closed balls in the differentiation theorem

Source: "Correcting the area ratio", section "Why can we use closed balls in the differentiation
theorem?", <https://ricciflow.org/threetheorems/geometric-measure-theory/curved-balls.html>.

Let `μ` and `β` be measures on a metric space `X`, and fix a point `p`. Write `O_t` for the open
ball and `B_s` for the closed ball of radius `t`, resp. `s`, about `p`. The differentiation
theorem for measures is usually stated with open balls: the ratio `β(O_t) / μ(O_t)` tends to a
limit `h` as `t ↓ 0`. This file shows that closed balls give the same limit.

* `closedBall_ratio_bounds`: suppose `μ(O_R)` and `β(O_R)` are finite and, for every
  `0 < t < R`,
  `(h - ε) μ(O_t) ≤ β(O_t) ≤ (h + ε) μ(O_t)`.
  Then the same two inequalities hold for every closed ball `B_s` with `0 < s < R`.
  Proof: as `t` decreases to `s`, the open balls `O_t` decrease to `B_s = ⋂_{t > s} O_t`.
  They lie in `O_R`, which has finite measure, so continuity of measure from above gives
  `μ(O_t) → μ(B_s)` and `β(O_t) → β(B_s)`. Non-strict inequalities pass to the limit.
* `tendsto_closedBall_ratio`: if `μ` and `β` are finite on some ball `O_{r₀}`, every open ball
  about `p` of positive radius has positive `μ`-measure, and `β(O_t)/μ(O_t) → h` as `t ↓ 0`,
  then also `β(B_t)/μ(B_t) → h` as `t ↓ 0`. Given `ε > 0`, the open-ball limit gives the
  two-sided bound with `ε / 2` below some radius `R ≤ r₀`; the first theorem transfers it to
  closed balls, and dividing by `μ(B_s) > 0` shows the closed-ball ratio is within `ε / 2` of `h`.

Measures of sets are taken as real numbers via `MeasureTheory.Measure.real`
(`μ.real A = (μ A).toReal`); the finiteness hypotheses make this harmless.
-/

namespace RicciFlow.Geometry.GMT.ClosedBallRatio

open MeasureTheory Filter Topology Set Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Continuity from above for balls: if `μ(O_R) < ∞` and `s < R`, then the real-valued measure
`μ.real (ball p t)` of the open ball tends to `μ.real (closedBall p s)` as `t ↓ s`.
Finiteness of `μ (ball p R)` is what allows continuity from above (and makes `toReal`
continuous at the limit, since `closedBall p s ⊆ ball p R`). -/
theorem tendsto_measureReal_ball_nhdsGT (μ : Measure X) (p : X) {s R : ℝ} (hsR : s < R)
    (hR : μ (ball p R) ≠ ⊤) :
    Tendsto (fun t => μ.real (ball p t)) (𝓝[>] s) (𝓝 (μ.real (closedBall p s))) := by
  have h1 : Tendsto (μ ∘ ball p) (𝓝[>] s) (𝓝 (μ (⋂ r > s, ball p r))) :=
    tendsto_measure_biInter_gt (fun r _ => measurableSet_ball.nullMeasurableSet)
      (fun i j _ hij => ball_subset_ball hij) ⟨R, hsR, hR⟩
  rw [biInter_gt_ball] at h1
  have hfin : μ (closedBall p s) ≠ ⊤ :=
    ne_top_of_le_ne_top hR (measure_mono (closedBall_subset_ball hsR))
  exact (ENNReal.tendsto_toReal hfin).comp h1

/-- Closed-ball bounds from open-ball bounds. Let `0 < s < R`, and suppose `μ` and `β` give finite
measure to the open ball `ball p R`. If for every `t ∈ (0, R)`
`(h - ε) μ(ball p t) ≤ β(ball p t) ≤ (h + ε) μ(ball p t)` (real-valued measures), then the same
inequalities hold for `closedBall p s`. The finiteness of `μ(ball p R)` and `β(ball p R)` is used
for continuity from above as the open radius `t` decreases to `s`; no sign condition on `h` or `ε`
and no positivity of `μ` is needed. -/
theorem closedBall_ratio_bounds (μ β : Measure X) (p : X) (h ε R : ℝ)
    (hμR : μ (ball p R) ≠ ⊤) (hβR : β (ball p R) ≠ ⊤)
    (hopen : ∀ t ∈ Ioo 0 R,
      (h - ε) * μ.real (ball p t) ≤ β.real (ball p t) ∧
        β.real (ball p t) ≤ (h + ε) * μ.real (ball p t)) :
    ∀ s ∈ Ioo 0 R,
      (h - ε) * μ.real (closedBall p s) ≤ β.real (closedBall p s) ∧
        β.real (closedBall p s) ≤ (h + ε) * μ.real (closedBall p s) := by
  intro s hs
  have hμ := tendsto_measureReal_ball_nhdsGT μ p hs.2 hμR
  have hβ := tendsto_measureReal_ball_nhdsGT β p hs.2 hβR
  have hev : ∀ᶠ t in 𝓝[>] s, t ∈ Ioo 0 R := by
    filter_upwards [Ioo_mem_nhdsGT hs.2] with t ht using ⟨hs.1.trans ht.1, ht.2⟩
  constructor
  · exact le_of_tendsto_of_tendsto (hμ.const_mul (h - ε)) hβ
      (hev.mono fun t ht => (hopen t ht).1)
  · exact le_of_tendsto_of_tendsto hβ (hμ.const_mul (h + ε))
      (hev.mono fun t ht => (hopen t ht).2)

/-- Closed-ball density ratio. Suppose `μ` and `β` are finite on `ball p r₀` with `r₀ > 0`, and
`μ(ball p t) > 0` for every `t > 0`. If `β(ball p t) / μ(ball p t) → h` as `t ↓ 0`, then
`β(closedBall p t) / μ(closedBall p t) → h` as `t ↓ 0`. Finiteness on `ball p r₀` is used to
pass the bounds to closed balls of radius `< r₀` (`closedBall_ratio_bounds`) and, together with
positivity, to make the real-valued measures `μ.real` of small balls strictly positive, so that
one may multiply out and divide by them. -/
theorem tendsto_closedBall_ratio (μ β : Measure X) (p : X) (h r₀ : ℝ) (hr₀ : 0 < r₀)
    (hμ : μ (ball p r₀) ≠ ⊤) (hβ : β (ball p r₀) ≠ ⊤)
    (hpos : ∀ t, 0 < t → 0 < μ (ball p t))
    (hlim : Tendsto (fun t => β.real (ball p t) / μ.real (ball p t)) (𝓝[>] 0) (𝓝 h)) :
    Tendsto (fun t => β.real (closedBall p t) / μ.real (closedBall p t)) (𝓝[>] 0) (𝓝 h) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 ((Metric.tendsto_nhds.1 hlim) (ε / 2) (half_pos hε))
  have hR : 0 < min δ r₀ := lt_min hδ hr₀
  have hRr₀ : min δ r₀ ≤ r₀ := min_le_right _ _
  -- Positivity and finiteness make the real measure of a small open ball positive.
  have hballpos : ∀ t ∈ Ioo 0 (min δ r₀), 0 < μ.real (ball p t) := fun t ht =>
    ENNReal.toReal_pos (hpos t ht.1).ne'
      (ne_top_of_le_ne_top hμ (measure_mono (ball_subset_ball (ht.2.le.trans hRr₀))))
  have hopen : ∀ t ∈ Ioo 0 (min δ r₀),
      (h - ε / 2) * μ.real (ball p t) ≤ β.real (ball p t) ∧
        β.real (ball p t) ≤ (h + ε / 2) * μ.real (ball p t) := by
    intro t ht
    have hm := hballpos t ht
    have hd : dist (β.real (ball p t) / μ.real (ball p t)) h < ε / 2 :=
      hsub ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    rw [Real.dist_eq, abs_lt] at hd
    constructor
    · exact (le_div_iff₀ hm).1 (by linarith)
    · exact (div_le_iff₀ hm).1 (by linarith)
  have hclosed := closedBall_ratio_bounds μ β p h (ε / 2) (min δ r₀)
    (ne_top_of_le_ne_top hμ (measure_mono (ball_subset_ball hRr₀)))
    (ne_top_of_le_ne_top hβ (measure_mono (ball_subset_ball hRr₀))) hopen
  filter_upwards [Ioo_mem_nhdsGT hR] with s hs
  obtain ⟨hlo, hhi⟩ := hclosed s hs
  have hm : 0 < μ.real (closedBall p s) :=
    ENNReal.toReal_pos
      ((hpos s hs.1).trans_le (measure_mono ball_subset_closedBall)).ne'
      (ne_top_of_le_ne_top hμ (measure_mono (closedBall_subset_ball (hs.2.trans_le hRr₀))))
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, neg_add_eq_sub, lt_div_iff₀ hm]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hm]
    nlinarith

end RicciFlow.Geometry.GMT.ClosedBallRatio
