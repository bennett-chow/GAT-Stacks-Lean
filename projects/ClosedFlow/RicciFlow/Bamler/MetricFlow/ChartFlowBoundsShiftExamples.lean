/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartFlowBoundsShift
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceExamples
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceZeroDimExamples

/-!
# Shifting the one-chart bounds of Definition 9.20: examples

Non-vacuity of `ChartFlowBoundsShift` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, Section 9.4, the bounds of Definition 9.20 in one chart), on the
concrete chart flows of the library that satisfy `ChartFlow.Bounds`.

- `flatLine_exists_bounds_shift`: `ChartFlow.exists_bounds_shift` applied to the static flat line
  `(ℝ¹, dx²)` (`Examples.flatLine`, with `Bounds 1 α` from `Examples.flatLine_bounds`): there are
  `r' ∈ (0, 1]` and `α' > 0` such that the flat line recentred at any point of the Euclidean ball
  `B(0, r')` and at any time of `[-r'², r'²]` satisfies `Bounds r' α'`.
- `pointFlow_exists_bounds_shift`: `ChartFlow.exists_bounds_shift_all` at `n = 0` (through
  `ChartFlow.exists_bounds_shift_zero`) applied to the point `ℝ⁰` (`ZeroDimExamples.pointFlow`,
  with its bounds `ZeroDimExamples.pointFlow_bounds`), at every time of `[-r'², r'²]`.
-/

open Set
open DifferentialGeometry DifferentialGeometry.Geometry
open Bamler.MetricFlow.SmoothConvergence.ZeroDimExamples
open scoped Manifold ENNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Examples

/-- **The shift of Definition 9.20's bounds on the static flat line** (`exists_bounds_shift` at
`n = 1`, `r = 1`): for some `r' ∈ (0, 1]` and `α' > 0`, the flat line recentred at any point `z`
of the Euclidean ball `B(0, r')` and at any time `s ∈ [-r'², r'²]` satisfies `Bounds r' α'`. -/
theorem flatLine_exists_bounds_shift : ∃ r' : ℝ, 0 < r' ∧ r' ≤ 1 ∧ ∃ α' : ℝ, 0 < α' ∧
    ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r', ∀ s ∈ Icc (-(r' ^ 2)) (r' ^ 2),
      ({ flatLine with point := z, time := s } : ChartFlow.{0} 1).Bounds r' α' := by
  obtain ⟨α, hα, hb⟩ := flatLine_bounds
  obtain ⟨r', hr', hr'1, α', hα', h⟩ := ChartFlow.exists_bounds_shift.{0} one_pos one_pos hα
  refine ⟨r', hr', hr'1, α', hα', fun z hz s hs => h flatLine hb z ?_ s ?_⟩
  · have hdist : riemannianEDistOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) 0 z =
        edist 0 z :=
      riemannianEDistOf_standardEuclideanMetric 0 z
    change riemannianEDistOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) 0 z <
      ENNReal.ofReal r'
    rw [hdist, edist_dist, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr').2 (Metric.mem_ball.1 hz)
  · exact ⟨by change (0 : ℝ) - r' ^ 2 ≤ s; linarith [hs.1],
      by change s ≤ (0 : ℝ) + r' ^ 2; linarith [hs.2]⟩

/-- **The shift of Definition 9.20's bounds in dimension `0`** (`exists_bounds_shift_all` at
`n = 0`, `r = 1`, volume `vol(ℝ⁰)`): for some `r' ∈ (0, 1]` and `α' > 0`, the point `ℝ⁰` at any time
`s ∈ [-r'², r'²]` satisfies `Bounds r' α'`. -/
theorem pointFlow_exists_bounds_shift : ∃ r' : ℝ, 0 < r' ∧ r' ≤ 1 ∧ ∃ α' : ℝ, 0 < α' ∧
    ∀ s ∈ Icc (-(r' ^ 2)) (r' ^ 2),
      ({ pointFlow with point := 0, time := s } : ChartFlow.{0} 0).Bounds r' α' := by
  obtain ⟨r', hr', hr'1, α', hα', h⟩ :=
    ChartFlow.exists_bounds_shift_all.{0} (n := 0) one_pos volume_zero_pos
  refine ⟨r', hr', hr'1, α', hα', fun s hs => h pointFlow pointFlow_bounds 0 ?_ s ?_⟩
  · change riemannianEDistOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 0))) 0 0 <
      ENNReal.ofReal r'
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hr'
  · exact ⟨by change (0 : ℝ) - r' ^ 2 ≤ s; linarith [hs.1],
      by change s ≤ (0 : ℝ) + r' ^ 2; linarith [hs.2]⟩

end Bamler.MetricFlow.SmoothConvergence.Examples

end
