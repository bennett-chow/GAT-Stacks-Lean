/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceLocalLimit
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterVolume
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesCompactExamples
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean

/-!
# Non-vacuity of the local flow-limit adapter and of the chart bounds of Definition 9.20

- `staticCircle_localFlowLimit`: **the adapter applies to a constant sequence.** The constant
  sequence of the static flat circle `(ℝ/ℤ, dθ²)` (`Bamler.StdParabolic.StaticCircle.staticCircle`,
  a smooth Ricci flow on all times) satisfies every hypothesis of
  `RicciFlow.Geometry.LocalFlowLimitAdapter.exists_localFlowLimit_of_isRicciFlowOn` on the window
  `[-1, 1]` with capture radius `1` and ball radius `8`: the closed balls are compact, `|Rm| = 0`,
  and the all-centre volume bound comes from `exists_allCentre_volume_of_isCompact`. So it has a
  `LocalFlowLimit`: a subsequence, a limit manifold and charts whose images contain the closed
  unit ball of the circle.
- `flatLine_bounds`: **the chart bounds of Definition 9.20 are satisfiable.** The static flat line
  `(ℝ¹, dx²)` as a chart flow of dimension `1` (`flatLine`) satisfies `ChartFlow.Bounds 1 α` for
  some `α > 0`, the hypothesis of
  `Bamler.MetricFlow.SmoothConvergence.exists_localFlowLimit_of_chartFlows`.
- `flatLine_localFlowLimit`: that theorem applied to the constant sequence of the flat line.

The positive direction of Definition 9.20 itself (a witness of smooth convergence) needs the
regular-part spacetime of a smooth flow to be computed (survival, slice distances, chart volumes)
and is not constructed here. Its negative direction,
`smoothSet_eq_empty_of_eventually_regularPart_eq_empty`, shows the definition does not hold
vacuously.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `ricciTensor_euclideanMetric_line` from
`isSolutionOn_const_euclidean_real` in `Geometry/Flow/RicciFlow/Solution/Stationary.lean`. Changes:
only the vanishing of the Ricci tensor is taken, on `EuclideanSpace ℝ (Fin 1)` in place of `ℝ`.
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open Bamler.StdParabolic.StaticCircle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Examples

/-- **The adapter applies to the constant sequence of the static flat circle**, on the window
`[-1, 1]`, with capture radius `1` and ball radius `8`. -/
theorem staticCircle_localFlowLimit :
    Nonempty (LocalFlowLimit (M := fun _ : ℕ => AddCircle (1 : ℝ)) (fun _ => staticCircle)
      (fun _ => (0 : AddCircle (1 : ℝ))) (show (-1 : ℝ) < 1 by norm_num) 1 8) := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  have hK : IsCompact (riemannianClosedBallOf (staticCircle 1) (0 : AddCircle (1 : ℝ)) 1) :=
    (Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  obtain ⟨κ, hκ, hvol⟩ := exists_allCentre_volume_of_isCompact (staticCircle 1) hK one_pos
  refine exists_localFlowLimit_of_isRicciFlowOn (M := fun _ : ℕ => AddCircle (1 : ℝ))
    (fun _ => staticCircle) (fun _ => 0) (by norm_num) (fun _ => isRicciFlowOn_staticCircle.mono
      (subset_univ _)) zero_le_one one_pos (by norm_num) hκ one_pos (by norm_num)
    (Eventually.of_forall fun _ => (Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact)
    (Eventually.of_forall fun _ v _ x _ => ?_) (Eventually.of_forall fun _ x hx => hvol x hx)
  rw [curvDerivNorm_staticCircle]
  exact zero_le_one

/-- The static flat line `(ℝ¹, dx²)` as a chart flow of dimension `1`, based at `0` at time `0`. -/
abbrev flatLine : ChartFlow.{0} 1 where
  Carrier := EuclideanSpace ℝ (Fin 1)
  metric := fun _ => euclideanMetric
  point := 0
  time := 0

/-- The flat metric of the line is Ricci flat (one-dimensional metrics are flat). -/
theorem ricciTensor_euclideanMetric_line (x : EuclideanSpace ℝ (Fin 1))
    (v w : TangentSpace (𝓡 1) x) :
    ricciTensor (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) x v w = 0 := by
  rw [ricciTensor_apply]
  have hz : ricciEndo (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) x v w = 0 := by
    apply LinearMap.ext
    intro z
    exact riemannOp_eq_zero_of_finrank_le_one
      (Geometry.Connection.LeviCivita (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))))
      (by simp) x z v w
  rw [hz, map_zero]

/-- **The chart bounds of Definition 9.20 are satisfiable**: the static flat line satisfies
`ChartFlow.Bounds 1 α` for some `α > 0`. -/
theorem flatLine_bounds : ∃ α : ℝ, 0 < α ∧ flatLine.Bounds 1 α := by
  have hdist (x y : EuclideanSpace ℝ (Fin 1)) :
      riemannianEDistOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) x y = edist x y :=
    riemannianEDistOf_standardEuclideanMetric x y
  have hball (ρ : ℝ) (hρ : 0 < ρ) :
      riemannianBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) 0 ρ =
        Metric.ball 0 ρ := by
    ext y
    simp only [riemannianBallOf, mem_ofPred_eq, hdist, Metric.mem_ball, edist_dist, dist_comm]
    exact ENNReal.ofReal_lt_ofReal_iff hρ
  have hpos : 0 < riemannianVolumeMeasure (𝓡 1) (EuclideanSpace ℝ (Fin 1))
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 1)))
      (riemannianBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) 0 (1 / 2)) := by
    have := riemannianVolumeMeasure_isOpenPosMeasure
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 1)))
    rw [hball _ (by norm_num)]
    exact Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨α, hα, hαle⟩ : ∃ α : ℝ, 0 < α ∧ ENNReal.ofReal α ≤
      riemannianVolumeMeasure (𝓡 1) (EuclideanSpace ℝ (Fin 1))
        (euclideanMetric (E := EuclideanSpace ℝ (Fin 1)))
        (riemannianBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) 0 (1 / 2)) := by
    by_cases htop : riemannianVolumeMeasure (𝓡 1) (EuclideanSpace ℝ (Fin 1))
        (euclideanMetric (E := EuclideanSpace ℝ (Fin 1)))
        (riemannianBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) 0 (1 / 2)) = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
    · exact ⟨_, ENNReal.toReal_pos hpos.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  refine ⟨α, hα, ⟨?_, ?_, fun s _ z _ => ?_, hαle⟩⟩
  · refine isRicciFlowOn_of_isOpen isOpen_univ ordConnected_univ
      (fun _ _ _ _ _ => metricFamilySmoothOn_stationary _ _) (fun t _ x v w => ?_) |>.mono
      (subset_univ _)
    have h0 : -2 * ricciTensor (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) x v w = 0 := by
      rw [ricciTensor_euclideanMetric_line, mul_zero]
    exact h0 ▸ hasDerivAt_const t _
  · change IsCompact (closure (riemannianBallOf
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) 0 1))
    rw [hball _ one_pos]
    exact (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  · exact (curvDerivNorm_eq_zero_of_finrank_le_one
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) (by simp) 0 z).le.trans (by positivity)

/-- **The chart-flow local limit theorem applies to a constant sequence**: the constant sequence of
the static flat line has a local smooth limit of its flows restricted to the unit ball, on the
two-sided window `[-1/3, 1/3]`. -/
theorem flatLine_localFlowLimit : Nonempty (LocalFlowLimit
    (M := fun _ : ℕ => baseBall flatLine.metric flatLine.time flatLine.point 1)
    (fun _ => (ballSolution flatLine.metric flatLine.time flatLine.point 1 (1 ^ 2)
      (pow_pos one_pos 2)).base.metric)
    (fun _ => baseBallCenter flatLine.metric flatLine.time flatLine.point one_pos)
    (neg_lt_div_three (pow_pos one_pos 2)) (terminalRadius 1 1 / 8)
    (3 * terminalRadius 1 1 / 2)) := by
  obtain ⟨α, hα, hb⟩ := flatLine_bounds
  exact exists_localFlowLimit_of_chartFlows (fun _ => flatLine) one_pos hα fun _ => hb

end Bamler.MetricFlow.SmoothConvergence.Examples

end
