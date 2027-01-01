/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.Concentration
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Connected.Clopen

/-!
# Overlap of concentration balls in fixed spatial coordinates

Bamler–Chow–Deng–Ma–Zhang, arXiv:2102.04649v2, Proposition 3.8, use the
overlap of balls centered at possibly discontinuous choices of heat centers.
In fixed spatial coordinates, weak continuity of the measures suffices for
this step. The argument also proves connectedness of the union when each
ball and the parameter space are connected.
-/

open Filter Set MeasureTheory Metric Relation
open scoped Topology ENNReal

namespace BryantBlueprint
namespace SphericalEnd

variable {T X : Type*} [TopologicalSpace T]

/-- Neighborhoods carrying more than half of a weakly continuous probability
overlap at nearby parameter values. No continuity of the moving sets is required. -/
theorem eventually_inter_nonempty_of_half_lt
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {μ : T → ProbabilityMeasure X} {U : T → Set X} {s : T}
    (hμ : ContinuousAt μ s) (ho : ∀ t, IsOpen (U t))
    (hm : ∀ t, 1 / 2 < (μ t : Measure X) (U t)) :
    ∀ᶠ t in 𝓝 s, (U s ∩ U t).Nonempty := by
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (ho s)
  filter_upwards [eventually_lt_of_lt_liminf ((hm s).trans_le hlim)] with t ht
  by_contra hempty
  have hd : Disjoint (U s) (U t) := Set.disjoint_iff_inter_eq_empty.mpr
    (Set.not_nonempty_iff_eq_empty.mp hempty)
  have hsum := (measure_union hd (ho t).measurableSet (μ := (μ t : Measure X))).symm.le.trans
    (prob_le_one : (μ t : Measure X) (U s ∪ U t) ≤ 1)
  have hlt := ENNReal.add_lt_add ht (hm t)
  rw [ENNReal.add_halves] at hlt
  exact hlt.not_ge hsum

/-- The eight-radius ball of a center carries strictly more than half of the mass. -/
theorem half_lt_measure_centerBall [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (z : X) {C : ℝ} (hc : 0 < C)
    (hz : metricVariance (Measure.dirac z) μ ≤ ENNReal.ofReal C) :
    (1 / 2 : ℝ≥0∞) < μ (ball z (Real.sqrt (64 * C))) := by
  refine lt_of_lt_of_le ?_ (one_sub_inv_le_measure_ball_of_metricVariance_le
    μ z hc (by norm_num : (0 : ℝ) < 64) hz)
  calc
    (1 / 2 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ) / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    _ < ENNReal.ofReal (1 - (64 : ℝ)⁻¹) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    _ = _ := by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num

/-- Applying the second moment estimate with factor 64 gives the eight-radius
balls of Proposition 3.8. Both the centers and the bounds may vary freely. -/
theorem eventually_centerBalls_inter [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : T → ProbabilityMeasure X}
    {z : T → X} {C : T → ℝ} (s : T) (hμ : ContinuousAt μ s)
    (hc : ∀ t, 0 < C t)
    (hz : ∀ t, metricVariance (Measure.dirac (z t)) (μ t : Measure X) ≤ ENNReal.ofReal (C t)) :
    ∀ᶠ t in 𝓝 s, (ball (z s) (Real.sqrt (64 * C s)) ∩
      ball (z t) (Real.sqrt (64 * C t))).Nonempty := by
  apply eventually_inter_nonempty_of_half_lt hμ (fun _ => isOpen_ball)
  exact fun t => half_lt_measure_centerBall _ _ (hc t) (hz t)

/-- A connected parameter space and local overlap of the family produce a
connected union. A finite intersection chain connects any two indices. -/
theorem isConnected_iUnion_of_eventually_inter
    {Y : Type*} [TopologicalSpace Y] [ConnectedSpace T] {U : T → Set Y}
    (hU : ∀ s, IsConnected (U s))
    (ho : ∀ s, ∀ᶠ t in 𝓝 s, (U s ∩ U t).Nonempty) :
    IsConnected (⋃ t, U t) := by
  apply IsConnected.iUnion_of_reflTransGen hU
  intro i j
  let reachable := {k | ReflTransGen (fun a b : T => (U a ∩ U b).Nonempty) i k}
  have hop : IsOpen reachable := isOpen_iff_mem_nhds.mpr fun s hs =>
    (ho s).mono fun t hst => ReflTransGen.tail hs hst
  have hcl : IsOpen reachableᶜ := isOpen_iff_mem_nhds.mpr fun s hs =>
    (ho s).mono fun t hst ht => hs (ReflTransGen.tail ht (by rwa [inter_comm]))
  have hall := (show IsClopen reachable from ⟨isOpen_compl_iff.mp hcl, hop⟩).eq_univ
    ⟨i, ReflTransGen.refl⟩
  exact (show j ∈ reachable by rw [hall]; trivial)

end SphericalEnd
end BryantBlueprint
