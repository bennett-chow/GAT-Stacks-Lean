/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Defs

/-! Canonical positive distance rescaling and preservation of properness. -/


noncomputable section
open Set Metric
namespace PseudoMetricSpace

/-- Positive distance rescaling preserving the original topology. -/
@[instance_reducible]
def rescale {X : Type*} (m : PseudoMetricSpace X) (c : ℝ) (hc : 0 < c) :
    PseudoMetricSpace X := by
  let : PseudoMetricSpace X := m
  apply PseudoMetricSpace.ofDistTopology (fun x y => c * dist x y)
    (fun x => by rw [dist_self, mul_zero])
    (fun x y => by rw [dist_comm])
    (fun x y z => by simpa only [mul_add] using
      mul_le_mul_of_nonneg_left (dist_triangle x y z) hc.le)
  intro s
  constructor
  · intro hs x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hx
    refine ⟨c * r, mul_pos hc hr, fun y hy => hball ?_⟩
    change dist y x < r
    rw [dist_comm]
    exact (mul_lt_mul_iff_right₀ hc).mp hy
  · intro hs
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r, hr, hball⟩ := hs x hx
    refine ⟨r / c, div_pos hr hc, fun y hy => hball y ?_⟩
    have hy' : dist x y < r / c := by simpa only [mem_ball, dist_comm] using hy
    nlinarith [(lt_div_iff₀ hc).mp hy']

end PseudoMetricSpace
namespace MetricSpace

/-- Positive metric rescaling preserving separation and the original topology. -/
@[instance_reducible]
def rescale {X : Type*} (m : MetricSpace X) (c : ℝ) (hc : 0 < c) : MetricSpace X :=
  { m.toPseudoMetricSpace.rescale c hc with
    eq_of_dist_eq_zero := by
      intro x y h
      have h' : c * @dist X m.toDist x y = 0 := h
      exact m.eq_of_dist_eq_zero ((mul_eq_zero.mp h').resolve_left hc.ne') }
end MetricSpace
namespace PseudoMetricSpace
variable {X : Type*} (m : PseudoMetricSpace X) (c : ℝ) (hc : 0 < c)

theorem rescale_dist (x y : X) :
    @dist X (m.rescale c hc).toDist x y = c * @dist X m.toDist x y := rfl

theorem rescale_ball (x : X) (r : ℝ) :
    @Metric.ball X (m.rescale c hc) x r = @Metric.ball X m x (r / c) := by
  ext y
  change c * @dist X m.toDist y x < r ↔ @dist X m.toDist y x < r / c
  rw [lt_div_iff₀ hc, mul_comm]

theorem rescale_closedBall (x : X) (r : ℝ) :
    @Metric.closedBall X (m.rescale c hc) x r = @Metric.closedBall X m x (r / c) := by
  ext y
  change c * @dist X m.toDist y x ≤ r ↔ @dist X m.toDist y x ≤ r / c
  rw [le_div_iff₀ hc, mul_comm]

theorem properSpace_rescale [h : @ProperSpace X m] : @ProperSpace X (m.rescale c hc) := by
  refine @ProperSpace.mk X (m.rescale c hc) ?_
  intro x r
  rw [rescale_closedBall]
  exact @isCompact_closedBall X m h x (r / c)
end PseudoMetricSpace
