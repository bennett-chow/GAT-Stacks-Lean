/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Finite curvature mass excludes unbounded curvature

This is the measure-theoretic core of the surface total-curvature argument.
The measure can be the scalar-curvature measure. Its finiteness is a separate
geometric theorem, and curvature-scale noncollapse must supply the positive
mass condition. No curvature bound is assumed.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- On a proper metric space, a continuous field cannot be unbounded if every
point above a fixed threshold has a fixed positive amount of finite mass within
unit distance. Curvature-scale balls of radius at most one suffice by monotonicity
of measure. This avoids constructing a disjoint subsequence. -/
theorem surface_scalar_bounded_of_finite_curvature_mass
    {X : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (S : X → ℝ) (hS : Continuous S) (p : X) (A : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε)
    (hmass : ∀ x, A ≤ S x → ε ≤ μ (ball x 1)) :
    ∃ B : ℝ, ∀ x, S x ≤ B := by
  obtain ⟨K, hK, htail⟩ := exists_isCompact_closure_measure_compl_lt μ ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall p
  obtain ⟨B, hB⟩ := (isCompact_closedBall p (R + 1)).bddAbove_image hS.continuousOn
  refine ⟨max A B, fun x => ?_⟩
  by_contra hx
  have hlarge : max A B < S x := lt_of_not_ge hx
  have hout : ¬x ∈ closedBall p (R + 1) := by
    intro hxball
    have hh := hB (mem_image_of_mem S hxball)
    exact (not_le_of_gt hlarge) (hh.trans (le_max_right _ _))
  have hball : ball x 1 ⊆ Kᶜ := by
    intro y hy hyK
    have hyp : dist y p ≤ R := hR (subset_closure hyK)
    have hyx : dist x y < 1 := by simpa only [mem_ball, dist_comm] using hy
    apply hout
    change dist x p ≤ R + 1
    exact (dist_triangle x y p).trans (by linarith)
  exact (not_lt_of_ge ((hmass x ((le_max_left _ _).trans hlarge.le)).trans
    (measure_mono hball))) htail

end RicciFlow.VolumeDichotomy
