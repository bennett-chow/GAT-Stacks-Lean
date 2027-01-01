/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitz

/-! Intrinsic upper slopes under isometric restriction. -/
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace Metric

/-- Restriction through an isometry cannot increase the upper slope. -/
theorem pointwiseLipschitz_comp_isometry_le
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z]
    (F : Y → Z) {e : X → Y} (he : Isometry e) (x : X) :
    pointwiseLipschitz (F ∘ e) x ≤ pointwiseLipschitz F (e x) := by
  have h := (he.continuous.continuousAt (x := x)).tendsto.limsup_comp_le_limsup
    (u := fun y => ENNReal.ofReal (dist (F y) (F (e x)) / dist y (e x)))
  simpa only [pointwiseLipschitz, Function.comp_def, he.dist_eq] using h
end Metric
