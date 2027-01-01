/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.LimitChart
import RicciFlow.Geometry.Metric.EuclideanCone.LocalSplitting
import Mathlib.Analysis.Normed.Group.AddTorsor

/-! A centered isometric interval is an exact compact-link cone chart. -/
noncomputable section
open Set
open scoped NNReal
namespace Metric

theorem hasBasedConeChart_of_interval {X : Type*} [MetricSpace X] {x : X} {r : ℝ≥0}
    {ε : ℝ} (hε : 0 ≤ ε) {a : ℝ} (e : closedBall a r ≃ᵢ closedBall x r)
    (he : (e ⟨a, mem_closedBall_self r.property⟩).val = x) : HasBasedConeChart 0 ε r x := by
  let P := ConeDilations.ofInnerProductSpace ℝ
  let j := ((SplitCone.zeroIsometry P.UnitLink).trans P.polarIsometry).trans
    (IsometryEquiv.addRight a)
  have hj : j SplitCone.vertex = a := by
    change P.polarIsometry EuclideanCone.vertex + a = a
    rw [P.polarIsometry_vertex, zero_add]
  have H : IsBasedBallApproximation r.property e (ε * r) := by
    constructor
    · erw [he, dist_self]; exact mul_nonneg hε r.property
    · intro u v; erw [e.dist_eq, sub_self, abs_zero]; exact mul_nonneg hε r.property
    · intro y
      exact ⟨e.symm y, by erw [e.apply_symm_apply, dist_self]; exact mul_nonneg hε r.property⟩
  obtain ⟨f, hf⟩ := H.changeSource j.symm (j.symm_apply_eq.mpr hj.symm)
  exact hasBasedConeChart_of_small_link (f := f) hf

end Metric
