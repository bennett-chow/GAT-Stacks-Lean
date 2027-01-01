/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed
import Mathlib.Topology.MetricSpace.Isometry

/-! Invariance of pointed Gromov–Hausdorff convergence under target isometry. -/
open Set Filter
namespace Metric

/-- An isometric change of the entire limit preserves pointed convergence. -/
theorem TendstoPointedGromovHausdorff.map_target_isometryEquiv
    {M : ℕ → Type*} [∀ i, PseudoMetricSpace (M i)] {o : ∀ i, M i}
    {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z] {p : Y}
    (h : TendstoPointedGromovHausdorff M o p) (e : Y ≃ᵢ Z) :
    TendstoPointedGromovHausdorff M o (e p) := by
  intro R hR δ hδ
  filter_upwards [h R hR δ hδ] with i hi
  obtain ⟨f, hf, hd, hs⟩ := hi
  refine ⟨e ∘ f, congrArg e hf, fun x y => ?_, fun z hz => ?_⟩
  · simpa only [Function.comp_apply, e.dist_eq] using hd x y
  · obtain ⟨x, hx⟩ := hs (e.symm z) (by simpa only [mem_ball, ← e.dist_eq (e.symm z) p,
      e.apply_symm_apply] using hz)
    exact ⟨x, by simpa only [Function.comp_apply, ← e.dist_eq (f x) (e.symm z),
      e.apply_symm_apply] using hx⟩

end Metric
