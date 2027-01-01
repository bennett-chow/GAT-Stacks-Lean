/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.TangentRealization
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Metric.Rescaling

/-! Tangent approximations by actual scaled smooth metrics, with the original scales retained. -/

noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Metric Filter
open scoped Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A prescribed tangent scaling of a pointed limit is realized by actual
scaled smooth metrics and bounded source-center displacement. -/
theorem exists_riemannian_tangent_realization
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, RegularSpace (M n)] [∀ n, PreconnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (o : ∀ n, M n)
    {Y : Type*} [mY : PseudoMetricSpace Y] (p x : Y)
    {Z : Type*} [PseudoMetricSpace Z] (q : Z)
    (h : let : ∀ n, PseudoMetricSpace (M n) := fun n => (g n).toPseudoMetricSpace
      Metric.TendstoPointedGromovHausdorff M o p)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hg : @Metric.TendstoPointedGromovHausdorff (fun _ => Y)
      (fun n => mY.rescale (r n)⁻¹ (inv_pos.mpr (hr n))) (fun _ => x) Z _ q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ∀ n, M (φ n),
      (∀ n, (riemannianEDistOf (g (φ n)) (y n) (o (φ n))).toReal ≤ dist x p + 2) ∧
        (let : ∀ n, PseudoMetricSpace (M (φ n)) := fun n =>
          (scaleMetric ((r n)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr n)))
            (g (φ n))).toPseudoMetricSpace
         Metric.TendstoPointedGromovHausdorff (fun n => M (φ n)) y q) := by
  let : ∀ n, PseudoMetricSpace (M n) := fun n => (g n).toPseudoMetricSpace
  obtain ⟨φ, hφ, y, hbound, hdiag⟩ := h.exists_recentered_rescaled_subsequence
    x (fun n => (r n)⁻¹) (fun n => inv_pos.mpr (hr n)) hg
  refine ⟨φ, hφ, y, hbound, ?_⟩
  change @Metric.TendstoPointedGromovHausdorff (fun n => M (φ n))
    (fun n => (scaleMetric ((r n)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr n)))
      (g (φ n))).toPseudoMetricSpace) y Z _ q
  have hm : (fun n => (scaleMetric ((r n)⁻¹ ^ 2)
      (sq_pos_of_pos (inv_pos.mpr (hr n))) (g (φ n))).toPseudoMetricSpace) =
      (fun n => (g (φ n)).toPseudoMetricSpace.rescale (r n)⁻¹ (inv_pos.mpr (hr n))) :=
    funext fun n => SmoothRiemannianMetric.toPseudoMetricSpace_tangent_scale
      (g (φ n)) (r n) (hr n)
  exact Eq.mpr (congrArg (fun m => @Metric.TendstoPointedGromovHausdorff
    (fun n => M (φ n)) m y Z _ q) hm) hdiag
end DifferentialGeometry
