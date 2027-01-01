/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.CompactImage
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import Mathlib.Topology.EMetricSpace.Diam

/-! # Diameter with an explicit smooth metric

These are the ordinary extended diameter and its real value, using the actual
Riemannian path distance of the supplied metric. No ambient metric is selected.
As with `Metric.diam`, the real value alone does not assert boundedness; the
compact connected theorem below supplies a finite bound before taking `toReal`.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Extended diameter for the Riemannian path distance of an explicit metric. -/
def riemannianEDiamOf (g : SmoothRiemannianMetric I M) (s : Set M) : ℝ≥0∞ :=
  letI : EDist M := ⟨riemannianEDistOf g⟩
  Metric.ediam s

/-- Real diameter for an explicit metric; infinite extended diameter has value zero. -/
def riemannianDiamOf (g : SmoothRiemannianMetric I M) (s : Set M) : ℝ :=
  (riemannianEDiamOf g s).toReal

theorem riemannianEDiamOf_le_iff (g : SmoothRiemannianMetric I M) (s : Set M)
    (D : ℝ≥0∞) :
    riemannianEDiamOf g s ≤ D ↔ ∀ x ∈ s, ∀ y ∈ s, riemannianEDistOf g x y ≤ D := by
  simp only [riemannianEDiamOf, Metric.ediam, iSup_le_iff]

/-- Quadratic-form comparison controls the diameter in the same direction. -/
theorem riemannianEDiamOf_mono_metric (g h : SmoothRiemannianMetric I M)
    (hgh : ∀ x v, g.inner x v v ≤ h.inner x v v) (s : Set M) :
    riemannianEDiamOf g s ≤ riemannianEDiamOf h s := by
  apply (riemannianEDiamOf_le_iff g s _).mpr
  intro x hx y hy
  exact (edistOf_mono g h hgh x y).trans
    ((riemannianEDiamOf_le_iff h s _).mp le_rfl x hx y hy)

/-- Compact connected manifolds have a finite positive diameter bound for the
actual Riemannian path distance. The bound also covers one-point manifolds. -/
theorem exists_pos_riemannianEDiamOf_univ_le [RegularSpace M] [CompactSpace M]
    [ConnectedSpace M] (g : SmoothRiemannianMetric I M) :
    ∃ D : ℝ, 0 < D ∧ riemannianEDiamOf g Set.univ ≤ ENNReal.ofReal D := by
  obtain ⟨R, hR, hbound⟩ :=
    exists_uniform_riemannianEDistOf_bound_of_compact_preconnected g
      (ContinuousMap.id M) (Classical.arbitrary M)
  refine ⟨R + R + 1, by linarith, (riemannianEDiamOf_le_iff _ _ _).mpr ?_⟩
  intro x _ y _
  calc
    riemannianEDistOf g x y ≤
        riemannianEDistOf g x (Classical.arbitrary M) +
          riemannianEDistOf g (Classical.arbitrary M) y :=
      riemannianEDistOf_triangle g _ _ _
    _ ≤ ENNReal.ofReal R + ENNReal.ofReal R := by
      rw [riemannianEDistOf_comm g (Classical.arbitrary M) y]
      exact add_le_add (hbound x) (hbound y)
    _ = ENNReal.ofReal (R + R) := (ENNReal.ofReal_add hR hR).symm
    _ ≤ ENNReal.ofReal (R + R + 1) := ENNReal.ofReal_le_ofReal (by linarith)

theorem riemannianDiamOf_le_of_ediam_le (g : SmoothRiemannianMetric I M)
    (s : Set M) {D : ℝ} (hD : 0 ≤ D)
    (h : riemannianEDiamOf g s ≤ ENNReal.ofReal D) : riemannianDiamOf g s ≤ D := by
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hD)

end DifferentialGeometry
