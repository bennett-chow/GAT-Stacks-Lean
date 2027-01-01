/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Evaluation
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Energy density of a compactly supported smooth field

These are bounds in the actual smooth measuring metric. They require no
comparison with the reference metric used for a weighted measure. The bound
may depend on the metric and support; it supplies integrability, not a
uniform singular-limit estimate.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Compact support of a field gives compact support of its metric energy density. -/
theorem hasCompactSupport_metric_inner_self
    (h : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x))) :
    HasCompactSupport (fun x => h.inner x (v x) (v x)) := by
  apply (show HasCompactSupport (fun x : M => (v x : E)) from hsupp).mono
  intro x hx
  change h.inner x (v x) (v x) ≠ 0 at hx
  change (v x : E) ≠ 0
  intro hz
  apply hx
  have hz' : v x = 0 := hz
  rw [hz']
  simp only [map_zero]

/-- A smooth compactly supported field has globally bounded energy in any smooth metric. -/
theorem exists_bound_metric_inner_self
    (h : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x))) :
    ∃ C : ℝ, ∀ x, ‖h.inner x (v x) (v x)‖ ≤ C :=
  (hasCompactSupport_metric_inner_self h v hsupp).exists_bound_of_continuous
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner h v v).continuous
end DifferentialGeometry.Geometry.Riemannian

