/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import Mathlib.Tactic.Linarith

/-!
# Radial curvature control on a selected backward window

The large-curvature selection conclusion and the elementary complementary
bound control the actual full tensor norm on the same radial tube.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On the selected backward time window, points that fail the large-curvature
condition have curvature below 2Q. The selected control covers the other points. -/
theorem radial_curvature_bound_on_backward_window
    (g : ℝ → SmoothRiemannianMetric I M) {T Q α A : ℝ}
    (hQ : 0 < Q) (hα : 0 < α) (hQT : α < Q * T) (p q : M)
    (hcontrol : ∀ t ∈ Ioc 0 T, ∀ z : M,
      α < t * Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) →
      (riemannianEDistOf (g t) p z).toReal ≤
        (riemannianEDistOf (g T) p q).toReal + A / Real.sqrt Q →
      Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) ≤ 4 * Q)
    {t : ℝ} (ht : t ∈ Icc (T - α / (2 * Q)) T) (z : M)
    (hz : (riemannianEDistOf (g t) p z).toReal ≤
      (riemannianEDistOf (g T) p q).toReal + A / Real.sqrt Q) :
    Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) ≤ 4 * Q := by
  have hden : 0 < 2 * Q := by positivity
  have hdiv : (α / (2 * Q)) * (2 * Q) = α := div_mul_cancel₀ _ hden.ne'
  have htQ : α < 2 * Q * t := by nlinarith [ht.1]
  have htpos : 0 < t := by nlinarith
  by_cases hlarge : α < t * Real.sqrt
      (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z))
  · exact hcontrol t ⟨htpos, ht.2⟩ z hlarge hz
  · have hsmall := le_of_not_gt hlarge
    have hR : Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) <
        2 * Q := by nlinarith
    linarith

end RicciFlow.Geometry.Curvature
