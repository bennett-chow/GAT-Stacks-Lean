/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Pullback.Euclidean
import DifferentialGeometry.Geometry.Curvature.RicciPullback
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models

/-! # Curvature of a globally Euclidean metric -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A global Euclidean metric identification makes the actual full curvature
zero; local or spatial flatness is not assumed as a substitute. -/
theorem metricRm04At_eq_zero_of_euclidean_pullback
    (g : SmoothRiemannianMetric I M) (Phi : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E)
    (hPhi : Diffeomorph.pullbackMetricCross euclideanMetric Phi = g) (x : M) :
    Geometry.Curvature.metricRm04At g x = 0 := by
  ext v
  have hv : v = Geometry.Curvature.vec4 (I := I) (v 0) (v 1) (v 2) (v 3) := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  change Geometry.Curvature.metricRm04StandardAt g x (v 0) (v 1) (v 2) (v 3) = 0
  rw [← hPhi, Geometry.Curvature.metricRm04Standard_pullbackCross]
  simp only [Geometry.Curvature.metricRm04StandardAt_apply,
    Geometry.euclideanMetric_metricRm04At_eq_zero, zero_apply]

/-- A nonzero full squared curvature norm rules out a global Euclidean metric. -/
theorem not_euclidean_of_normSqRm_ne_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (hx : Tensor0SBundle.normSq0S g x 4 (Geometry.Curvature.metricRm04At g x) ≠ 0) :
    ¬ ∃ Phi : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      Diffeomorph.pullbackMetricCross euclideanMetric Phi = g := by
  rintro ⟨Phi, hPhi⟩
  apply hx
  exact (Tensor0SBundle.normSq0S_eq_zero_iff g x 4 _).2
    (metricRm04At_eq_zero_of_euclidean_pullback g Phi hPhi x)

end RicciFlow.Geometry.Metric
