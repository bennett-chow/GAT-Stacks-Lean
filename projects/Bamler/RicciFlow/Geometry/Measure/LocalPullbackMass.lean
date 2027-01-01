/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # Mass bounds under an injective local metric pullback -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory Function
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Geometry.Measure
open DifferentialGeometry DifferentialGeometry.Integral.Measure
variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Pulling a nonnegative density back through an injective local diffeomorphism
and the actual pulled-back metric cannot increase its global mass. -/
theorem lintegral_localPullMetric_le
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Injective f) (u : N → ℝ≥0∞) :
    (∫⁻ x, u (f x) ∂riemannianVolumeMeasure I M (localPullMetric g f hf)) ≤
      ∫⁻ y, u y ∂riemannianVolumeMeasure J N g := by
  have heq := DifferentialGeometry.Geometry.Measure.setLIntegral_image_of_injective_local_isometry
    (localPullMetric g f hf) g f hf hinj (localPullMetric_inner g f hf) univ u
  rw [setLIntegral_univ] at heq
  rw [← heq]
  exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

end RicciFlow.Geometry.Measure
