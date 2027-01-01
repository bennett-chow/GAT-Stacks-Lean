/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Identities

/-! # Ricci commutation for canonical covariant derivatives of smooth tensors -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The two actual canonical covariant derivatives realize the intrinsic
second derivative, with no additional derivative data to supply. -/
theorem metricNabla0S_second_realizes (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s) (x : M) :
    Nabla20SRealizesAt (I := I) s (metricCov g) A (metricNabla0S g A) x
      (metricNabla0S g (metricNabla0S g A) x) := by
  have h1 := totalNabla0S_realizes (𝕜 := ℝ) (I := I) s (metricCov g) A
    (totalNabla0S_regularity s (metricCov g) (metricCov_smooth g) A)
  have h2 := totalNabla0S_realizes (𝕜 := ℝ) (I := I) (s + 1) (metricCov g)
    (metricNabla0S g A)
    (totalNabla0S_regularity (s + 1) (metricCov g) (metricCov_smooth g)
      (metricNabla0S g A))
  exact ⟨fun y X slots => h1 X y slots, fun X slots => h2 X x slots⟩

/-- Ricci commutation holds for the actual Levi-Civita curvature and the
canonical second derivative of every smooth covariant tensor. -/
theorem metricNabla0S_ricciIdentity (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s) (x : M) :
    Tensor0SRicciIdentityAt (I := I) (metricRm13 g) (A x)
      (metricNabla0S g (metricNabla0S g A) x) := by
  exact tensor0S_ricciIdentity_of_leviCivita g (metricRm13 g) A
    (metricNabla0S g A) (A x) (metricNabla0S g A x)
    (metricNabla0S g (metricNabla0S g A) x)
    (metricCurvatureSections g).rm13Realizes rfl rfl
    (metricNabla0S_second_realizes g A x)

end RicciFlow.Geometry.Operator
