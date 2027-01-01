/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.WeightedLaplacianTensorNorm
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic

/-!
# Scalar estimates for the norm of a covariant tensor

Both the rough Laplacian identity and Kato bound use constructed Levi-Civita
covariant derivatives, without auxiliary derivative-realization assumptions.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The scalar Laplacian of the squared norm of a smooth covariant tensor. -/
theorem laplacian_normSq_covariant_tensor (g : SmoothRiemannianMetric I M)
    {k : ℕ} (A : Tensor0SField (I := I) (M := M) ∞ k) (x : M) :
    ΔG g ⟨fun y => normSq0S g y k (A y), normSq0S_smooth g A⟩ x =
      2 * inner0S g x k (roughLap0SField g A x) (A x) +
      2 * normSq0S g x (k + 1) (metricNabla0S g A x) := by
  let f : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const 0
  have hzero : DifferentialGeometry.Geometry.Operator.gradFun g f x = 0 :=
    DifferentialGeometry.Geometry.Operator.gradFun_const g 0 x
  have hrough : weightedRoughLaplacian0S g f A x = roughLap0SField g A x := by
    unfold weightedRoughLaplacian0S
    dsimp only
    rw [hzero]
    have hz : tensor0SCurry k x (totalNabla0SFun k (LeviCivita g) A x) 0 = 0 := by
      ext v
      rw [tensor0S_curry_apply_cons]
      exact (totalNabla0SFun k (LeviCivita g) A x).map_coord_zero (i := 0) rfl
    rw [hz, sub_zero]
    rfl
  have h := weightedLaplacian_normSq0S g f A x
  let u : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y => normSq0S g y k (A y), normSq0S_smooth g A⟩
  change weightedLaplacian g f u x =
    2 * inner0S g x k (weightedRoughLaplacian0S g f A x) (A x) +
    2 * normSq0S g x (k + 1) (metricNabla0S g A x) at h
  rw [weightedLaplacian_apply, hzero, map_zero, zero_apply, sub_zero, hrough] at h
  exact h

omit [I.Boundaryless] in
/-- Kato's squared-gradient bound for any smooth covariant tensor. -/
theorem gradient_normSq_covariant_tensor_le (g : SmoothRiemannianMetric I M)
    {k : ℕ} (A : Tensor0SField (I := I) (M := M) ∞ k) (x : M) :
    let u := fun y => normSq0S g y k (A y)
    g.inner x (gradientFun g u x) (gradientFun g u x) ≤
      4 * normSq0S g x k (A x) * normSq0S g x (k + 1) (metricNabla0S g A x) := by
  let u := fun y => normSq0S g y k (A y)
  have hu := normSq0S_smooth g A
  have hmc : IsMetricCompatible (metricCov g) g :=
    leviCivitaConnectionOfMetric_isMetricCompatible g
  have hA : TotalNabla0SRealizes k (metricCov g) A (metricNabla0S g A) :=
    totalNabla0S_realizes k (metricCov g) A _
  have h := normSq0S_du_le (metricCov g) g hmc A (metricNabla0S g A) hA
    (duSec u hu) (duSec_realizes u hu) x
  simpa only [u, duSec_apply, normSq0S_eq_inner,
    inner0S_differential1FormFun_pair_eq_grad_inner] using h

end RicciFlow.Geometry.Operator
