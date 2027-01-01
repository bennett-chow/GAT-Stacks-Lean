/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # Pullback of the defects in a closed-flow splitting coordinate -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff

namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F G} [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [T2Space M] [T2Space N]

/-- A time-slice local diffeomorphism preserves both scalar splitting defects
for the pulled metric and the actual pulled coordinate, even between distinct model spaces. -/
theorem closedLine_splitting_defects_localPull
    (g : SmoothRiemannianMetric J N) (e : M → N) (he : IsLocalDiffeomorph I J ∞ e)
    (f : C^∞⟮J, N; ℝ⟯) (x : M) :
    let m := localPullMetric g e he
    |normGradSqFun m (f ∘ e) x - 1| = |normGradSqFun g f (e x) - 1| ∧
      normSq0S m x 2 (hessTensorAt m (f ∘ e) x) =
        normSq0S g (e x) 2 (hessTensorAt g f (e x)) := by
  classical
  intro m
  refine ⟨congrArg (fun a : ℝ => |a - 1|)
    (normGradSqFun_localPull g e he f x (f.contMDiff.mdifferentiable (by simp) _)), ?_⟩
  obtain ⟨b, hb⟩ := exists_orthonormal_basis m x
  let D := he.mfderivToContinuousLinearEquiv (by simp) x
  let b' := b.map D.toLinearEquiv
  have heval (i) : b' i = mfderiv I J e x (b i) := by
    change (b.map D.toLinearEquiv) i = _
    rw [Module.Basis.map_apply]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace J (e x) => L (b i))
      (he.mfderivToContinuousLinearEquiv_coe (by simp) (x := x))
  have hb' (i j) : g.inner (e x) (b' i) (b' j) = if i = j then (1 : ℝ) else 0 := by
    rw [heval, heval, ← localPullMetric_inner g e he x]
    exact hb i j
  have hi : MetricInverseInBasis m x b identityInvMetric := by
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using
      metricInverseInBasis_of_orthonormal m b hb i j
  have hi' : MetricInverseInBasis g (e x) b' identityInvMetric := by
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using
      metricInverseInBasis_of_orthonormal g b' hb' i j
  rw [normSq0S_identity_eq_sum_sq m x 2 b hi, normSq0S_identity_eq_sum_sq g (e x) 2 b' hi']
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  rw [component0S_apply, component0S_apply]
  have h₁ : vec2 (I := I) (b (s 0)) (b (s 1)) = fun j => b (s j) := by
    funext j
    fin_cases j <;> rfl
  have h₂ : vec2 (I := J) (b' (s 0)) (b' (s 1)) = fun j => b' (s j) := by
    funext j
    fin_cases j <;> rfl
  rw [← h₁, ← h₂, hessTensorAt_apply, hessTensorAt_apply, heval, heval]
  exact hessFun_localPull g e he f x _ _

end RicciFlow.VolumeDichotomy
