/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # The actual soliton defect on an original tangent comparison chart -/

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

omit [I.Boundaryless] [J.Boundaryless] [SigmaCompactSpace M] [SigmaCompactSpace N]
  [T2Space N] in
/-- A local metric pullback between possibly different model spaces preserves
the norm of tensors which agree on all spatial slots of the comparison map. -/
theorem closedChart_normSq_tensor_localPull
    (g : SmoothRiemannianMetric J N) (e : M → N) (he : IsLocalDiffeomorph I J ∞ e)
    (x : M) (r : ℕ) (A : Tensor0SSpace (I := I) r x) (B : Tensor0SSpace (I := J) r (e x))
    (hAB : ∀ v : Fin r → TangentSpace I x, A v = B (fun j => mfderiv I J e x (v j))) :
    normSq0S (localPullMetric g e he) x r A = normSq0S g (e x) r B := by
  classical
  let m := localPullMetric g e he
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
  rw [normSq0S_identity_eq_sum_sq m x r b hi, normSq0S_identity_eq_sum_sq g (e x) r b' hi']
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  rw [component0S_apply, component0S_apply]
  exact (hAB (fun i => b (s i))).trans (congrArg (fun v => B v) (funext fun i => (heval _).symm))

/-- The complete shrinking gradient-soliton tensor, with its same physical
coefficient, has exactly the closed-row norm on a local comparison embedding. -/
theorem closedTangent_soliton_tensor_norm_localPull
    (g : SmoothRiemannianMetric J N) (e : M → N) (he : IsLocalDiffeomorph I J ∞ e)
    (f : C^∞⟮J, N; ℝ⟯) (x : M) (a : ℝ) :
    let m := localPullMetric g e he
    normSq0S m x 2 (metricRicciAt m x + hessTensorAt m (f ∘ e) x - a • metricTensor0S m x) =
      normSq0S g (e x) 2
        (metricRicciAt g (e x) + hessTensorAt g f (e x) - a • metricTensor0S g (e x)) := by
  intro m
  apply closedChart_normSq_tensor_localPull
  intro v
  let w (j : Fin 2) := mfderiv I J e x (v j)
  have hv : v = vec2 (I := I) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
  have hw : w = vec2 (I := J) (w 0) (w 1) := by funext i; fin_cases i <;> rfl
  change (metricRicciAt m x + hessTensorAt m (f ∘ e) x - a • metricTensor0S m x) v =
    (metricRicciAt g (e x) + hessTensorAt g f (e x) - a • metricTensor0S g (e x)) w
  conv_lhs => rw [hv]
  conv_rhs => rw [hw]
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
    smul_eq_mul, metricRicciAt_apply_eq_ricciTensor, hessTensorAt_apply, metricTensor0S_apply]
  rw [ricciTensor_localPullMetric g e he, hessFun_localPull g e he f, localPullMetric_inner]
  rfl

end RicciFlow.VolumeDichotomy
