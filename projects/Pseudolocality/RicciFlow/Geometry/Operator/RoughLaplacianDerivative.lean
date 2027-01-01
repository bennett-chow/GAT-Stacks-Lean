/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.CovariantTensor

/-! # Canonical rough Laplacians and their derivatives in an orthonormal basis -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual rough Laplacian is the orthonormal trace of the same
canonical second covariant derivative. -/
theorem roughLap0SField_apply_orthonormal (g : SmoothRiemannianMetric I M)
    {n s : ℕ} (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (x : M) (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (tail : Fin s → TangentSpace I x) :
    roughLap0SField g A x tail = ∑ e : Fin n,
      metricNabla0S g (metricNabla0S g A) x
        (Fin.cons (basis e) (Fin.cons (basis e) tail)) := by
  classical
  rw [roughLap0SField_apply, roughLap0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g basis
      (fun i j => if i = j then (1 : ℝ) else 0)
      (metricInverseInBasis_of_orthonormal g basis horth)]
  simp only [metricTrace0S2InBasis, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- Differentiating the actual rough Laplacian traces the last two derivative
slots of the same canonical third derivative. -/
theorem metricNabla0S_roughLap_apply_orthonormal (g : SmoothRiemannianMetric I M)
    {n s : ℕ} (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (x : M) (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (v : TangentSpace I x) (tail : Fin s → TangentSpace I x) :
    metricNabla0S g (roughLap0SField g A) x (Fin.cons v tail) = ∑ e : Fin n,
      metricNabla0S g (metricNabla0S g (metricNabla0S g A)) x
        (Fin.cons v (Fin.cons (basis e) (Fin.cons (basis e) tail))) := by
  classical
  have h := nabla_metricTraceFirstTwo0S (metricCov g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g)
    (metricNabla0S g (metricNabla0S g A)) basis
    (fun i j => if i = j then (1 : ℝ) else 0)
    (metricInverseInBasis_of_orthonormal g basis horth) v tail
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  exact h

end RicciFlow.Geometry.Operator
