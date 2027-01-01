/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Operator.CovariantTensor

/-! # Canonical Hessian and intrinsic orthonormal tensor coordinates -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Expand any covariant tensor slot in an actual orthonormal basis. -/
theorem tensor0S_apply_slot_orthonormal (g : SmoothRiemannianMetric I M)
    {n s : ℕ} (x : M) (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (T : Tensor0SSpace (𝕜 := ℝ) (I := I) s x)
    (slots : Fin s → TangentSpace I x) (r : Fin s) (z : TangentSpace I x) :
    T (Function.update slots r z) = ∑ d : Fin n,
      g.inner x z (basis d) * T (Function.update slots r (basis d)) := by
  classical
  have hr (d : Fin n) : basis.repr z d = g.inner x z (basis d) := by
    rw [basis_repr_eq_sum_inv_inner g x basis
      (fun i j => if i = j then (1 : ℝ) else 0)
      (metricInverseInBasis_of_orthonormal g basis horth)]
    simp
  conv_lhs => rw [← basis.sum_repr z]
  change T.toMultilinearMap (Function.update slots r
    (∑ d : Fin n, basis.repr z d • basis d)) = _
  rw [MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MultilinearMap.map_update_smul, hr, smul_eq_mul]
  rfl

/-- The canonical derivative of the actual differential is the intrinsic Hessian. -/
theorem metricNabla_differential_eq_hessFun [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) (v w : TangentSpace I x) :
    metricNabla0S g (duSec u hu) x (vec2 v w) = hessFun g u x v w := by
  change hessianSec (LeviCivita g) (metricCov_smooth g)
    u hu x (vec2 v w) = _
  rw [hessSec_inner_cov (LeviCivita g)
    (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) u hu x v w,
    hessFun_eq_cov_grad g hu x v w]
  rfl

end RicciFlow.Geometry.Operator
