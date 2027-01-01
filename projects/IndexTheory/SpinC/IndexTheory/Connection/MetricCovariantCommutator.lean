import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Formula
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection

/-! # Ricci commutation for actual metric tensor derivatives -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- The commutator of the actual iterated Levi–Civita derivative is the
curvature action on covariant tensors, in every rank. -/
theorem metricNabla0S_commutator {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (x : M) (X Y : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    metricNabla0S g (metricNabla0S g A) x (Fin.cons X (Fin.cons Y v)) -
      metricNabla0S g (metricNabla0S g A) x (Fin.cons Y (Fin.cons X v)) =
      curvatureAction0SAt (metricRm13 g) (A x) X Y v := by
  have hreal : Nabla20SRealizesAt s (metricCov g) A (metricNabla0S g A) x
      (metricNabla0S g (metricNabla0S g A) x) := by
    constructor
    · intro y V w
      exact totalNabla0SFun_apply_section s (metricCov g) V A y w
    · intro V w
      exact totalNabla0SFun_apply_section (s + 1) (metricCov g) V
        (metricNabla0S g A) x w
  have htor : (metricCov g).torsion x = 0 := by
    exact congrFun (LeviCivita_torsion_eq_zero g) x
  exact tensor0S_ricciIdentity_of_torsionFree (metricCov g)
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one g)
    (metricRm13 g) A (metricNabla0S g A) (A x) (metricNabla0S g A x)
    (metricNabla0S g (metricNabla0S g A) x)
    (metricCurvatureSections g).rm13Realizes rfl rfl hreal htor X Y v

end IndexTheory
