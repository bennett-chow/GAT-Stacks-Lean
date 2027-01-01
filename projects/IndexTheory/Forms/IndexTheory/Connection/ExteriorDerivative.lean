import DifferentialGeometry.Geometry.Connection.ConnectionForm.Curvature

/-! # Exterior covariant differentiation in a trivialization -/

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exterior covariant derivative of a bundle-valued one-form in a trivialization. -/
def connectionFormExteriorDerivative
    (A : V → V →L[ℝ] E →L[ℝ] E) (η : V → V →L[ℝ] E)
    (x X Y : V) : E :=
  fderiv ℝ (fun y => η y Y) x X - fderiv ℝ (fun y => η y X) x Y +
    A x X (η x Y) - A x Y (η x X)

/-- The covariant differential of a section in the same trivialization. -/
def connectionFormDifferential (A : V → V →L[ℝ] E →L[ℝ] E)
    (s : V → E) (x : V) : V →L[ℝ] E :=
  fderiv ℝ s x + (A x).flip (s x)

@[simp]
theorem connectionFormDifferential_apply
    (A : V → V →L[ℝ] E →L[ℝ] E) (s : V → E) (x X : V) :
    connectionFormDifferential A s x X = connectionFormCovDeriv A s X x := rfl

/-- The square of the covariant differential is the actual curvature action. -/
theorem connectionFormExteriorDerivative_differential
    {A : V → V →L[ℝ] E →L[ℝ] E} {s : V → E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hs : ContDiffAt ℝ 2 s x) (X Y : V) :
    connectionFormExteriorDerivative A (connectionFormDifferential A s) x X Y =
      connectionFormCurvature A x X Y (s x) := by
  have h := connectionFormCovDeriv_commutator hA hs X Y
  rw [← h]
  simp only [connectionFormExteriorDerivative, connectionFormDifferential_apply]
  unfold connectionFormCovDeriv
  abel

end DifferentialGeometry.Geometry.Connection
