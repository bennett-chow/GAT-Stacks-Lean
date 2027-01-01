import Continuation.DiracPontryagin.ConnectionRegularity
import Continuation.SpinCCompatibility.Donor.LeviCivitaProducer
import Continuation.DiracNativeRadialGauge.CurvatureComparison
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-! Curvature of the literal finite-basis Levi-Civita connection. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original finite-basis connection of a smooth metric is smooth. -/
instance instContMDiffCovariantDerivativeLeviCivita (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞ := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply CovariantDerivative.ContMDiffCovariantDerivative.congr
    (cov := CovariantDerivative.leviCivitaConnection I M) inferInstance
  intro σ x hσ
  exact (LeviCivita_eq_current_on_differentiable g σ x hσ).symm

/-- The original and current Levi-Civita constructions have the same curvature tensor
for the same metric, although their values on nondifferentiable fields are unconstrained. -/
theorem LeviCivita_curvatureTensor_eq [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (LeviCivita g).curvatureTensor x =
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply CovariantDerivative.curvatureTensor_congr
  intro σ hσ y
  exact LeviCivita_eq_current_on_differentiable g σ y (hσ.mdifferentiable (by simp) y)

/-- The original intrinsic curvature operator computes the current tensor of the
same metric, with the ordered pair and tangent vectors unchanged. -/
theorem riemannOp_LeviCivita_eq_curvatureTensor [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M) (u v w : TangentSpace I x) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    Curvature.riemannOp (LeviCivita g) x u v w =
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v w := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [Curvature.riemannOp_eq_curvatureTensor, LeviCivita_curvatureTensor_eq]

end DifferentialGeometry.Geometry.Connection
