import Continuation.SignatureChartConnection.ConnectionForm
import Continuation.SignatureChartConnection.AlongCurve
import Continuation.DiracAlongCurve.AlongCurve

/-! The original chart-defined derivative equals the native Levi-Civita along-curve derivative. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.AlongCurve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem curve_velocity_chart (γ : ℝ → M) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) :
    mfderiv 𝓘(ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1) =
      (trivializationAt E (TangentSpace I) (γ t)).symmL ℝ (γ t)
        (deriv (chartCurve (I := I) (γ t) γ) t) := by
  let e := trivializationAt E (TangentSpace I) (γ t)
  have hc : e.continuousLinearMapAt ℝ (γ t)
      (mfderiv 𝓘(ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1)) =
        deriv (chartCurve (I := I) (γ t) γ) t := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I)
      (x₀ := γ t) (x := γ t) (mem_chart_source H (γ t))]
    change ((mfderiv I 𝓘(ℝ, E) (extChartAt I (γ t)) (γ t)).comp
      (mfderiv 𝓘(ℝ) I γ t)) ((NormedSpace.fromTangentSpace t).symm 1) = _
    rw [← mfderiv_comp t
      (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (γ t))) hγ,
      mfderiv_eq_fderiv]
    rfl
  rw [← hc]
  exact (e.symmL_continuousLinearMapAt
    (FiberBundle.mem_baseSet_trivializationAt' (γ t)) _).symm

/-- The original chart-defined derivative is the derivative of the original metric
connection. The section need not be differentiable for this raw identity. -/
theorem covDerivAlong_eq_native
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hx : extChartAt I (γ t) (γ t) ∈ interior ((extChartAt I (γ t)).target : Set E))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) :
    covDerivAlong g γ V t = (LeviCivita g).derivAlongWithin γ V univ t := by
  unfold covDerivAlong chartCovDerivAlong CovariantDerivative.derivAlongWithin
  dsimp only
  rw [derivWithin_univ, mfderivWithin_univ, curve_velocity_chart γ t hγ,
    LeviCivita_connectionForm_at_center g (γ t) hx]
  rfl

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
