import Continuation.SignatureCoordinateNaturality.Naturality
import Continuation.SignatureCoordinateNaturality.Jacobian
import Continuation.SignatureCoefficientAgreement.Agreement

/-! Actual exponential coefficients in arbitrary fixed tangent and initial form frames. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

/-- In any fixed tangent and form frames, the actual exponential's normalized-density
recursion agrees with the original radial coefficients near the center. The inverse chart
and transport need agree only as germs; no Jacobian agreement is supplied as a premise. -/
theorem bundleHeatCoefficientInCoordinates_framed_eventuallyEq_radialHeatCoefficient
    (g : SmoothRiemannianMetric I M) (p : M) (L : E ≃L[ℝ] E)
    (A : (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
    (T : ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (Ψ : M → E) (hΨ : L ∘ Ψ =ᶠ[𝓝 p] normalChartAt g p)
    (hT : ∀ᶠ q in 𝓝 p, ∀ a, T q a = radialTransportAlternatingSection g p (A a) q)
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) :
    ∀ᶠ q in 𝓝 p,
      bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
        (metricTwoFormCurvaturePotential g) (expMap g p ∘ L) Ψ
        (normalizedParamDensity g (expMap g p ∘ L)) T a n q =
      radialHeatCoefficientSection g p n (A a) q := by
  let Φ := expMap g p ∘ L
  let J := normalizedParamDensity g Φ
  let T' := fun q => A.symm.trans (T q)
  have hΦ : Φ ∘ L.symm = expMap g p := by
    funext v
    exact congrArg (expMap g p) (L.apply_symm_apply v)
  have hJ : J ∘ L.symm =ᶠ[𝓝 (0 : E)] normalJacobian g p := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) (expMapC2Radius_pos g p)] with v hv
    have hn : ‖L (L.symm v)‖ < expMapC2Radius g p := by
      simpa only [L.apply_symm_apply, Metric.mem_ball, dist_zero_right] using hv
    simpa only [Function.comp_apply, L.apply_symm_apply] using
      normalizedParamDensity_expMap_comp_eq_normalJacobian g p L hn
  have hTcomp : (fun q => A.trans (T' q)) = T := by
    funext q
    apply ContinuousLinearEquiv.ext
    funext b
    exact congrArg (T q) (A.symm_apply_apply b)
  have hT' : ∀ᶠ q in 𝓝 p, ∀ b, T' q b = radialTransportAlternatingSection g p b q := by
    filter_upwards [hT] with q hq
    intro b
    change T q (A.symm b) = _
    rw [hq, A.apply_symm_apply]
  have hcoord := bundleHeatCoefficientInCoordinates_comp_linearEquiv g
    ((LeviCivita g).alternating 2) (metricTwoFormCurvaturePotential g)
    Φ Ψ J T a L.symm.toLinearEquiv n
  change bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) (Φ ∘ L.symm) (L ∘ Ψ) (J ∘ L.symm) T a n =
      bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
        (metricTwoFormCurvaturePotential g) Φ Ψ J T a n at hcoord
  rw [hΦ] at hcoord
  have hframe := bundleHeatCoefficientInCoordinates_change_initial_frame g
    ((LeviCivita g).alternating 2) (metricTwoFormCurvaturePotential g)
    (expMap g p) (L ∘ Ψ) (J ∘ L.symm) T' A a n
  erw [hTcomp] at hframe
  have hrad := bundleHeatCoefficientInCoordinates_eventuallyEq_radialHeatCoefficient g p T'
    (expMap g p) (L ∘ Ψ) (J ∘ L.symm) Filter.EventuallyEq.rfl hΨ hJ hT' (A a) n
  filter_upwards [hrad] with q hq
  exact (congrFun hcoord.symm q).trans ((congrFun hframe q).trans hq)

end IndexTheory
