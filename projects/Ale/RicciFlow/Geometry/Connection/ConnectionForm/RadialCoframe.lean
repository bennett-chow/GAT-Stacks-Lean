/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ConnectionForm.CoframeCurvature
import RicciFlow.Geometry.Connection.ConnectionForm.RadialGauge
import RicciFlow.Geometry.Connection.ParallelTransport.RadialFrame

/-! # Curvature control of actual radial coframes

The same coframe is constructed by actual parallel transport, identified with
the actual curvature operator, and estimated by the radial integral formula.
The two base-vector norms below are coordinate norms; the input and output
fiber norms are those of the given Riemannian bundle. Geometric applications
must supply the base metric-comparison estimate separately.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : E → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V]

/-- An actual radial coframe satisfies the curvature bound with factor `1/2`.
No derivative of curvature occurs. -/
theorem norm_coframeCoefficients_le_of_radial_curvature
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [hcov : ContMDiffCovariantDerivative cov ∞]
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F)
    (hq : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)))
    {U : Set E} (hU : IsOpen U)
    (hrad : ∀ x ∈ U, cov.coframeConnectionForm (IP := 𝓘(ℝ, E)) q x
      ((NormedSpace.fromTangentSpace x).symm x) = 0)
    {K : ℝ} (hK : 0 ≤ K)
    (hR : ∀ p ∈ U, ∀ X Y : E, ∀ z : V p,
      ‖riemannOp cov p ((NormedSpace.fromTangentSpace p).symm X)
        ((NormedSpace.fromTangentSpace p).symm Y) z‖ ≤ K * ‖X‖ * ‖Y‖ * ‖z‖)
    (x : E) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    ‖cov.coframeCoefficients q x‖ ≤ (K / 2) * ‖x‖ := by
  apply norm_connectionForm_le_of_curvature_bound hU
    ((cov.contDiff_coframeCoefficients hcov q hq).of_le (by simp)).contDiffOn
    (fun p hp => by simp [coframeCoefficients, hrad p hp]) hK
    (fun p hp X Y u => ?_) x hseg
  rw [cov.coframeCoefficients_curvature q hq]
  simpa only [LinearIsometryEquiv.norm_map] using hR p hp X Y ((q p).symm u)

/-- From a smooth metric connection and an actual curvature bound on a coordinate
ball, construct a smooth radial coframe with controlled connection coefficients.
The initial coframe and the bounded coefficient field are the same witness. -/
theorem IsMetricCompatible.exists_radial_coframe_with_bound
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hmetric : cov.IsMetricCompatible)
    [hcov : ContMDiffCovariantDerivative cov ∞] (q0 : V (0 : E) ≃ₗᵢ[ℝ] F)
    {r K : ℝ} (hK : 0 ≤ K)
    (hR : ∀ p ∈ Metric.ball (0 : E) r, ∀ X Y : E, ∀ z : V p,
      ‖riemannOp cov p ((NormedSpace.fromTangentSpace p).symm X)
        ((NormedSpace.fromTangentSpace p).symm Y) z‖ ≤ K * ‖X‖ * ‖Y‖ * ‖z‖) :
    ∃ q : ∀ x : E, V x ≃ₗᵢ[ℝ] F,
      q 0 = q0 ∧
      (∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, (q x).symm w⟩ : TotalSpace F V))) ∧
      (∀ x, cov.coframeConnectionForm (IP := 𝓘(ℝ, E)) q x
        ((NormedSpace.fromTangentSpace x).symm x) = 0) ∧
      ∀ x ∈ Metric.ball (0 : E) r, ‖cov.coframeCoefficients q x‖ ≤ (K / 2) * ‖x‖ := by
  obtain ⟨q, hq0, hq, _, hrad⟩ := hmetric.exists_smooth_radial_coframe hcov q0
  refine ⟨q, hq0, hq, hrad, fun x hx => ?_⟩
  apply cov.norm_coframeCoefficients_le_of_radial_curvature q hq Metric.isOpen_ball
    (fun y _ => hrad y) hK hR x
  intro t ht
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt
    (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

end CovariantDerivative
