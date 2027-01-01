import Continuation.SignaturePontryaginCoordinates.FrameTrace
import Continuation.SignatureOriginalCurvature.All
import Continuation.SignatureCurvatureAlgebra.All

/-! Curvature traces and the Pontryagin coefficient of the original metric curvature. -/

noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
open CurvatureCoordinates4 MetricCurvature4

private def pairTrace (c : Coefficients) (k l m n : Fin 4) : ℝ :=
  -∑ i : Fin 4, ∑ j : Fin 4, tensor c i j k l * tensor c i j m n

private theorem pairTrace_combination (c : Coefficients) :
    pairTrace c 0 1 2 3 - pairTrace c 0 2 1 3 + pairTrace c 0 3 1 2 =
      -Matrix.trace (hodgeStarMatrix * (matrix c * matrix c)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp [pairTrace, tensor, twoFormValue, Fin.sum_univ_succ, hodgeStarMatrix, matrix]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

omit [T2Space M] in
private theorem repr_eq_inner (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace 𝓘(ℝ, Euclidean4) x) (i : Fin 4) :
    b.repr v i = g.inner x v (b i) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := congrArg ((g.inner x).flip (b i)) (b.sum_repr v)
  simpa only [_root_.map_sum, _root_.map_smul, ContinuousLinearMap.flip_apply, hON,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using h

private theorem toMatrix_riemannOp (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (k l i j : Fin 4) :
    LinearMap.toMatrix b b (riemannOp (LeviCivita g) x (b k) (b l)).toLinearMap i j =
      tensor (coefficients g x b) i j k l := by
  rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, repr_eq_inner g x b hON,
    tensor_coefficients, frameTensor, DifferentialGeometry.Geometry.Curvature.metricRm04At_inner]

/-- Each curvature trace in an orthonormal basis, in curvature-tensor coordinates. -/
private theorem trace_riemannOp_comp (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (k l m n : Fin 4) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
        ((riemannOp (LeviCivita g) x (b k) (b l)).toLinearMap.comp
          (riemannOp (LeviCivita g) x (b m) (b n)).toLinearMap) =
      pairTrace (coefficients g x b) k l m n := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, toMatrix_riemannOp g x b hON]
  have h : ∀ i j : Fin 4, tensor (coefficients g x b) i j k l *
      tensor (coefficients g x b) j i m n =
      -(tensor (coefficients g x b) i j k l * tensor (coefficients g x b) i j m n) :=
    fun i j => by rw [tensor_skew_first (coefficients g x b) j i m n, mul_neg]
  simp only [h, Finset.sum_neg_distrib, pairTrace]

/-- In an orthonormal basis, `tr(R(bₖ,bₗ) ∘ R(bₘ,bₙ)) = -Σᵢⱼ Rᵢⱼₖₗ Rᵢⱼₘₙ`, with the
repository's curvature coordinates `Rᵢⱼₖₗ = ⟨R(bₖ,bₗ)bⱼ,bᵢ⟩`. -/
theorem trace_riemannOp_comp_eq_tensor_sum (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (k l m n : Fin 4) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
        ((riemannOp (LeviCivita g) x (b k) (b l)).toLinearMap.comp
          (riemannOp (LeviCivita g) x (b m) (b n)).toLinearMap) =
      -∑ i : Fin 4, ∑ j : Fin 4, tensor (coefficients g x b) i j k l *
        tensor (coefficients g x b) i j m n :=
  trace_riemannOp_comp g x b hON k l m n

/-- The original Pontryagin coefficient in an orthonormal frame. -/
theorem pontryaginFormAt_apply_basis_eq_hodge_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    pontryaginFormAt g x b =
      Matrix.trace (hodgeStarMatrix * (matrix (coefficients g x b) *
        matrix (coefficients g x b))) / (4 * Real.pi ^ 2) := by
  rw [pontryaginFormAt_apply_frame, trace_riemannOp_comp g x b hON,
    trace_riemannOp_comp g x b hON, trace_riemannOp_comp g x b hON,
    pairTrace_combination]
  ring

open scoped Matrix.Norms.Frobenius in
/-- The same coefficient in normalized positive and negative Hodge curvature blocks. -/
theorem pontryaginFormAt_apply_basis_eq_weyl_norm
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    pontryaginFormAt g x b =
      (‖selfDualWeylBlock (coefficients g x b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g x b)‖ ^ 2) / (4 * Real.pi ^ 2) := by
  rw [pontryaginFormAt_apply_basis_eq_hodge_trace g x b hON,
    trace_hodgeStar_matrix_sq_eq_weyl_norm]

end IndexTheory
