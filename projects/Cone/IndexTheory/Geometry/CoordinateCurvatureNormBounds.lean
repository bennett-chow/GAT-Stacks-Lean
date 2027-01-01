import IndexTheory.Geometry.TensorComponentNormBounds
import IndexTheory.Geometry.MetricGramMatrix
import IndexTheory.Geometry.CurvatureEuclideanCoefficients

/-! # Intrinsic curvature norms from the actual Euclidean coordinate curvature -/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The full intrinsic squared Riemann norm is bounded using the actual
coordinate curvature and the same metric and inverse-metric coefficients. -/
theorem normSq_metricRm04At_le_of_coordinate_bounds
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (x : U) {A G Q : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hQ : 0 ≤ Q)
    (hinv : ∀ i j : Fin (Module.finrank ℝ E), |chartInvGramOnE g x i j x| ≤ A)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      |metricCoefficientsOnOpen U g x (chartModelBasis E i) (chartModelBasis E j)| ≤ G)
    (hRm : ∀ i j k l : Fin (Module.finrank ℝ E),
      |chartRiemannTensor g x i j k l x| ≤ Q) :
    normSq0S g x 4 (metricRm04At g x) ≤
      (Module.finrank ℝ E : ℝ) ^ 10 * A ^ 4 * G ^ 2 * Q ^ 2 := by
  classical
  let b := centeredChartTangentBasis (I := 𝓘(ℝ,E)) x
  have hb (i) : b i = chartModelBasis E i := by
    rw [show b i = chartBasisVecFiber (I := 𝓘(ℝ,E)) x i x from
      (chartBasisVecFiber_self x i).symm]
    simp only [chartBasisVecFiber,symmL_opens_model]
    rfl
  have hmatrix : Matrix.of (fun i j => g.inner x (b i) (b j)) = chartGramMatrix g x x := by
    ext i j
    rw [chartGramMatrix_apply]
    simp only [chartBasisVecFiber_self]
    rfl
  have hi : MetricInverseInBasis g x b
      (fun i j => chartInvGramOnE g x i j x) := by
    have hh := metricInverseInBasis_matrix_inv g x b
    dsimp only at hh
    simpa only [hmatrix,chartInvGramOnE_def,extChartAt_opens_symm_apply,
      chartInvGramMatrix] using hh
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hcomp (v : Fin 4 → Fin (Module.finrank ℝ E)) :
      |metricRm04At g x (fun a => b (v a))| ≤ n * Q * G := by
    have hv : (fun a => b (v a)) = vec4
        (chartModelBasis E (v 0)) (chartModelBasis E (v 1))
        (chartModelBasis E (v 2)) (chartModelBasis E (v 3)) := by
      funext a
      fin_cases a <;> simp [hb,vec4] <;> rfl
    rw [hv,metricRm04At_onOpen_eq_sum_chartRiemannTensor]
    calc
      _ ≤ ∑ l, |chartRiemannTensor g x (v 2) (v 0) (v 1) l (x : E) *
          metricCoefficientsOnOpen U g x (chartModelBasis E (v 3)) (chartModelBasis E l)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin (Module.finrank ℝ E), Q*G := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        exact mul_le_mul (hRm _ _ _ _) (hgram _ _) (abs_nonneg _) hQ
      _ = n * Q * G := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,n]
        ring
  have h := normSq0S_le_of_component_bounds g x 4 b _ hi (metricRm04At g x)
    hA (by positivity : 0 ≤ n*Q*G) hinv hcomp
  refine h.trans_eq ?_
  simp only [Fintype.card_fin]
  dsimp only [n]
  ring

end IndexTheory
