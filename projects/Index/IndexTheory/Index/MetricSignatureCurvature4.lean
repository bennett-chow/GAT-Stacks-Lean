import IndexTheory.Index.SignatureCurvature4
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge

/-!
# Levi-Civita curvature in the four-dimensional signature coordinates

The PC/GC standard tensor has slots `Rm(X,Y,Z,W) = g(W,R(X,Y)Z)`.
The signature model instead has output indices first:
`Rᵢⱼₖₗ = g(eᵢ,R(eₖ,eₗ)eⱼ) = -Rm(eᵢ,eⱼ,eₖ,eₗ)`.
This file proves that conversion from the genuine metric curvature producer,
including the algebraic symmetries, rather than assuming curvature coordinates.
No differential Weitzenbock formula or heat expansion is asserted here.
-/

noncomputable section

namespace IndexTheory.Index.MetricSignatureCurvature4

open scoped BigOperators Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open SignatureCurvature4 TwoFormRepresentation4
open IndexTheory.CurvatureCoordinates4 (Coefficients matrix scalar fullTensorNormSq ricciNormSq)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section Algebraic
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Convert the upstream standard slots to the output-first signature slots. -/
def algebraicCoefficients (B : V → V → V → V → ℝ) (e : Fin 4 → V) : Coefficients :=
  tensorCoordinates (fun i j k l => -B (e i) (e j) (e k) (e l))

/-- Reconstruction, including the necessary minus sign, for an actual algebraic
curvature form. Its symmetries are supplied by the existing upstream predicate. -/
theorem curvatureTensor_algebraicCoefficients
    {B : V → V → V → V → ℝ} (hB : IsAlgCurvForm B) (e : Fin 4 → V) :
    curvatureTensor (algebraicCoefficients B e) =
      (fun i j k l => -B (e i) (e j) (e k) (e l)) := by
  apply curvatureTensor_tensorCoordinates
  · intro i j k l
    simpa using congrArg Neg.neg (hB.anti_first (e j) (e i) (e k) (e l))
  · intro i j k l
    simpa using congrArg Neg.neg (hB.anti_last (e i) (e j) (e l) (e k))
  · intro i j k l
    exact congrArg Neg.neg (hB.pair_swap _ _ _ _)
  · intro i j k l
    have hb := hB.bianchi (e i) (e j) (e k) (e l)
    have hp := hB.pair_swap (e i) (e l) (e j) (e k)
    have ha := hB.anti_last (e i) (e k) (e l) (e j)
    have ha' := hB.anti_first (e i) (e k) (e j) (e l)
    linarith

/-- The same conversion expressed as a permutation of the standard slots. -/
theorem curvatureTensor_algebraicCoefficients_slots
    {B : V → V → V → V → ℝ} (hB : IsAlgCurvForm B) (e : Fin 4 → V)
    (i j k l : Fin 4) :
    curvatureTensor (algebraicCoefficients B e) i j k l =
      B (e k) (e l) (e j) (e i) := by
  rw [curvatureTensor_algebraicCoefficients hB]
  rw [hB.pair_swap (e k) (e l) (e j) (e i), hB.anti_first]

/-- The six by six matrix is exactly the increasing-pair evaluation matrix. -/
theorem matrix_algebraicCoefficients
    {B : V → V → V → V → ℝ} (hB : IsAlgCurvForm B) (e : Fin 4 → V)
    (p q : Fin 6) :
    matrix (algebraicCoefficients B e) p q =
      -B (e (pairFirst p)) (e (pairSecond p))
        (e (pairFirst q)) (e (pairSecond q)) := by
  have h := congrFun (congrFun (congrFun (congrFun
    (curvatureTensor_algebraicCoefficients hB e) (pairFirst p)) (pairSecond p))
      (pairFirst q)) (pairSecond q)
  fin_cases p <;> fin_cases q <;> simpa [curvatureTensor, skewMatrix, pairFirst, pairSecond] using h

end Algebraic

/-- The twenty-coordinate full tensor norm counts both orders of both skew pairs. -/
theorem fullTensorNormSq_eq_four_matrix_sum (c : Coefficients) :
    fullTensorNormSq c = 4 * ∑ p, ∑ q, (matrix c p q) ^ 2 := by
  simp [fullTensorNormSq, matrix, Fin.sum_univ_succ]
  ring

private theorem skewMatrix_sum_sq (v : Fin 6 → ℝ) :
    (∑ i, ∑ j, (skewMatrix v i j) ^ 2) = 2 * ∑ p, (v p) ^ 2 := by
  simp [skewMatrix, Fin.sum_univ_succ]
  ring

private theorem sum_four_swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    _ = ∑ i, ∑ k, ∑ l, ∑ j, f i j k l := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]

/-- Full tensor squared norm as an actual ordered four-index sum. -/
theorem fullTensorNormSq_eq_tensor_sum (c : Coefficients) :
    fullTensorNormSq c = ∑ i, ∑ j, ∑ k, ∑ l, (curvatureTensor c i j k l) ^ 2 := by
  have hsum : (∑ k : Fin 4, ∑ l : Fin 4, ∑ p : Fin 6,
      (skewMatrix (matrix c p) k l) ^ 2) =
      ∑ p : Fin 6, ∑ k : Fin 4, ∑ l : Fin 4, (skewMatrix (matrix c p) k l) ^ 2 := by
    calc
      _ = ∑ k : Fin 4, ∑ p : Fin 6, ∑ l : Fin 4,
          (skewMatrix (matrix c p) k l) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  symm
  calc
    _ = ∑ k, ∑ l, ∑ i, ∑ j, (curvatureTensor c i j k l) ^ 2 := sum_four_swap _
    _ = ∑ k, ∑ l, 2 * ∑ p, (skewMatrix (matrix c p) k l) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      exact skewMatrix_sum_sq (fun p => skewMatrix (matrix c p) k l)
    _ = 2 * ∑ k, ∑ l, ∑ p, (skewMatrix (matrix c p) k l) ^ 2 := by
      simp only [Finset.mul_sum]
    _ = 2 * ∑ p, ∑ k, ∑ l, (skewMatrix (matrix c p) k l) ^ 2 := congrArg (2 * ·) hsum
    _ = 4 * ∑ p, ∑ q, (matrix c p q) ^ 2 := by
      simp_rw [skewMatrix_sum_sq]
      rw [← Finset.mul_sum]
      ring
    _ = fullTensorNormSq c := (fullTensorNormSq_eq_four_matrix_sum c).symm

/-- The existing Ricci norm polynomial is the squared Hilbert--Schmidt norm. -/
theorem ricciNormSq_eq_sum (c : Coefficients) :
    ricciNormSq c = ∑ i, ∑ j, (ricci c i j) ^ 2 := by
  simp [ricciNormSq, ricci, Fin.sum_univ_succ]
  ring

section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The actual Levi-Civita curvature coefficients in any four-vector family.
Metric orthonormality is required only for contraction identities below. -/
def coefficients (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin 4 → TangentSpace I x) : Coefficients :=
  algebraicCoefficients (metricRm04StandardAt g x) e

/-- The upstream genuine Levi-Civita producer supplies every algebraic symmetry. -/
theorem metricRm_isAlgCurvForm (g : SmoothRiemannianMetric I M) (x : M) :
    IsAlgCurvForm (metricRm04StandardAt g x) := by
  exact mem_algebraicCurvatureTensorSubmodule.mp
    (metricAlgebraicCurvatureTensorAt g x).property

/-- The full tensor is reconstructed from the actual metric curvature. -/
theorem curvatureTensor_coefficients (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin 4 → TangentSpace I x) :
    curvatureTensor (coefficients g x e) =
      (fun i j k l => -metricRm04StandardAt g x (e i) (e j) (e k) (e l)) :=
  curvatureTensor_algebraicCoefficients (metricRm_isAlgCurvForm g x) e

/-- Increasing-pair entries of the genuine metric curvature, with explicit sign. -/
theorem matrix_coefficients (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin 4 → TangentSpace I x) (p q : Fin 6) :
    matrix (coefficients g x e) p q =
      -metricRm04StandardAt g x (e (pairFirst p)) (e (pairSecond p))
        (e (pairFirst q)) (e (pairSecond q)) :=
  matrix_algebraicCoefficients (metricRm_isAlgCurvForm g x) e p q

/-- Output-first slots of the genuine Levi-Civita tensor. -/
theorem curvatureTensor_coefficients_slots (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin 4 → TangentSpace I x) (i j k l : Fin 4) :
    curvatureTensor (coefficients g x e) i j k l =
      metricRm04StandardAt g x (e k) (e l) (e j) (e i) :=
  curvatureTensor_algebraicCoefficients_slots (metricRm_isAlgCurvForm g x) e i j k l

variable [BoundarylessManifold I M] [I.Boundaryless]

/-- The coordinate tensor is the actual Levi-Civita curvature endomorphism paired
with the metric. This fixes the sign of its induced two-form and spin actions. -/
theorem curvatureTensor_coefficients_eq_inner_riemannOp
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin 4 → TangentSpace I x) (i j k l : Fin 4) :
    curvatureTensor (coefficients g x e) i j k l =
      g.inner x (e i) (riemannOp (LeviCivita g) x (e k) (e l) (e j)) := by
  rw [curvatureTensor_coefficients_slots, rm04_eq_inner_riem]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [BoundarylessManifold I M] [I.Boundaryless] in
/-- Coordinates in a metric-orthonormal basis are metric pairings. -/
theorem basis_repr_eq_inner (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v : TangentSpace I x) (i : Fin 4) :
    e.repr v i = g.inner x (e i) v := by
  classical
  calc
    e.repr v i = ∑ j, e.repr v j * g.inner x (e i) (e j) := by simp [horth]
    _ = g.inner x (e i) (∑ j, e.repr v j • e j) := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    _ = g.inner x (e i) v := by rw [e.sum_repr]

/-- The actual Levi-Civita endomorphism has the model's tangent curvature matrix
in every metric-orthonormal basis. -/
theorem tangentCurvature_coefficients_eq_toMatrix
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (i j : Fin 4) :
    tangentCurvature (coefficients g x e) i j =
      LinearMap.toMatrix e e ((riemannOp (LeviCivita g) x (e i) (e j)).toLinearMap) := by
  ext a b
  rw [LinearMap.toMatrix_apply, basis_repr_eq_inner g x e horth]
  exact curvatureTensor_coefficients_eq_inner_riemannOp g x e a b i j

/-- The coordinate Ricci contraction is the genuine metric Ricci tensor. -/
theorem ricci_coefficients (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (i j : Fin 4) :
    ricci (coefficients g x e) i j = ricciTensor g x (e i) (e j) := by
  rw [ricci_eq_contraction, ricciTensor_apply,
    LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [basis_repr_eq_inner g x e horth, ricciEndo_apply,
    curvatureTensor_coefficients]
  change -metricRm04StandardAt g x (e k) (e i) (e k) (e j) = _
  rw [(metricRm_isAlgCurvForm g x).anti_last (e k) (e i) (e k) (e j),
    neg_neg, rm04_eq_inner_riem]

/-- The same Ricci identification with the existing covariant tensor producer. -/
theorem ricci_coefficients_eq_metricRicciAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (i j : Fin 4) :
    ricci (coefficients g x e) i j = metricRicciAt g x (vec2 (e i) (e j)) := by
  rw [ricci_coefficients g x e horth, metricRicciAt_apply_eq_ricciTensor]

/-- The scalar in the signature model is exactly the genuine metric scalar
curvature in a metric-orthonormal four-frame. -/
theorem scalar_coefficients (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    scalar (coefficients g x e) = metricScalarAt g x := by
  classical
  rw [scalar_eq_trace_ricci, metricScalarAt_def,
    DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis g e
      (fun i j => if i = j then 1 else 0)
      (metricInverseInBasis_of_orthonormal g e horth)]
  simp only [Matrix.trace, Matrix.diag_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl (fun i _ => ricci_coefficients_eq_metricRicciAt g x e horth i i)

omit [BoundarylessManifold I M] [I.Boundaryless] in
/-- Genuine metric full curvature norm, with all four ordered tensor slots.
In particular it is four times the six by six operator squared norm. -/
theorem fullTensorNormSq_coefficients
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    fullTensorNormSq (coefficients g x e) = normSq0S g x 4 (metricRm04At g x) := by
  rw [normSq0S_identity_eq_sum_sq g x 4 e
    (metricInverseInBasis_identity_of_orthonormal g e horth)]
  have heval (slots : Fin 4 → Fin 4) :
      component0S e (metricRm04At g x) slots =
        -curvatureTensor (coefficients g x e) (slots 0) (slots 1) (slots 2) (slots 3) := by
    rw [curvatureTensor_coefficients]
    simp only [neg_neg, component0S_apply, metricRm04StandardAt_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  simp_rw [heval, neg_sq]
  simp only [sum_fin_succ_fun 3, sum_fin_succ_fun 2, sum_fin_succ_fun 1,
    sum_fin_one_fun]
  rw [fullTensorNormSq_eq_tensor_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rfl

/-- The Ricci polynomial is the norm of the actual metric Ricci tensor. -/
theorem ricciNormSq_coefficients
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ricciNormSq (coefficients g x e) = normSq0S g x 2 (metricRicciAt g x) := by
  rw [normSq0S_identity_eq_sum_sq g x 2 e
    (metricInverseInBasis_identity_of_orthonormal g e horth), ricciNormSq_eq_sum]
  simp only [sum_fin_succ_fun 1, sum_fin_one_fun]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ricci_coefficients_eq_metricRicciAt g x e horth, component0S_apply]
  congr 2
  funext a
  fin_cases a <;> rfl

end Metric
end IndexTheory.Index.MetricSignatureCurvature4
