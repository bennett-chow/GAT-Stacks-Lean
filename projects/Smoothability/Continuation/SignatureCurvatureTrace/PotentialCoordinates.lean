import Continuation.SignatureCurvaturePotential.All
import Continuation.SignatureScalarCurvature.ScalarCoordinates
import Continuation.SignatureTwoFormCoordinates.All
import Continuation.SignatureCurvatureAlgebra.All

/-! The actual heat-sign curvature potential in the original six wedge coordinates. -/
noncomputable section
open scoped Manifold ContDiff BigOperators Matrix
open Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature ContinuousAlternatingMap
namespace IndexTheory.MetricCurvature4
open CurvatureCoordinates4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite

private theorem potential_tensor_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (p q : Fin 6) :
    metricTwoFormCurvaturePotentialTensor g x
      ![b (pairLeft q), b (pairRight q), b (pairLeft p), b (pairRight p)] =
      negativeWeitzenbockMatrix (coefficients g x b) p q := by
  have hRm (i j k l : Fin 4) : metricRm04At g x ![b i, b j, b k, b l] =
      -tensor (coefficients g x b) i j k l := by
    rw [tensor_coefficients, frameTensor_eq_neg, neg_neg]
    congr 1
    funext a
    fin_cases a <;> rfl
  have hv (u v : TangentSpace 𝓘(ℝ, Euclidean4) x) : vec2 u v = ![u, v] := by
    funext i
    fin_cases i <;> rfl
  have hRic (i j : Fin 4) : metricRicciAt g x ![b i, b j] =
      ricciMatrix (coefficients g x b) i j := by
    rw [ricciMatrix]
    simp_rw [tensor_coefficients]
    simpa only [hv] using metricRicciAt_eq_frame_contraction g x b hON i j
  change -2 * metricRm04 g x _ -
    kulkarniNomizuField (metricRicci g) (metricTensorField g) x _ = _
  simp only [kulkarniNomizuField_apply, metricRm04_apply, metricRicci_apply,
    metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    hRm, hRic, hON]
  fin_cases p <;> fin_cases q <;>
    simp [pairLeft, pairRight, tensor, twoFormValue, negativeWeitzenbockMatrix,
      twoFormActionMatrix, matrix, ricciMatrix_eq] <;> ring

/-- The actual negative geometric potential acts by the negative Weitzenbock matrix.
No orientation is needed for this full operator identity. -/
theorem negative_twoFormCurvaturePotential_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (a : TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormCoordinates (-(metricTwoFormCurvaturePotential g x a)) b =
      negativeWeitzenbockMatrix (coefficients g x b) *ᵥ twoFormCoordinates a b := by
  have hbasis (p q : Fin 6) :
      -(metricTwoFormCurvaturePotential g x
        (elementaryCovector b.cDualBasis ![pairLeft q, pairRight q])
        ![b (pairLeft p), b (pairRight p)]) =
      negativeWeitzenbockMatrix (coefficients g x b) p q := by
    change -(curvatureOperatorEndomorphismAt g x
      ⟨metricTwoFormCurvaturePotentialTensor g x, metricTwoFormCurvaturePotentialTensor_mem g x⟩
      (elementaryCovector b.cDualBasis ![pairLeft q, pairRight q])
      ![b (pairLeft p), b (pairRight p)]) = _
    rw [curvatureOperatorEndomorphismAt_elementaryCovector_apply g x b hON, neg_neg]
    exact potential_tensor_coordinates g x b hON p q
  have ha := twoFormOfCoordinates_coordinates b a
  funext p
  change -(metricTwoFormCurvaturePotential g x a ![b (pairLeft p), b (pairRight p)]) = _
  conv_lhs => rw [← ha]
  simp only [twoFormOfCoordinates, _root_.map_sum, _root_.map_smul,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ← Finset.sum_neg_distrib, ← mul_neg, hbasis]
  change (∑ q, twoFormCoordinates a b q * negativeWeitzenbockMatrix (coefficients g x b) p q) = _
  simp only [Matrix.mulVec, dotProduct, mul_comm]

/-- Coordinate conjugation identifies the actual heat-sign potential with its matrix. -/
theorem negative_twoFormCurvaturePotential_conj_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    (twoFormCoordinatesEquiv b).conj (-(metricTwoFormCurvaturePotential g x).toLinearMap) =
      (negativeWeitzenbockMatrix (coefficients g x b)).toLin' := by
  apply LinearMap.ext
  intro a
  change twoFormCoordinates
    (-(metricTwoFormCurvaturePotential g x ((twoFormCoordinatesEquiv b).symm a))) b = _
  rw [negative_twoFormCurvaturePotential_coordinates g x b hON]
  change negativeWeitzenbockMatrix (coefficients g x b) *ᵥ
    ((twoFormCoordinatesEquiv b) ((twoFormCoordinatesEquiv b).symm a)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end IndexTheory.MetricCurvature4
