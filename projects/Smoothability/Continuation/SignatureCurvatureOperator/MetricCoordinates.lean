import Continuation.SignatureOriginalCurvature.MetricCoordinates
import Continuation.SignatureTwoFormCoordinates.WedgeCoordinates4
import Continuation.SignatureCurvatureOperator.OrthonormalContraction

/-! # Coordinates of the metric curvature operator on actual two-forms

The existing two-form curvature operator has the sectional-curvature
normalization: constant sectional curvature `k` gives `k` times the identity.
Its matrix in the increasing wedge coordinates is the same matrix already
constructed from the actual Levi–Civita curvature for Chern–Gauss–Bonnet.
-/

noncomputable section

namespace IndexTheory.MetricCurvature4

open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open CurvatureCoordinates4

private theorem half_contraction_twoFormValue (a b : Fin 6 → ℝ) :
    (-1 / 2 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4,
      -twoFormValue a i j * twoFormValue b i j) = ∑ p : Fin 6, a p * b p := by
  simp [Fin.sum_univ_succ, twoFormValue]
  ring

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M]
  [T2Space M]

private local instance (y : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) y) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup y
private local instance (y : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) y) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace y

/-- The canonical metric curvature operator acts by the curvature matrix in
the six increasing-pair coordinates of an orthonormal basis. -/
theorem curvatureOperatorEndomorphismAt_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α : TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormCoordinates
        (curvatureOperatorEndomorphismAt g x
          ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ α) b =
      Matrix.mulVec (matrix (coefficients g x b)) (twoFormCoordinates α b) := by
  have hα (i j : Fin 4) :
      α ![b i, b j] = twoFormValue (twoFormCoordinates α b) i j := by
    exact (twoFormValue_reconstruct (fun i j => α ![b i, b j])
      (fun i j => twoForm_swap α (b j) (b i)) i j).symm
  have hRm (i j k l : Fin 4) :
      metricRm04At g x ![b i, b j, b k, b l] =
        -tensor (coefficients g x b) i j k l := by
    rw [tensor_coefficients, frameTensor_eq_neg]
    simp only [neg_neg]
    congr 1
    funext a
    fin_cases a <;> rfl
  have hrow (p : Fin 6) (i j : Fin 4) :
      tensor (coefficients g x b) i j (pairLeft p) (pairRight p) =
        twoFormValue (matrix (coefficients g x b) p) i j := by
    rw [tensor_pair_swap]
    simp only [tensor, twoFormValue_pair]
  funext p
  change curvatureOperatorEndomorphismAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ α
      ![b (pairLeft p), b (pairRight p)] = _
  rw [curvatureOperatorEndomorphismAt_apply_orthonormal g x b hON]
  simp_rw [hRm, hα, hrow]
  exact half_contraction_twoFormValue (matrix (coefficients g x b) p)
    (twoFormCoordinates α b)

end IndexTheory.MetricCurvature4
