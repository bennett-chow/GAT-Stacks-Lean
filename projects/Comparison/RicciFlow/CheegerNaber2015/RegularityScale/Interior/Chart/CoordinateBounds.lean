/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.LinearCoordinates
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.TensorBounds

/-! # Invariant derivative bounds for harmonic coordinate functions -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Tensor.Coordinates
  Geometry.Curvature Tensor0SBundle

def coordinateHessianBound (n : ℕ) (m : ℝ) :=
  (n : ℝ) ^ 2 * coordinateInverseBound n m * coordinateConnectionBound n m

theorem coordinateInverseBound_nonneg (n : ℕ) (m : ℝ) : 0 ≤ coordinateInverseBound n m :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem coordinateJetBound_nonneg (n : ℕ) : 0 ≤ coordinateJetBound n := by
  have := (modelBasisBound_pos n).le
  unfold coordinateJetBound
  positivity

theorem coordinateConnectionBound_nonneg (n : ℕ) (m : ℝ) : 0 ≤ coordinateConnectionBound n m := by
  have := coordinateInverseBound_nonneg n m
  have := coordinateJetBound_nonneg n
  unfold coordinateConnectionBound
  positivity

theorem coordinateHessianBound_nonneg (n : ℕ) (m : ℝ) : 0 ≤ coordinateHessianBound n m := by
  have := coordinateInverseBound_nonneg n m
  have := coordinateConnectionBound_nonneg n m
  unfold coordinateHessianBound
  positivity

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {m L : ℝ}

theorem IsChart.grad_linearCoordinate_bound (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L) (z : coordinateBall n r)
    (i : ModelIndex n) :
    Real.sqrt (normGradSqFun h.coordinateMetric (linearCoordinate i) z) ≤
      Real.sqrt (coordinateInverseBound n m) := by
  apply Real.sqrt_le_sqrt
  rw [normGradSqFun_def, h.inner_grad_linearCoordinate]
  exact (le_abs_self _).trans (h.chartInvGram_bound he z i i)

theorem IsChart.hess_linearCoordinate_bound (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L) (z : coordinateBall n r)
    (i : ModelIndex n) :
    Real.sqrt (normSq0S h.coordinateMetric z 2 (hessTensorAt h.coordinateMetric
      (linearCoordinate i) z)) ≤ coordinateHessianBound n m / r := by
  let F := linearCoordinate (r := r) i
  let q := h.coordinateMetric
  let b := centeredChartTangentBasis (I := 𝓡 n) z
  let T := hessTensorAt q F z
  let K := coordinateInverseBound n m
  let D := coordinateConnectionBound n m
  have hKD : 0 ≤ D / r := div_nonneg (coordinateConnectionBound_nonneg n m) h.radius_pos.le
  have hT (j : Fin 2 → ModelIndex n) : |T (fun k => b (j k))| ≤ D / r := by
    have hv : (fun k => b (j k)) = vec2 (I := 𝓡 n) (x := z) (b (j 0)) (b (j 1)) := by
      funext k
      fin_cases k <;> rfl
    rw [hv]
    change |hessTensorAt q F z (vec2 (b (j 0)) (b (j 1)))| ≤ _
    rw [hessTensorAt_apply]
    change |hessFun q F z (centeredChartTangentBasis (I := 𝓡 n) z (j 0))
      (centeredChartTangentBasis (I := 𝓡 n) z (j 1))| ≤ _
    rw [hessFun_basis_apply, h.hessian_linearCoordinate z i (j 0) (j 1), abs_neg]
    exact h.christoffel_bound he z _ _ _
  have hh := normSq0S_le_of_chart_component_bounds q b (chartInvGramOnE_metricInverseInBasis q z)
    T (coordinateInverseBound_nonneg n m) hKD (h.chartInvGram_bound he z) hT
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg (coordinateHessianBound_nonneg n m) h.radius_pos.le, hh.trans_eq ?_⟩
  simp only [Fintype.card_fin, finrank_euclideanSpace_fin]
  dsimp only [coordinateHessianBound, D, K]
  ring

end DifferentialGeometry.HarmonicRadius
