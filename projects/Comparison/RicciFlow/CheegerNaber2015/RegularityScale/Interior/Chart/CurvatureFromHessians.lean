/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.JetBounds
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian

/-! # Pointwise reduction of curvature to the Hessians of the individual metric entries -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Geometry Connection Operator Curvature Tensor.Coordinates Tensor0SBundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M}

def IsChart.entryHessianSum (h : IsChart g o r φ) (z : coordinateBall n r) : ℝ :=
  ∑ l : ModelIndex n, ∑ j : ModelIndex n,
    Real.sqrt (normSq0S h.coordinateMetric z 2
      (hessTensorAt h.coordinateMetric (h.metricEntry l j) z))

theorem IsChart.entryHessianSum_nonneg (h : IsChart g o r φ) (z : coordinateBall n r) :
    0 ≤ h.entryHessianSum z := by unfold IsChart.entryHessianSum; positivity

theorem IsChart.chartGram_second_derivative_le (h : IsChart g o r φ) {m L : ℝ}
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L)
    (z : coordinateBall n r) (i j l t : ModelIndex n) :
    |partialDeriv i (partialDeriv j (chartGramOnE h.coordinateMetric z l t)) (z : Coordinates n)| ≤
      coordinateMetricBound n L * h.entryHessianSum z +
        n * (coordinateConnectionBound n m / r) * (coordinateJetBound n / r) := by
  let q := h.coordinateMetric
  let F := h.metricEntry l t
  let B := modelBasisBound n
  let b := modelBasis n
  let H := Real.sqrt (normSq0S q z 2 (hessTensorAt q F z))
  have hH : H ≤ h.entryHessianSum z := by
    apply (Finset.single_le_sum (s := Finset.univ) (f := fun j' : ModelIndex n =>
      Real.sqrt (normSq0S q z 2 (hessTensorAt q (h.metricEntry l j') z)))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ t)).trans
    unfold IsChart.entryHessianSum
    exact Finset.single_le_sum (f := fun a : ModelIndex n => ∑ j : ModelIndex n,
      Real.sqrt (normSq0S q z 2 (hessTensorAt q (h.metricEntry a j) z)))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ l)
  have hh : |chartHessianTensor q z F i j z| ≤ coordinateMetricBound n L * h.entryHessianSum z := by
    have hb := abs_apply_le_norm0S q z 2 (hessTensorAt q F z) (vec2 (I := 𝓡 n) (x := z) (b i) (b j))
    rw [hessTensorAt_apply q F z (b i) (b j)] at hb
    have hbas := hessFun_basis_apply q F z i j
    simp only [centeredChartTangentBasis_coordinateBall] at hbas
    rw [hbas] at hb
    simp only [Fin.prod_univ_two, vec2] at hb
    apply hb.trans
    change H * (_ * _) ≤ _ * _
    rw [mul_comm (coordinateMetricBound n L)]
    apply mul_le_mul hH _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (h.entryHessianSum_nonneg z)
    exact (mul_le_mul (h.basis_length_le he z i) (h.basis_length_le he z j) (Real.sqrt_nonneg _)
      (mul_nonneg he.upper_nonneg (modelBasisBound_pos n).le)).trans_eq (sq _).symm
  have hC : 0 ≤ coordinateConnectionBound n m / r := by
    unfold coordinateConnectionBound coordinateInverseBound coordinateJetBound
    have := h.radius_pos
    have := (modelBasisBound_pos n).le
    positivity
  have heq := h.chartGramOnE_eq_scalarOnE_metricEntry z l t
  have hsum : |∑ k, chartChristoffel q z i j k (z : Coordinates n) *
      partialDeriv k (chartGramOnE q z l t) (z : Coordinates n)| ≤
      n * (coordinateConnectionBound n m / r) * (coordinateJetBound n / r) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k : ModelIndex n, (coordinateConnectionBound n m / r) *
          (coordinateJetBound n / r) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (h.christoffel_bound he z i j k) (h.chartGram_derivative_bound z k l t)
          (abs_nonneg _) hC
      _ = _ := by simp [ModelIndex, Coordinates]; ring
  rw [chartHessianTensor_def, chartIteratedPartialDeriv_def, ← heq] at hh
  let a := partialDeriv i (partialDeriv j (chartGramOnE q z l t)) (z : Coordinates n)
  let c := ∑ k, chartChristoffel q z i j k (z : Coordinates n) *
    partialDeriv k (chartGramOnE q z l t) (z : Coordinates n)
  change |a - c| ≤ _ at hh
  change |c| ≤ _ at hsum
  change |a| ≤ _
  exact (show |a| ≤ |a - c| + |c| by simpa using abs_add_le (a - c) c).trans
    (add_le_add hh hsum)

/-- Explicit coefficients for the zeroth and Hessian terms in (7.15). -/
def curvatureJetRemainder (n : ℕ) (m L : ℝ) :=
  let K := coordinateInverseBound n m
  let C₀ := coordinateMetricBound n L
  let J := coordinateJetBound n
  let D := coordinateConnectionBound n m
  (n : ℝ) ^ 5 * K ^ 2 * C₀ *
    (24 * (n : ℝ) ^ 3 * K ^ 2 * J ^ 2 + 6 * n * K * ((n : ℝ) * D * J))

def curvatureHessianFactor (n : ℕ) (m L : ℝ) :=
  (n : ℝ) ^ 5 * (coordinateInverseBound n m) ^ 2 * coordinateMetricBound n L *
    (6 * n * coordinateInverseBound n m * coordinateMetricBound n L)

theorem IsChart.curvature_le_entryHessianSum (h : IsChart g o r φ) {m L : ℝ}
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L) (z : coordinateBall n r) :
    riemannCurvatureNorm g (φ z) ≤ curvatureJetRemainder n m L / r ^ 2 +
      curvatureHessianFactor n m L * h.entryHessianSum z := by
  let C₀ := coordinateMetricBound n L
  let J := coordinateJetBound n
  let D := coordinateConnectionBound n m
  let K := coordinateInverseBound n m
  have h₀ : 0 ≤ C₀ := sq_nonneg _
  have hJ : 0 ≤ J := by
    dsimp [J, coordinateJetBound]
    have := (modelBasisBound_pos n).le
    positivity
  have hK : 0 ≤ K := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD : 0 ≤ D := by
    change 0 ≤ (1 / 2 : ℝ) * n * K * (3 * J)
    positivity
  have hh := riemannCurvatureNorm_le_of_chart_jet_bounds h.coordinateMetric z h₀
    (div_nonneg hJ h.radius_pos.le) (add_nonneg (mul_nonneg h₀ (h.entryHessianSum_nonneg z))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (div_nonneg hD h.radius_pos.le))
        (div_nonneg hJ h.radius_pos.le))) hK (h.chartGram_bound he z)
    (h.chartGram_derivative_bound z) (h.chartGram_second_derivative_le he z)
    (h.chartInvGram_bound he z)
  rw [← h.coordinateMetric_curvature z]
  apply hh.trans_eq
  dsimp only [curvatureJetRemainder, curvatureHessianFactor, C₀, J, D, K]
  rw [show Module.finrank ℝ (Coordinates n) = n from finrank_euclideanSpace_fin]
  ring

end DifferentialGeometry.HarmonicRadius
