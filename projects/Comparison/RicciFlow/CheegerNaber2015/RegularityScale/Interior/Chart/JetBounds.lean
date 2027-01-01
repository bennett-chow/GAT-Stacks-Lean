/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.ModelBasis
import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelBounds
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Uniform bounds on the harmonic chart metric, its derivative and its connection -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry Operator Tensor.Coordinates Tensor0SBundle Analysis.Spectral.DeTurckCoefficients

/-- Constants for the zeroth and first jets in the fixed coordinate basis. -/
def coordinateMetricBound (n : ℕ) (L : ℝ) := (L * modelBasisBound n) ^ 2
def coordinateInverseBound (n : ℕ) (m : ℝ) := (modelBasisBound n) ^ 2 / m ^ 2
def coordinateJetBound (n : ℕ) := (n : ℝ) ^ 3 * ((1 / 1000 : ℝ) * modelBasisBound n ^ 3)
def coordinateConnectionBound (n : ℕ) (m : ℝ) :=
  (1 / 2 : ℝ) * n * coordinateInverseBound n m * (3 * coordinateJetBound n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M}

theorem IsChart.basis_length_le (h : IsChart g o r φ) {m L : ℝ}
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L)
    (z : coordinateBall n r) (i : ModelIndex n) :
    Real.sqrt (h.coordinateMetric.inner z (modelBasis n i) (modelBasis n i)) ≤
      L * modelBasisBound n := by
  rw [h.coordinateMetric_inner]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg he.upper_nonneg (modelBasisBound_pos n).le, ?_⟩
  apply (he.upper (z : Coordinates n) z.property (modelBasis n i)).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (modelBasis_norm_bounds i).1 2)
    (sq_nonneg _)

theorem IsChart.chartGram_bound (h : IsChart g o r φ) {m L : ℝ}
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L)
    (z : coordinateBall n r) (i j : ModelIndex n) :
    |chartGramMatrix h.coordinateMetric z z i j| ≤ coordinateMetricBound n L := by
  rw [chartGramMatrix_apply, chartBasisVecFiber_coordinateBall, chartBasisVecFiber_coordinateBall]
  exact (Riemannian.abs_inner_le_sqrt_mul_sqrt h.coordinateMetric z _ _).trans <|
    (mul_le_mul (h.basis_length_le he z i) (h.basis_length_le he z j) (Real.sqrt_nonneg _)
      (mul_nonneg he.upper_nonneg (modelBasisBound_pos n).le)).trans_eq (sq _).symm

theorem IsChart.chartGram_derivative_bound (h : IsChart g o r φ)
    (z : coordinateBall n r) (i j k : ModelIndex n) :
    |partialDeriv i (chartGramOnE h.coordinateMetric z j k) (z : Coordinates n)| ≤
      coordinateJetBound n / r := by
  let A := fderiv ℝ (pullbackMetricCoefficients g φ) (z : Coordinates n)
  let b := modelBasis n
  let B := modelBasisBound n
  have hnear := Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds z.property)
    (h.chartGramOnE_eqOn z j k)
  rw [partialDeriv, hnear.fderiv_eq, h.fderiv_coefficient_eq z.property]
  change ‖A (b i) (b j) (b k)‖ ≤ _
  have hA : ‖A‖ ≤ (n : ℝ) ^ 3 * ((1 / 1000 : ℝ) / r) :=
    h.fderiv_pullbackMetricCoefficients_norm_le z.property
  have hAB : 0 ≤ (n : ℝ) ^ 3 * ((1 / 1000 : ℝ) / r) :=
    (norm_nonneg _).trans hA
  have hB : 0 ≤ B := (modelBasisBound_pos n).le
  calc
    _ ≤ ‖A (b i) (b j)‖ * ‖b k‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖A (b i)‖ * ‖b j‖) * ‖b k‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((‖A‖ * ‖b i‖) * ‖b j‖) * ‖b k‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((((n : ℝ) ^ 3 * ((1 / 1000 : ℝ) / r)) * B) * B) * B := by
      gcongr
      · exact (modelBasis_norm_bounds _).1
      · exact (modelBasis_norm_bounds _).1
      · exact (modelBasis_norm_bounds _).1
    _ = _ := by dsimp only [B, coordinateJetBound]; ring

theorem IsChart.christoffel_bound (h : IsChart g o r φ) {m L : ℝ}
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L)
    (z : coordinateBall n r) (i j k : ModelIndex n) :
    |chartChristoffel h.coordinateMetric z i j k (z : Coordinates n)| ≤
      coordinateConnectionBound n m / r := by
  have hi := christoffel_abs_le h.coordinateMetric z (z : Coordinates n) i j k
    (show 0 ≤ coordinateInverseBound n m by unfold coordinateInverseBound; positivity)
    (h.chartInvGram_bound he z k)
    (chartChristoffelBracket_abs_le h.coordinateMetric z (z : Coordinates n)
      (h.chartGram_derivative_bound z) i j)
  apply hi.trans_eq
  rw [show Module.finrank ℝ (Coordinates n) = n from finrank_euclideanSpace_fin]
  dsimp only [coordinateConnectionBound]
  ring

/-- Metric coefficient as a smooth scalar on the coordinate domain, in the
fixed chart basis used by the tensor-coordinate formulas. -/
def IsChart.metricEntry (h : IsChart g o r φ) (i j : ModelIndex n) (z : coordinateBall n r) : ℝ :=
  h.coordinateMetric.inner z (modelBasis n i) (modelBasis n j)

theorem IsChart.chartGramOnE_eq_scalarOnE_metricEntry (h : IsChart g o r φ)
    (z : coordinateBall n r) (i j : ModelIndex n) :
    chartGramOnE h.coordinateMetric z i j = scalarOnE (I := 𝓡 n) z (h.metricEntry i j) := by
  funext y
  simp only [chartGramOnE_def, chartGramMatrix_apply, chartBasisVecFiber_coordinateBall]
  rfl

theorem IsChart.contMDiff_metricEntry (h : IsChart g o r φ) (i j : ModelIndex n) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (h.metricEntry i j) := by
  intro z
  have hs := chartGramMatrix_entry_contMDiffOn h.coordinateMetric z i j
  have hbase := FiberBundle.mem_baseSet_trivializationAt' (F := Coordinates n)
    (E := TangentSpace (𝓡 n)) z
  have ht := hs.contMDiffAt
    ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) z).open_baseSet.mem_nhds hbase)
  change ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (fun x =>
    h.coordinateMetric.inner x (modelBasis n i) (modelBasis n j)) z
  simpa only [chartGramMatrix_apply, chartBasisVecFiber_coordinateBall] using ht

end DifferentialGeometry.HarmonicRadius
