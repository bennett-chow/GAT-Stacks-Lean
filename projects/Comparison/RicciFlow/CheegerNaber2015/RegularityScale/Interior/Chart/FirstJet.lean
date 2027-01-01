/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.CoefficientOscillation
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.CoordinateMetric
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients

/-! # Coordinate-independent bounds on the first metric jet in a harmonic chart -/

noncomputable section
open Set Manifold Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry

variable {n : ℕ}

theorem norm_linearMap_le_of_single_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Coordinates n →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : Fin n, ‖A (EuclideanSpace.single i 1)‖ ≤ C) : ‖A‖ ≤ n * C := by
  apply A.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg n) hC)
  intro v
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply, mul_ite]
  calc
    _ = ‖∑ i : Fin n, v i • A (EuclideanSpace.single i 1)‖ := by
      exact congrArg norm ((congrArg A hv).trans (by simp))
    _ ≤ ∑ i : Fin n, ‖v i • A (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖v‖ * C := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

variable {F V W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem fderiv_apply_fixed {a : F → V →L[ℝ] W} {x : F}
    (ha : DifferentiableAt ℝ a x) (v : V) (d : F) :
    fderiv ℝ (fun y => a y v) x d = fderiv ℝ a x d v := by
  rw [fderiv_clm_apply ha (differentiableAt_const _)]
  simp [ContinuousLinearMap.flip_apply]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M}

theorem IsChart.fderiv_coefficient_eq (h : IsChart g o r φ)
    {z : Coordinates n} (hz : z ∈ Metric.ball 0 r) (v w d : Coordinates n) :
    fderiv ℝ (fun y => pullbackMetricCoefficients g φ y v w) z d =
      fderiv ℝ (pullbackMetricCoefficients g φ) z d v w := by
  have hm := ((contDiffOn_pullback_metric_coefficients g Metric.isOpen_ball h.smooth).contDiffAt
    (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_apply_fixed (hm.clm_apply (differentiableAt_const _)), fderiv_apply_fixed hm]

/-- Full trilinear operator bound from the printed bounds on the n³ components. -/
theorem IsChart.fderiv_pullbackMetricCoefficients_norm_le (h : IsChart g o r φ)
    {z : Coordinates n} (hz : z ∈ Metric.ball 0 r) :
    ‖fderiv ℝ (pullbackMetricCoefficients g φ) z‖ ≤ (n : ℝ) ^ 3 * ((1 / 1000 : ℝ) / r) := by
  let C := (1 / 1000 : ℝ) / r
  have hC : 0 ≤ C := div_nonneg (by norm_num) h.radius_pos.le
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have h (i j k : Fin n) : ‖fderiv ℝ (pullbackMetricCoefficients g φ) z
      (EuclideanSpace.single k 1) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ C := by
    rw [← h.fderiv_coefficient_eq hz, Real.norm_eq_abs]
    change |fderiv ℝ (coefficient g φ i j) z (EuclideanSpace.single k 1)| ≤ C
    exact (le_div_iff₀ h.radius_pos).mpr (by rw [mul_comm]; exact h.derivative_bound hz i j k)
  have h₁ (k i : Fin n) := norm_linearMap_le_of_single_bound
    ((fderiv ℝ (pullbackMetricCoefficients g φ) z (EuclideanSpace.single k 1))
      (EuclideanSpace.single i 1)) hC (fun j => h i j k)
  have h₂ (k : Fin n) := norm_linearMap_le_of_single_bound
    (fderiv ℝ (pullbackMetricCoefficients g φ) z (EuclideanSpace.single k 1))
    (mul_nonneg hN hC) (h₁ k)
  have hh := norm_linearMap_le_of_single_bound (fderiv ℝ (pullbackMetricCoefficients g φ) z)
    (mul_nonneg hN (mul_nonneg hN hC)) h₂
  exact hh.trans_eq (by dsimp only [C]; ring)

end DifferentialGeometry.HarmonicRadius
