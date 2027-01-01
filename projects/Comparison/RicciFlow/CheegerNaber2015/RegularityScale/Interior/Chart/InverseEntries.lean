/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.CoordinateBounds
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.MixedHarmonicBochner
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

/-! # Uniform scalar Poisson bounds for the inverse metric in harmonic coordinates -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {m L : ℝ}

def IsChart.inverseEntry (h : IsChart g o r φ) (i j : ModelIndex n) (z : coordinateBall n r) : ℝ :=
  h.coordinateMetric.inner z (gradFun h.coordinateMetric (linearCoordinate i) z)
    (gradFun h.coordinateMetric (linearCoordinate j) z)

theorem IsChart.contMDiff_inverseEntry (h : IsChart g o r φ) (i j : ModelIndex n) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (h.inverseEntry i j) :=
  contMDiffOn_univ.mp (contMDiffOn_inner_gradFun h.coordinateMetric isOpen_univ
    (contMDiff_linearCoordinate i).contMDiffOn (contMDiff_linearCoordinate j).contMDiffOn)

theorem IsChart.entries_inverse (h : IsChart g o r φ) (z : coordinateBall n r) :
    let G : Matrix (ModelIndex n) (ModelIndex n) ℝ := fun i j => h.metricEntry i j z
    let A : Matrix (ModelIndex n) (ModelIndex n) ℝ := fun i j => h.inverseEntry i j z
    G * A = 1 ∧ A * G = 1 := by
  have hzz : extChartAt (𝓡 n) z z = (z : Coordinates n) := rfl
  constructor <;> ext i j
  · change (∑ a, h.metricEntry i a z * h.inverseEntry a j z) = if i = j then 1 else 0
    have hh := (chartInvGramOnE_metricInverseInBasis h.coordinateMetric z i j).2
    simpa only [IsChart.inverseEntry, h.inner_grad_linearCoordinate, IsChart.metricEntry,
      centeredChartTangentBasis_coordinateBall, hzz] using hh
  · change (∑ a, h.inverseEntry i a z * h.metricEntry a j z) = if i = j then 1 else 0
    have hh := (chartInvGramOnE_metricInverseInBasis h.coordinateMetric z i j).1
    simpa only [IsChart.inverseEntry, h.inner_grad_linearCoordinate, IsChart.metricEntry,
      centeredChartTangentBasis_coordinateBall, hzz] using hh

def coordinateInverseGradientBound (n : ℕ) (m : ℝ) :=
  2 * coordinateHessianBound n m * Real.sqrt (coordinateInverseBound n m)

def coordinateInverseLaplacianBound (n : ℕ) (m N : ℝ) :=
  2 * coordinateHessianBound n m ^ 2 + 2 * N * coordinateInverseBound n m

theorem IsChart.grad_inverseEntry_bound (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L) (z : coordinateBall n r)
    (i j : ModelIndex n) :
    Real.sqrt (normGradSqFun h.coordinateMetric (h.inverseEntry i j) z) ≤
      coordinateInverseGradientBound n m / r := by
  let q := h.coordinateMetric
  let H := coordinateHessianBound n m
  let K := coordinateInverseBound n m
  have hp (a b : ModelIndex n) : Real.sqrt (normSq0S q z 2 (hessTensorAt q
      (linearCoordinate a) z)) * Real.sqrt (normGradSqFun q (linearCoordinate b) z) ≤
      (H / r) * Real.sqrt K := mul_le_mul (h.hess_linearCoordinate_bound he z a)
    (h.grad_linearCoordinate_bound he z b) (Real.sqrt_nonneg _)
    (div_nonneg (coordinateHessianBound_nonneg _ _) h.radius_pos.le)
  have hh := sqrt_inner_gradFun_pairing_le_of_contMDiffOn q isOpen_univ (mem_univ z)
    (contMDiff_linearCoordinate i).contMDiffOn (contMDiff_linearCoordinate j).contMDiffOn
  exact hh.trans ((add_le_add (hp i j) (hp j i)).trans_eq (by
    dsimp only [coordinateInverseGradientBound, H, K]; ring))

theorem IsChart.abs_ricci_param_le (h : IsChart g o r φ) (z : coordinateBall n r) {N : ℝ}
    (hRic : Real.sqrt (normSq0S g (φ z) 2 (metricRicciAt g (φ z))) ≤ N)
    (v w : TangentSpace (𝓡 n) z) :
    |ricciTensor h.coordinateMetric z v w| ≤ N *
      (Real.sqrt (h.coordinateMetric.inner z v v) *
        Real.sqrt (h.coordinateMetric.inner z w w)) := by
  rw [h.ricci_param, h.coordinateMetric_inner z v v, h.coordinateMetric_inner z w w,
    ← metricRicciAt_apply_eq_ricciTensor]
  have hh := abs_apply_le_norm0S g (φ z) 2 (metricRicciAt g (φ z))
    (vec2 (I := 𝓡 n) (x := φ z) (mfderiv (𝓡 n) (𝓡 n) φ (z : Coordinates n) v)
      (mfderiv (𝓡 n) (𝓡 n) φ (z : Coordinates n) w))
  simp only [Fin.prod_univ_two, vec2] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hRic (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)))

theorem IsChart.laplacian_inverseEntry_bound [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ (Coordinates n))] (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L) (hr : r ≤ 1)
    (z : coordinateBall n r) {N : ℝ}
    (hRic : Real.sqrt (normSq0S g (φ z) 2 (metricRicciAt g (φ z))) ≤ N) (i j : ModelIndex n) :
    |laplacian (LeviCivita h.coordinateMetric) h.coordinateMetric (h.inverseEntry i j) z| ≤
      coordinateInverseLaplacianBound n m N / r ^ 2 := by
  let q := h.coordinateMetric
  let H := coordinateHessianBound n m
  let K := coordinateInverseBound n m
  have hK : 0 ≤ K := coordinateInverseBound_nonneg n m
  have hH : 0 ≤ H / r := div_nonneg (coordinateHessianBound_nonneg _ _) h.radius_pos.le
  have hN : 0 ≤ N := (Real.sqrt_nonneg _).trans hRic
  have hHs := (abs_inner0S_le q z 2 (hessTensorAt q (linearCoordinate i) z)
    (hessTensorAt q (linearCoordinate j) z)).trans
    (mul_le_mul (h.hess_linearCoordinate_bound he z i) (h.hess_linearCoordinate_bound he z j)
      (Real.sqrt_nonneg _) hH)
  have hRs := (h.abs_ricci_param_le z hRic (gradFun q (linearCoordinate i) z)
    (gradFun q (linearCoordinate j) z)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (h.grad_linearCoordinate_bound he z i) (h.grad_linearCoordinate_bound he z j)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hN)
  rw [Real.mul_self_sqrt hK] at hRs
  unfold IsChart.inverseEntry
  rw [laplacian_inner_gradFun_eq_of_contMDiffOn_harmonic q isOpen_univ
    (contMDiff_linearCoordinate i).contMDiffOn (contMDiff_linearCoordinate j).contMDiffOn
    (fun y _ => h.harmonic_linearCoordinate i y) (fun y _ => h.harmonic_linearCoordinate j y)
    (mem_univ z)]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  apply (add_le_add (mul_le_mul_of_nonneg_left hHs (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hRs (by norm_num : (0 : ℝ) ≤ 2))).trans
  change 2 * (H / r * (H / r)) + 2 * (N * K) ≤ (2 * H ^ 2 + 2 * N * K) / r ^ 2
  rw [add_div]
  apply add_le_add (le_of_eq (by ring)) _
  apply (le_div_iff₀ (sq_pos_of_pos h.radius_pos)).mpr
  nlinarith [mul_le_mul_of_nonneg_left (show r ^ 2 ≤ 1 by nlinarith [h.radius_pos])
    (mul_nonneg hN hK)]

end DifferentialGeometry.HarmonicRadius
