/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.MetricPoisson
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian

/-! # Differential operators on a fixed Euclidean harmonic-coordinate ball -/

noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Tensor.Coordinates
  Tensor0SBundle

variable {n : ℕ} {r : ℝ}

/-- Extension by zero is used only to give Euclidean derivatives a common
domain. On the open parameter ball this is the original scalar. -/
def parameterScalar (f : coordinateBall n r → ℝ) (y : Coordinates n) : ℝ := by
  classical
  exact if hy : y ∈ ball 0 r then f ⟨y, hy⟩ else 0

@[simp] theorem parameterScalar_apply (f : coordinateBall n r → ℝ) (y : coordinateBall n r) :
    parameterScalar f (y : Coordinates n) = f y := by
  simp [parameterScalar, show (y : Coordinates n) ∈ ball 0 r from y.property]

theorem contDiffOn_parameterScalar {f : coordinateBall n r → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) : ContDiffOn ℝ ∞ (parameterScalar f) (ball 0 r) := by
  rw [← contMDiffOn_iff_contDiffOn]
  intro y hy
  let z : coordinateBall n r := ⟨y, hy⟩
  have he : (fun w : coordinateBall n r => parameterScalar f (w : Coordinates n)) = f :=
    funext (parameterScalar_apply f)
  have ha : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (fun w : coordinateBall n r => parameterScalar f w) z := by
    rw [he]; exact hf z
  exact (contMDiffAt_subtype_iff.mp ha).contMDiffWithinAt

theorem scalarOnE_eq_parameterScalar (z : coordinateBall n r) (f : coordinateBall n r → ℝ) :
    EqOn (scalarOnE (I := 𝓡 n) z f) (parameterScalar f) (ball 0 r) := by
  intro y hy
  let w : coordinateBall n r := ⟨y, hy⟩
  have hh := extChartAt_opens_symm_apply (coordinateBall n r) z w
  change (extChartAt (𝓡 n) z).symm y = w at hh
  rw [scalarOnE_def, hh]
  exact (parameterScalar_apply f w).symm

theorem partialDeriv_eqOn {f h : Coordinates n → ℝ} (hh : EqOn f h (ball 0 r))
    (i : ModelIndex n) : EqOn (partialDeriv i f) (partialDeriv i h) (ball 0 r) := by
  intro y hy
  rw [partialDeriv, partialDeriv,
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hh).fderiv_eq]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M}
    {m L : ℝ}

omit [SigmaCompactSpace M] in
theorem IsChart.chartInvGramMatrix_eq_inverseEntry (h : IsChart g o r φ) (z : coordinateBall n r)
    (i j : ModelIndex n) :
    chartInvGramMatrix h.coordinateMetric z z i j = h.inverseEntry i j z := by
  rw [IsChart.inverseEntry, h.inner_grad_linearCoordinate, chartInvGramOnE_def]
  change _ = chartInvGramMatrix h.coordinateMetric z
    ((extChartAt (𝓡 n) z).symm (extChartAt (𝓡 n) z z)) i j
  rw [(extChartAt (𝓡 n) z).left_inv (mem_extChartAt_source z)]

/-- The harmonic coordinate equations kill the contracted Christoffel symbols. -/
theorem IsChart.contracted_christoffel_eq_zero (h : IsChart g o r φ) (z : coordinateBall n r)
    (k : ModelIndex n) :
    ∑ i : ModelIndex n, ∑ j : ModelIndex n,
      h.inverseEntry i j z *
        chartChristoffel h.coordinateMetric z i j k (z : Coordinates n) = 0 := by
  have hh := h.harmonic_linearCoordinate k z
  rw [laplacian_eq_chart_hessian_trace h.coordinateMetric z (contMDiff_linearCoordinate k)
    (mem_chart_source _ _)] at hh
  simpa only [h.chartInvGramMatrix_eq_inverseEntry, h.hessian_linearCoordinate, mul_neg,
    Finset.sum_neg_distrib, neg_eq_zero] using hh

/-- In harmonic coordinates the scalar Laplacian is the trace of ordinary
second derivatives with the inverse metric, without first derivatives. -/
theorem IsChart.laplacian_eq_inverse_second_partials (h : IsChart g o r φ) (z : coordinateBall n r)
    {f : coordinateBall n r → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) :
    laplacian (LeviCivita h.coordinateMetric) h.coordinateMetric f z =
      ∑ i : ModelIndex n, ∑ j : ModelIndex n, h.inverseEntry i j z *
        partialDeriv i (partialDeriv j (parameterScalar f)) (z : Coordinates n) := by
  let q := h.coordinateMetric
  let A (i j) := h.inverseEntry i j z
  let Γ (i j k : ModelIndex n) := chartChristoffel q z i j k (z : Coordinates n)
  let d (i : ModelIndex n) := partialDeriv i (scalarOnE (I := 𝓡 n) z f) (z : Coordinates n)
  have hs (k : ModelIndex n) : ∑ i, ∑ j, (A i j * Γ i j k) * d k = 0 := by
    simp only [← Finset.sum_mul]
    exact (congrArg (fun t => t * d k) (h.contracted_christoffel_eq_zero z k)).trans (zero_mul _)
  have hc : ∑ i, ∑ j, A i j * (∑ k, Γ i j k * d k) = 0 := by
    simp only [Finset.mul_sum, ← mul_assoc]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => hs k
  have hz : extChartAt (𝓡 n) z z = (z : Coordinates n) := rfl
  rw [laplacian_eq_chart_hessian_trace q z hf (mem_chart_source _ _)]
  simp only [q, h.chartInvGramMatrix_eq_inverseEntry, chartHessianTensor_def,
    chartIteratedPartialDeriv_def, hz, mul_sub, Finset.sum_sub_distrib]
  rw [show (∑ i, ∑ j, h.inverseEntry i j z * ∑ k, Γ i j k * d k) = 0 from hc, sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(partialDeriv_eqOn (partialDeriv_eqOn (scalarOnE_eq_parameterScalar z f) j) i) z.property]

end DifferentialGeometry.HarmonicRadius
