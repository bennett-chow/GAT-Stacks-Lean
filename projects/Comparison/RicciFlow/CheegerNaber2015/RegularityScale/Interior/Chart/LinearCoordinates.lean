/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.Naturality
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.JetBounds
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates

/-! # The gradients and Hessians of the linear harmonic coordinates -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Tensor.Coordinates

variable {n : ℕ} {r : ℝ}

def linearCoordinate (i : ModelIndex n) (z : coordinateBall n r) : ℝ :=
  (modelBasis n).coord i (z : Coordinates n)

theorem contMDiff_linearCoordinate (i : ModelIndex n) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (linearCoordinate (r := r) i) :=
  ((modelBasis n).coord i).toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_subtype_val

theorem scalarOnE_linearCoordinate {i : ModelIndex n} (z : coordinateBall n r) :
    EqOn (scalarOnE (I := 𝓡 n) z (linearCoordinate i))
      ((modelBasis n).coord i).toContinuousLinearMap (Metric.ball 0 r) := by
  intro y hy
  let a : coordinateBall n r := ⟨y, hy⟩
  have hh := extChartAt_opens_symm_apply (coordinateBall n r) z a
  change (extChartAt (𝓡 n) z).symm y = a at hh
  rw [scalarOnE_def, hh]
  rfl

theorem partialDeriv_linearCoordinate (z : coordinateBall n r) (i j : ModelIndex n) :
    EqOn (partialDeriv j (scalarOnE (I := 𝓡 n) z (linearCoordinate i)))
      (fun _ => if i = j then (1 : ℝ) else 0) (Metric.ball 0 r) := by
  intro y hy
  have he := Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy)
    (scalarOnE_linearCoordinate (i := i) z)
  rw [partialDeriv, he.fderiv_eq, ContinuousLinearMap.fderiv]
  change (modelBasis n).repr (modelBasis n j) i = _
  rw [(modelBasis n).repr_self_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

theorem secondPartial_linearCoordinate (z : coordinateBall n r) (i j k : ModelIndex n) :
    partialDeriv k (partialDeriv j (scalarOnE (I := 𝓡 n) z (linearCoordinate i)))
      (z : Coordinates n) = 0 := by
  have he := Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds z.property)
    (partialDeriv_linearCoordinate z i j)
  rw [partialDeriv, he.fderiv_eq]
  simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
    {φ : OpenPartialHomeomorph (Coordinates n) M}

theorem IsChart.harmonic_linearCoordinate [SigmaCompactSpace M] (h : IsChart g o r φ)
    (i : ModelIndex n) (z : coordinateBall n r) :
    laplacian (LeviCivita h.coordinateMetric) h.coordinateMetric (linearCoordinate i) z = 0 := by
  let d := ((modelBasis n).coord i).toContinuousLinearMap
  let f := fun y : M => d (φ.symm y)
  let c (j : Fin n) := d (EuclideanSpace.single j 1)
  let u (j : Fin n) (y : M) := φ.symm y j
  have hf : (fun y => ∑ j, c j * u j y) = f := by
    funext y
    have hx : φ.symm y = ∑ j : Fin n, φ.symm y j • EuclideanSpace.single j (1 : ℝ) := by
      ext j
      simp [Pi.single_apply, mul_ite]
    calc
      _ = ∑ j : Fin n, φ.symm y j • d (EuclideanSpace.single j 1) := by
        simp only [c, u, smul_eq_mul, mul_comm]
      _ = d (φ.symm y) := by simpa using (congrArg d hx).symm
  have hs := contMDiffOn_harmonic_combination g u h.coordinateDiffeomorph.open_target
    (fun j => (EuclideanSpace.proj j : Coordinates n →L[ℝ] ℝ).contDiff.contMDiff
      |>.comp_contMDiffOn h.smooth_inverse) h.harmonic c
  rw [hf] at hs
  have heq : (fun y : coordinateBall n r => f (φ y)) = linearCoordinate i := by
    funext y
    simp only [f, φ.left_inv (h.source_subset y.property)]
    rfl
  rw [← heq, h.laplacian_param hs.1, hs.2 (φ z) ⟨z, z.property, rfl⟩]

theorem IsChart.hessian_linearCoordinate (h : IsChart g o r φ) (z : coordinateBall n r)
    (i j k : ModelIndex n) :
    chartHessianTensor h.coordinateMetric z (linearCoordinate i) j k z =
      -chartChristoffel h.coordinateMetric z j k i (z : Coordinates n) := by
  rw [chartHessianTensor_def, chartIteratedPartialDeriv_def]
  change partialDeriv j (partialDeriv k (scalarOnE (I := 𝓡 n) z (linearCoordinate i)))
    (z : Coordinates n) - _ = _
  rw [secondPartial_linearCoordinate]
  simp only [show ∀ l, partialDeriv l (scalarOnE (I := 𝓡 n) z (linearCoordinate i))
    (extChartAt (𝓡 n) z z) = if i = l then (1 : ℝ) else 0 from
    fun l => partialDeriv_linearCoordinate z i l z.property, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, zero_sub]
  rfl

theorem IsChart.inner_grad_linearCoordinate (h : IsChart g o r φ) (z : coordinateBall n r)
    (i j : ModelIndex n) :
    h.coordinateMetric.inner z (gradFun h.coordinateMetric (linearCoordinate i) z)
      (gradFun h.coordinateMetric (linearCoordinate j) z) =
        chartInvGramOnE h.coordinateMetric z i j (z : Coordinates n) := by
  rw [inner_gradFun_eq_chartInvGram_sum h.coordinateMetric z _ _
    (FiberBundle.mem_baseSet_trivializationAt' z)
    (Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless z
      (mem_extChartAt_target z))]
  have hp (a b : ModelIndex n) :
      partialDeriv b (scalarOnE (I := 𝓡 n) z (linearCoordinate a)) (extChartAt (𝓡 n) z z) =
        if a = b then (1 : ℝ) else 0 := partialDeriv_linearCoordinate z a b z.property
  simp only [hp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [chartInvGramOnE_def]
  change _ = chartInvGramMatrix h.coordinateMetric z ((extChartAt (𝓡 n) z).symm
    (extChartAt (𝓡 n) z z)) i j
  rw [(extChartAt (𝓡 n) z).left_inv (mem_extChartAt_source z)]

end DifferentialGeometry.HarmonicRadius
