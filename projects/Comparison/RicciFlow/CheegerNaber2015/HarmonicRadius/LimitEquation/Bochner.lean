/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.RicciFlatLimit

/-! # The harmonic-coordinate Bochner system for the inverse metric -/

noncomputable section
open Set Filter Metric Manifold Bundle
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Tensor.Coordinates

variable {n : ℕ}

def inverseHessianPairing (A : MatrixField n) (Γ : ConnectionField n) : MatrixField n :=
  fun i j x => ∑ a, ∑ b, ∑ c, ∑ d, A a c x * A b d x * Γ a b i x * Γ c d j x

def inverseBochnerSource (A : MatrixField n) (Γ : ConnectionField n) : MatrixField n :=
  fun i j x => (∑ a, ∑ b, partialDeriv a (A a b) x * partialDeriv b (A i j) x) +
    2 * inverseHessianPairing A Γ i j x

variable {r : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M}

omit [SigmaCompactSpace M] in
theorem IsChart.inner_hess_linearCoordinate (h : IsChart g o r φ) (z : coordinateBall n r)
    (i j : ModelIndex n) :
    inner0S h.coordinateMetric z 2 (hessTensorAt h.coordinateMetric (linearCoordinate i) z)
        (hessTensorAt h.coordinateMetric (linearCoordinate j) z) =
      inverseHessianPairing (fun a b => parameterScalar (h.inverseEntry a b))
        h.parameterConnection i j (z : Coordinates n) := by
  let q := h.coordinateMetric
  let b := centeredChartTangentBasis (I := 𝓡 n) z
  have hEval (i a c : ModelIndex n) : hessTensorAt q (linearCoordinate i) z
      (fun v : Fin 2 => if v = 0 then b a else b c) =
      -h.parameterConnection a c i (z : Coordinates n) := by
    have heq : (fun v : Fin 2 => if v = 0 then b a else b c) =
        vec2 (I := 𝓡 n) (x := z) (b a) (b c) := by
      funext v
      fin_cases v <;> rfl
    rw [heq, hessTensorAt_apply]
    change hessFun q (linearCoordinate i) z (centeredChartTangentBasis (I := 𝓡 n) z a)
      (centeredChartTangentBasis (I := 𝓡 n) z c) = _
    rw [hessFun_basis_apply, h.hessian_linearCoordinate, h.chartChristoffel_eqOn z a c i z.property]
  change inner0S q z 2 _ _ = _
  rw [inner0S_two_eq_coord q z b _ (chartInvGramOnE_metricInverseInBasis q z)]
  unfold inverseHessianPairing
  have hInv a c : chartInvGramOnE q z a c (extChartAt (𝓡 n) z z) = h.inverseEntry a c z :=
    (h.inner_grad_linearCoordinate z a c).symm
  dsimp only [q] at hEval
  simp only [hEval, hInv, parameterScalar_apply, mul_neg, neg_mul, neg_neg]

theorem IsChart.coordinateDiv_inverse_eq_bochner [NeZero (Module.finrank ℝ (Coordinates n))]
    (h : IsChart g o r φ) (z : coordinateBall n r) (i j : ModelIndex n) :
    let A := fun a b => parameterScalar (h.inverseEntry a b)
    coordinateDiv (coordinateFlux A (A i j)) (z : Coordinates n) =
      inverseBochnerSource A h.parameterConnection i j (z : Coordinates n) +
        2 * ricciTensor h.coordinateMetric z (gradFun h.coordinateMetric (linearCoordinate i) z)
          (gradFun h.coordinateMetric (linearCoordinate j) z) := by
  dsimp only
  have hA a b := contDiffOn_parameterScalar (h.contMDiff_inverseEntry a b)
  rw [coordinateDiv_flux_eq isOpen_ball hA (hA i j) z.property]
  simp only [parameterScalar_apply, ← h.laplacian_eq_inverse_second_partials z
    (h.contMDiff_inverseEntry i j)]
  have hh := laplacian_inner_gradFun_eq_of_contMDiffOn_harmonic h.coordinateMetric isOpen_univ
    (contMDiff_linearCoordinate i).contMDiffOn (contMDiff_linearCoordinate j).contMDiffOn
    (fun y _ => h.harmonic_linearCoordinate i y) (fun y _ => h.harmonic_linearCoordinate j y)
    (mem_univ z)
  change laplacian _ _ (h.inverseEntry i j) z = _ at hh
  rw [hh, h.inner_hess_linearCoordinate z i j]
  unfold inverseBochnerSource
  ring

theorem IsChart.abs_inverseBochner_error [NeZero (Module.finrank ℝ (Coordinates n))]
    (h : IsChart g o r φ) {m L N : ℝ} (he : IsUniformlyEllipticOn g φ (ball 0 r) m L)
    (z : coordinateBall n r) (hRic : Real.sqrt (normSq0S g (φ z) 2 (metricRicciAt g (φ z))) ≤ N)
    (i j : ModelIndex n) :
    let A := fun a b => parameterScalar (h.inverseEntry a b)
    |coordinateDiv (coordinateFlux A (A i j)) (z : Coordinates n) -
      inverseBochnerSource A h.parameterConnection i j (z : Coordinates n)| ≤
      2 * N * coordinateInverseBound n m := by
  dsimp only
  rw [h.coordinateDiv_inverse_eq_bochner, add_sub_cancel_left, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := (h.abs_ricci_param_le z hRic (gradFun h.coordinateMetric (linearCoordinate i) z)
    (gradFun h.coordinateMetric (linearCoordinate j) z)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (h.grad_linearCoordinate_bound he z i) (h.grad_linearCoordinate_bound he z j)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ((Real.sqrt_nonneg _).trans hRic))
  rw [Real.mul_self_sqrt (coordinateInverseBound_nonneg n m)] at hh
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_assoc ..).symm

end DifferentialGeometry.HarmonicRadius
