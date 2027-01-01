/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.HarmonicEquation
import RicciFlow.CheegerNaber2015.HarmonicRadius.LimitEquation.Bochner

/-! # Intrinsic gradient pairings and Hessian energy in a harmonic coordinate chart -/

noncomputable section
open Set Metric Manifold Bundle
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Tensor.Coordinates

variable {n : ℕ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n

def parameterGradientPair (A : MatrixField n) (u v : E → ℝ) (x : E) :=
  ∑ i, ∑ j, A i j x * partialDeriv i u x * partialDeriv j v x

def parameterHessian (Γ : ConnectionField n) (u : E → ℝ) (i j : Idx) (x : E) :=
  partialDeriv i (partialDeriv j u) x - ∑ l, Γ i j l x * partialDeriv l u x

def parameterHessianEnergy (A : MatrixField n) (Γ : ConnectionField n) (u : E → ℝ) (x : E) :=
  ∑ a, ∑ b, ∑ c, ∑ d, A a c x * A b d x * parameterHessian Γ u a b x *
    parameterHessian Γ u c d x

variable {r : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {f k : M → ℝ}
local notation "U" => ball (0 : E) r

theorem IsChart.parameterGradientPair_eq (h : IsChart g o r φ)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U)) (hk : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ k (φ '' U))
    (z : coordinateBall n r) :
    parameterGradientPair h.principal (f ∘ φ) (k ∘ φ) z =
      g.inner (φ z) (gradFun g f (φ z)) (gradFun g k (φ z)) := by
  let P (z : coordinateBall n r) := φ z
  let q := h.coordinateMetric
  have hG (F : M → ℝ) (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ F (φ '' U)) :
      gradFun q (F ∘ P) z = (h.localDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z).symm
        (gradFun g F (φ z)) := by
    have hd := (hF.contMDiffAt (h.coordinateDiffeomorph.open_target.mem_nhds
      ⟨(z : E), z.property, rfl⟩)).mdifferentiableAt (by simp)
    simpa only [q, h.coordinateMetric_eq_localPull, Connection.gradient_eq_gradFun] using
      gradientFun_localPull g P h.localDiffeomorph F z hd
  have he : q.inner z (gradFun q (f ∘ P) z) (gradFun q (k ∘ P) z) =
      g.inner (φ z) (gradFun g f (φ z)) (gradFun g k (φ z)) := by
    rw [hG f hf, hG k hk]
    change h.coordinateMetric.inner z _ _ = _
    rw [h.coordinateMetric_eq_localPull, localPullMetric_inner,
      ← h.localDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)]
    simp
  rw [← he, inner_gradFun_eq_chartInvGram_sum q z _ _ (FiberBundle.mem_baseSet_trivializationAt' z)
    (Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless z
      (mem_extChartAt_target z))]
  have hp (F : M → ℝ) : EqOn (scalarOnE (I := 𝓡 n) z (F ∘ P)) (F ∘ φ) U :=
    (scalarOnE_eq_parameterScalar z (F ∘ P)).trans fun x hx =>
      parameterScalar_apply (f := F ∘ P) ⟨x, hx⟩
  unfold parameterGradientPair
  apply Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ = chartInvGramMatrix h.coordinateMetric z z i j *
    partialDeriv i _ (z : E) * partialDeriv j _ (z : E)
  rw [h.chartInvGramMatrix_eq_inverseEntry, partialDeriv_eqOn (hp f) i z.property,
    partialDeriv_eqOn (hp k) j z.property, IsChart.principal, parameterScalar_apply]

variable [SigmaCompactSpace M]

theorem IsChart.parameterHessianEnergy_eq (h : IsChart g o r φ)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U)) (z : coordinateBall n r) :
    parameterHessianEnergy h.principal h.parameterConnection (f ∘ φ) z =
      normSq0S g (φ z) 2 (hessTensorAt g f (φ z)) := by
  let q := h.coordinateMetric
  let F (y : coordinateBall n r) := f (φ y)
  have hEq : EqOn (scalarOnE (I := 𝓡 n) z F) (f ∘ φ) U :=
    (scalarOnE_eq_parameterScalar z F).trans fun x hx => parameterScalar_apply (f := F) ⟨x, hx⟩
  let b := centeredChartTangentBasis (I := 𝓡 n) z
  have hEval (i j : Idx) : hessTensorAt q F z (fun v : Fin 2 => if v = 0 then b i else b j) =
      parameterHessian h.parameterConnection (f ∘ φ) i j (z : E) := by
    have hvec : (fun v : Fin 2 => if v = 0 then b i else b j) =
        vec2 (I := 𝓡 n) (x := z) (b i) (b j) := by funext v; fin_cases v <;> rfl
    rw [hvec, hessTensorAt_apply]
    change hessFun q F z (centeredChartTangentBasis (I := 𝓡 n) z i)
      (centeredChartTangentBasis (I := 𝓡 n) z j) = _
    rw [hessFun_basis_apply, chartHessianTensor_def, chartIteratedPartialDeriv_def]
    change partialDeriv i (partialDeriv j (scalarOnE (I := 𝓡 n) z F)) (z : E) -
      ∑ l, chartChristoffel q z i j l (z : E) *
        partialDeriv l (scalarOnE (I := 𝓡 n) z F) (z : E) = _
    rw [partialDeriv_eqOn (partialDeriv_eqOn hEq j) i z.property]
    simp only [q, h.chartChristoffel_eqOn z i j _ z.property,
      fun l => partialDeriv_eqOn hEq l z.property, parameterHessian]
  rw [← h.normSq_hessian_param hf]
  change _ = inner0S q z 2 (hessTensorAt q F z) (hessTensorAt q F z)
  rw [inner0S_two_eq_coord q z b _ (chartInvGramOnE_metricInverseInBasis q z)]
  have hInv a c : chartInvGramOnE q z a c (extChartAt (𝓡 n) z z) = h.inverseEntry a c z :=
    (h.inner_grad_linearCoordinate z a c).symm
  simp only [hEval, hInv, parameterHessianEnergy, IsChart.principal, parameterScalar_apply]

end DifferentialGeometry.HarmonicRadius
