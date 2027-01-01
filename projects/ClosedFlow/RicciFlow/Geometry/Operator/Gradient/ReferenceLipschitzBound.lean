/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! # Reference-distance Lipschitz control of the actual evolving gradient -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff NNReal ENNReal
namespace RicciFlow.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A Lipschitz bound for the actual reference distance and a quadratic metric
comparison imply the sharp squared-gradient bound in the target metric.
Nondifferentiability points are covered by the canonical gradient definition. -/
theorem gradient_sq_le_of_reference_lipschitz
    (g h : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 < Λ)
    (hmetric : ∀ x v, g.inner x v v ≤ Λ * h.inner x v v)
    {ψ : M → ℝ} {L : ℝ≥0}
    (hψ : ∀ x y, edist (ψ x) (ψ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (x : M) :
    h.inner x (gradientFun h ψ x) (gradientFun h ψ x) ≤ Λ * (L : ℝ) ^ 2 := by
  let L' : ℝ≥0 := ⟨(L : ℝ) * Real.sqrt Λ, mul_nonneg L.coe_nonneg (Real.sqrt_nonneg _)⟩
  have hl : ∀ y z, edist (ψ y) (ψ z) ≤ (L' : ℝ≥0∞) * riemannianEDistOf h y z := by
    intro y z
    have hh := (hψ y z).trans
      (show (L : ℝ≥0∞) * riemannianEDistOf g y z ≤
          (L : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt Λ) * riemannianEDistOf h y z) from
        mul_le_mul_right (edistOf_le_of_quad h g hΛ hmetric y z) _)
    have hc : (L' : ℝ≥0∞) = (L : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt Λ) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal ((L : ℝ) * Real.sqrt Λ) = _
      rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    simpa only [hc, mul_assoc] using hh
  have hn := grad_norm_le_lip_all h hl (x := x)
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) L'.coe_nonneg).2 hn
  rw [Real.sq_sqrt (metric_inner_self_nonneg h x _)] at hs
  change h.inner x (gradientFun h ψ x) (gradientFun h ψ x) ≤
    ((L : ℝ) * Real.sqrt Λ) ^ 2 at hs
  rw [mul_pow, Real.sq_sqrt hΛ.le] at hs
  simpa only [mul_comm] using hs

end RicciFlow.Geometry.Operator
