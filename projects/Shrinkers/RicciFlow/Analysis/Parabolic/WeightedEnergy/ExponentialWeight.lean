/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.LipschitzEndpointBound

/-! # Exponential weights with their actual weak gradients -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
/-- Exponentiation preserves the original chartwise local Lipschitz regularity. -/
theorem chart_locallyLipschitz_exp {ψ : M → ℝ}
    (hψ : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (ψ ∘ (extChartAt I α).symm)) (α : M) :
    LocallyLipschitzOn (extChartAt I α).target
      ((fun x => Real.exp (ψ x)) ∘ (extChartAt I α).symm) := by
  rw [locallyLipschitzOn_iff_restrict]
  exact (Real.contDiff_exp : ContDiff ℝ 1 Real.exp).locallyLipschitz.comp (hψ α).restrict

omit [I.Boundaryless] in
/-- The actual exponential weight has the sharp almost-everywhere gradient
bound, by the manifold chain rule and Rademacher for the original volume. -/
theorem ae_gradient_exp_bound (g : SmoothRiemannianMetric I M) {ψ : M → ℝ} {k : ℝ}
    (hψ : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (ψ ∘ (extChartAt I α).symm))
    (hgrad : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      g.inner x (gradientFun g ψ x) (gradientFun g ψ x) ≤ k) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      g.inner x (gradientFun g (fun y => Real.exp (ψ y)) x)
        (gradientFun g (fun y => Real.exp (ψ y)) x) ≤ k * Real.exp (ψ x) ^ 2 := by
  filter_upwards [Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g hψ,
    hgrad] with x hx hg
  rw [gradientFun_comp g (Real.differentiable_exp.differentiableAt) hx, Real.deriv_exp]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left hg (sq_nonneg (Real.exp (ψ x)))
  nlinarith only [h]

end RicciFlow.Analysis.Parabolic
