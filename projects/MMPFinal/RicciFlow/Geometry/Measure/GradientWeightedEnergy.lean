/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.NormalizedDensityEnergy
import RicciFlow.Geometry.Measure.HessianScalarEnergy

/-!
# Weighted divergence energy of an actual bounded gradient

The intrinsic Hessian controls the actual Laplacian. Together with the
normalized density energy it produces the squared weighted-divergence
domain and a quantitative bound for the actual smooth gradient section.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
/-- Hessian and density energies control the actual weighted divergence of a bounded gradient. -/
theorem integrable_gradient_weightedDivergence_sq_of_hessian_energy
    (g : SmoothRiemannianMetric I M) (μ : Measure M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    (X : C^∞⟮I, M; ℝ⟯) {A : ℝ}
    (hX : ∀ x, g.inner x (gradientFun g X x) (gradientFun g X x) ≤ A ^ 2)
    (hH : Integrable (fun x => normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x)) μ)
    (hmE : Integrable (fun x => g.inner x (gradientFun g m x) (gradientFun g m x) /
      (m x) ^ 2) μ) :
    Integrable (fun x => (weightedDivergence g m (gradG g X) x) ^ 2) μ ∧
      (∫ x, (weightedDivergence g m (gradG g X) x) ^ 2 ∂μ) ≤
        2 * (Module.finrank ℝ E : ℝ) *
          (∫ x, normSq0S g x 2
            (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) ∂μ) +
        2 * A ^ 2 * (∫ x, g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2 ∂μ) := by
  have hl := integrable_laplacian_sq_of_hessian_energy g X μ hH
  have hdiv (x : M) : divergence (LeviCivita g) (gradG g X) x = ΔG g X x :=
    divergence_levi_eq g _ x
  have hg (x : M) : gradG g X x = gradientFun g X x := by
    rw [grad_g_apply]
    rfl
  have hV (x : M) : g.inner x (gradG g X x) (gradG g X x) ≤ A ^ 2 := by
    simpa only [hg] using hX x
  have hd : Integrable (fun x => (divergence (LeviCivita g) (gradG g X) x) ^ 2) μ := by
    simpa only [hdiv] using hl.1
  have ht := integrable_weightedDivergence_sq_of_energy g μ hm hm0 (gradG g X) hV hd hmE
  refine ⟨ht.1, ht.2.trans ?_⟩
  simp only [hdiv]
  have h := mul_le_mul_of_nonneg_left hl.2 (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith
end DifferentialGeometry.Geometry.Operator
