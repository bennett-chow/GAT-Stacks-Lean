/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.GradientWeightedEnergy
import RicciFlow.Geometry.Operator.WeightedDivergenceSmooth
import RicciFlow.Analysis.Integration.CoefficientBudget

/-!
# Eventual gradient weighted-divergence budget

Vanishing Hessian energy and bounded normalized-density energy produce
an eventual L1 bound for the actual weighted divergence, together with
its L2 domain. No coordinate moment or capacity assumption is needed.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
/-- Hessian and density energies give an eventual L1 bound for gradient weighted divergence. -/
theorem eventually_integral_abs_gradient_weightedDivergence_le
    {J : Type*} {l : Filter J}
    (g : J → SmoothRiemannianMetric I M) (μ : J → Measure M)
    [∀ i, IsProbabilityMeasure (μ i)]
    (m : J → M → ℝ) (X : J → C^∞⟮I, M; ℝ⟯)
    (hm : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (m i)) (hm0 : ∀ i x, m i x ≠ 0)
    {A F : ℝ}
    (hX : ∀ i x, (g i).inner x (gradientFun (g i) (X i) x)
      (gradientFun (g i) (X i) x) ≤ A ^ 2)
    (hH : ∀ i, Integrable (fun x => normSq0S (g i) x 2
      (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x)) (μ i))
    (hmE : ∀ i, Integrable (fun x => (g i).inner x (gradientFun (g i) (m i) x)
      (gradientFun (g i) (m i) x) / (m i x) ^ 2) (μ i))
    (hmB : ∀ i, (∫ x, (g i).inner x (gradientFun (g i) (m i) x)
      (gradientFun (g i) (m i) x) / (m i x) ^ 2 ∂μ i) ≤ F)
    (hH0 : Tendsto (fun i => ∫ x, normSq0S (g i) x 2
      (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x) ∂μ i)
      l (𝓝 0)) :
    (∀ i, MemLp (weightedDivergence (g i) (m i) (gradG (g i) (X i))) 2 (μ i)) ∧
    ∀ δ > 0, ∀ᶠ i in l,
      (∫ x, |weightedDivergence (g i) (m i) (gradG (g i) (X i)) x| ∂μ i) ≤
        Real.sqrt (2 * A ^ 2 * F) + δ := by
  let d := (Module.finrank ℝ E : ℝ)
  let Henergy := fun i => ∫ x, normSq0S (g i) x 2
    (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x) ∂μ i
  have hi (i : J) := integrable_gradient_weightedDivergence_sq_of_hessian_energy
    (g i) (μ i) (hm i) (hm0 i) (X i) (hX i) (hH i) (hmE i)
  have hLp (i : J) :
      MemLp (weightedDivergence (g i) (m i) (gradG (g i) (X i))) 2 (μ i) := by
    have hmeas : AEStronglyMeasurable
        (weightedDivergence (g i) (m i) (gradG (g i) (X i))) (μ i) :=
      (contMDiff_weightedDivergence
      (g i) (hm i) (hm0 i) (gradG (g i) (X i))).continuous.measurable.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hmeas).2 (hi i).1
  have hbound (i : J) :
      (∫ x, |weightedDivergence (g i) (m i) (gradG (g i) (X i)) x| ∂μ i) ≤
        Real.sqrt (2 * d * Henergy i + 2 * A ^ 2 * F) := by
    apply (integral_abs_le_sqrt_integral_sq (hLp i)).trans
    apply Real.sqrt_le_sqrt
    have h := mul_le_mul_of_nonneg_left (hmB i) (by positivity : 0 ≤ 2 * A ^ 2)
    exact (hi i).2.trans (add_le_add (le_refl _) h)
  have ht : Tendsto (fun i => Real.sqrt (2 * d * Henergy i + 2 * A ^ 2 * F)) l
      (𝓝 (Real.sqrt (2 * A ^ 2 * F))) := by
    simpa only [mul_zero, zero_add] using
      ((hH0.const_mul (2 * d)).add_const (2 * A ^ 2 * F)).sqrt
  refine ⟨hLp, ?_⟩
  intro δ hδ
  filter_upwards [ht.eventually_le_const (lt_add_of_pos_right _ hδ)] with i hi
  exact (hbound i).trans hi
end DifferentialGeometry.Geometry.Operator

