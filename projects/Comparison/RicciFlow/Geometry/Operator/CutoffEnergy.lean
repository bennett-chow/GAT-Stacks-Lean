/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CutoffVectorField
import RicciFlow.Analysis.Integration.CutoffError

/-!
# Directional derivatives controlled by actual gradient energy

Smoothness of the directional derivative follows from the actual tangent map.
The gradient is the metric dual of the manifold differential. On a probability
space a bounded vector field converts its Dirichlet energy into an L1 bound.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual manifold differential applied to a smooth field is smooth. -/
theorem contMDiff_directionalDerivative
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => mvfderiv I f x (v x)) := by
  have ht : ContMDiff I.tangent (𝓘(ℝ, ℝ).tangent) ∞
      (tangentMap I 𝓘(ℝ, ℝ) f) := hf.contMDiff_tangentMap (by simp)
  have hc := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
    (ht.comp v.contMDiff)
  convert hc using 1
  funext x
  with_unfolding_all rfl

variable [FiniteDimensional ℝ E]

/-- Pointwise Cauchy--Schwarz uses the actual metric gradient. -/
theorem directionalDerivative_sq_le_energy
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (x : M) (v : TangentSpace I x) {C : ℝ}
    (hv : g.inner x v v ≤ C ^ 2) :
    (mvfderiv I f x v) ^ 2 ≤
      C ^ 2 * g.inner x (gradientFun g f x) (gradientFun g f x) := by
  rw [← inner_gradientFun g f x v]
  exact (g.metric_inner_cauchy_schwarz_sq x _ v).trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hv
      (metric_inner_self_nonneg g x (gradientFun g f x)))

variable [MeasurableSpace M] [BorelSpace M]

/-- A bounded field converts actual gradient energy into an L1 derivative bound. -/
theorem integral_abs_directionalDerivative_le_sqrt_energy
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (μ : MeasureTheory.Measure M) [MeasureTheory.IsProbabilityMeasure μ]
    (he : MeasureTheory.Integrable
      (fun x => g.inner x (gradientFun g f x) (gradientFun g f x)) μ)
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, g.inner x (v x) (v x) ≤ C ^ 2) :
    MeasureTheory.Integrable (fun x => mvfderiv I f x (v x)) μ ∧
      (∫ x, |mvfderiv I f x (v x)| ∂μ) ≤
        C * Real.sqrt (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x) ∂μ) := by
  exact MeasureTheory.integral_abs_le_sqrt_energy_of_sq_le
    (contMDiff_directionalDerivative f.contMDiff v).continuous.measurable.aestronglyMeasurable
    he hC (Filter.Eventually.of_forall fun x =>
      directionalDerivative_sq_le_energy g f x (v x) (hv x))
end DifferentialGeometry.Geometry.Operator

