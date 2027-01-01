/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! Bounded gradients give actual square-error integrability on finite-volume domains. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- On a finite-measure open domain, bounded actual gradients make every
squared centered gradient pairing integrable. No compact closure is required. -/
theorem integrableOn_gradient_inner_sub_sq_of_bounded
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U) (hm : μ U < ⊤)
    {f h : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) {Lf Lh : ℝ} (hLf : 0 ≤ Lf)
    (hfg : ∀ x ∈ U, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ Lf)
    (hhg : ∀ x ∈ U, Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) ≤ Lh)
    (c : ℝ) : IntegrableOn (fun x =>
      (g.inner x (gradFun g f x) (gradFun g h x) - c) ^ 2) U μ := by
  have hc := (((contMDiffOn_inner_gradFun g hU hf hh).continuousOn).sub
    (continuousOn_const (c := c))).pow 2
  apply IntegrableOn.of_bound hm (hc.aestronglyMeasurable hU.measurableSet)
    ((Lf * Lh + |c|) ^ 2)
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  have hi : |g.inner x (gradFun g f x) (gradFun g h x)| ≤ Lf * Lh :=
    (abs_inner_le_sqrt_mul_sqrt g x _ _).trans
      (mul_le_mul (hfg x hx) (hhg x hx) (Real.sqrt_nonneg _) hLf)
  have he := (abs_sub (g.inner x (gradFun g f x) (gradFun g h x)) c).trans
    (add_le_add hi le_rfl)
  change ‖(g.inner x (gradFun g f x) (gradFun g h x) - c) ^ 2‖ ≤ _
  simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) he 2
end DifferentialGeometry
