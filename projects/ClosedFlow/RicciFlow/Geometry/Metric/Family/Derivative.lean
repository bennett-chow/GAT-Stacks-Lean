/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.FamilyRegularity
import DifferentialGeometry.Bundle.PartialMfderiv.TimeDerivative

/-!
# One-sided metric derivative on a varying gradient

Fixed tangent vectors are used for the metric derivative, then evaluated on the
actual gradient. The original time set determines all within derivatives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


/-- Differentiate the metric with fixed tangent vectors before evaluating on
varying gradients. The derivative is relative to the given time set. -/
theorem contMDiffOn_metric_derivWithin_gradient_pairing
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => derivWithin
        (fun q => (g q).inner p.2 (gradientFun (g p.1) (u p.1) p.2)
          (gradientFun (g p.1) (u p.1) p.2)) J p.1) (J ×ˢ univ) := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
  let : ∀ x : M, NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  have hgd := ContMDiffOn.fiberwise_time_derivWithin (I := I)
    (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (f := fun t x => (g t).inner x) hg hJ (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hgrad := contMDiffOn_gradient_family g hg hu
  have hp := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := fun _ : M => ℝ)
    hgd hgrad hgrad
  have hscalar : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => derivWithin (fun q => (g q).inner p.2) J p.1
        (gradientFun (g p.1) (u p.1) p.2) (gradientFun (g p.1) (u p.1) p.2))
      (J ×ˢ univ) := by
    intro p hpJ
    have hh := hp p hpJ
    rw [contMDiffWithinAt_totalSpace] at hh
    exact hh.2
  apply hscalar.congr
  intro p hpJ
  have htime := ContMDiffWithinAt.fiberwise_time_contDiffWithinAt
    (I := I) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (f := fun q x => (g q).inner x) (hg p hpJ) (mem_univ p.2)
  have hd := ((htime.differentiableWithinAt (by simp)).hasDerivWithinAt.clm_apply
    (hasDerivWithinAt_const p.1 J (gradientFun (g p.1) (u p.1) p.2))).clm_apply
      (hasDerivWithinAt_const p.1 J (gradientFun (g p.1) (u p.1) p.2))
  simpa only [map_zero, add_zero] using hd.derivWithin (hJ p.1 hpJ.1)
end RicciFlow.Geometry.Metric.Family
