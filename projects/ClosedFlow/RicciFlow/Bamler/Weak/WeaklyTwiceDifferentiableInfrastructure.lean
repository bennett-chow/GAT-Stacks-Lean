/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Weak.WeaklyTwiceDifferentiableClosure
import RicciFlow.Geometry.Operator.Hessian.LocalC2Continuity
import RicciFlow.Geometry.Metric.ExistenceNormedModel

/-! # Infrastructure statements for Proposition 4.7 (Bamler III), proved

Source: arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 4.7 (`Prop_what_is_weakly_2_diff`).

This file proves three of the four statement-only infrastructure `Prop`s of
`WeaklyTwiceDifferentiableClosure`:

* `HessianNormContinuousOnStatement`, from the chart independence of the Hessian of `C²`
  functions (`RicciFlow.Geometry.HessianLocal.continuousOn_sqrt_normSq_hessTensorAt`);
* `HessianAddOnStatement`, since the chart Hessian at `x` only reads the 2-jet at `x`
  (`RicciFlow.Geometry.HessianLocal.hessTensorAt_add_of_contMDiffOn`);
* `MetricExistsStatement`, by a partition of unity over a normed model space
  (`RicciFlow.Geometry.MetricExistence.nonempty_smoothRiemannianMetric`).

Consequently the `C²` clause of Proposition 4.7 holds outright (`c2Statement_holds`), and the
fixed-metric sum and difference clauses hold outright.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- The Hessian norm of a function that is `C²` on an open set is continuous there. -/
theorem hessianNormContinuousOnStatement_holds [I.Boundaryless] :
    HessianNormContinuousOnStatement I M :=
  fun g _ _ hU hf => RicciFlow.Geometry.HessianLocal.continuousOn_sqrt_normSq_hessTensorAt g hU hf

/-- `hessTensorAt` is additive for functions that are `C²` on an open set. -/
theorem hessianAddOnStatement_holds [I.Boundaryless] : HessianAddOnStatement I M :=
  fun g _ _ _ hU hf hh _ hx =>
    RicciFlow.Geometry.HessianLocal.hessTensorAt_add_of_contMDiffOn g hU hf hh hx

/-- The manifold carries a smooth Riemannian metric. -/
theorem metricExistsStatement_holds [I.Boundaryless] : MetricExistsStatement I M :=
  RicciFlow.Geometry.MetricExistence.nonempty_smoothRiemannianMetric

/-- **Prop. 4.7, `C²` clause**: every `C²` function is weakly twice differentiable. -/
theorem c2Statement_holds [I.Boundaryless] : C2Statement I M :=
  c2Statement_of hessianNormContinuousOnStatement_holds metricExistsStatement_holds

/-- Sums, for one fixed metric. -/
theorem WeaklyTwiceDifferentiableWrt.add' [I.Boundaryless] {g : SmoothRiemannianMetric I M}
    {u₁ u₂ : M → ℝ} (h₁ : WeaklyTwiceDifferentiableWrt g u₁)
    (h₂ : WeaklyTwiceDifferentiableWrt g u₂) :
    WeaklyTwiceDifferentiableWrt g (fun x => u₁ x + u₂ x) :=
  WeaklyTwiceDifferentiableWrt.add hessianNormContinuousOnStatement_holds
    hessianAddOnStatement_holds h₁ h₂

/-- Differences, for one fixed metric. -/
theorem WeaklyTwiceDifferentiableWrt.sub' [I.Boundaryless] {g : SmoothRiemannianMetric I M}
    {u₁ u₂ : M → ℝ} (h₁ : WeaklyTwiceDifferentiableWrt g u₁)
    (h₂ : WeaklyTwiceDifferentiableWrt g u₂) :
    WeaklyTwiceDifferentiableWrt g (fun x => u₁ x - u₂ x) :=
  WeaklyTwiceDifferentiableWrt.sub hessianNormContinuousOnStatement_holds
    hessianAddOnStatement_holds h₁ h₂

/-- **Prop. 4.7, sum clause**, over metric independence only. -/
theorem addStatement_of_metricIndependence [I.Boundaryless]
    (hK5 : MetricIndependenceStatement I M) : AddStatement I M :=
  addStatement_of hessianNormContinuousOnStatement_holds hessianAddOnStatement_holds hK5

/-- **Prop. 4.7, difference clause**, over metric independence only. -/
theorem subStatement_of_metricIndependence [I.Boundaryless]
    (hK5 : MetricIndependenceStatement I M) : SubStatement I M :=
  subStatement_of hessianNormContinuousOnStatement_holds hessianAddOnStatement_holds hK5

end RicciFlow.Bamler.Weak
