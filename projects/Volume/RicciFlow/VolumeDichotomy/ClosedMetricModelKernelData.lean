/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedWeightedHeatAcrossMetricModelDefect
import RicciFlow.Bamler.MetricFlow.SolitonReverse
import RicciFlow.Bamler.MetricFlow.ForwardHeat

/-! # Actual kernel data in the prescribed soliton coordinates -/

noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow
open scoped Topology Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- Evolve the original bounded datum on its physical time interval and evaluate
it at the specified soliton coordinates. Outside this interval its value is set
to zero to give a total function for differentiation. -/
def solitonForwardTransition {I : Set ℝ} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    {hI : IsSolitonTimes I} {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI F μ X) {D : Type*} (j : D → X) (s : I) (v : F.Slice s → ℝ)
    (t : ℝ) (x : D) : ℝ := by
  classical
  exact if h : t ∈ I ∧ (s : ℝ) < t then
    ∫ y, v y ∂F.kernel s ⟨t,h.1⟩ h.2.le (A.phiInv ⟨t,h.1⟩ (j x)) else 0

/-- The actual two-point kernel averaged with the specified terminal law at
the spatial model point and backward age. -/
def solitonTerminalAverage {I : Set ℝ} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    {hI : IsSolitonTimes I} {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI F μ X) {D : Type*} (j : D → X) (e : I)
    (m : ProbabilityMeasure (F.Slice e)) (a : ℝ) (y : D) : ℝ := by
  classical
  exact if h : -a ∈ I then
    ∫ p, F.regularPartHeatKernel ⟨e,p⟩ ⟨⟨-a,h⟩,A.phiInv ⟨-a,h⟩ (j y)⟩ ∂m.toMeasure else 0

/-- The two local equations for the actual kernel on the regular overlap of a
pointed model. The terminal test allows arbitrary probability measures. All
source and pole times are referenced to the original soliton action. -/
def HasRegularSolitonKernelEquations
    {I : Set ℝ} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow} {hI : IsSolitonTimes I}
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI F μ X) (bad : Set X) (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4))
    (j : M.M → X) (f : M.M → ℝ) : Prop :=
  let g := M.metric
  (∀ (s : I), (s : ℝ) ∈ Ioo (-2) (-1) → ∀ (v : F.Slice s → ℝ),
    Continuous v → (∃ B : ℝ, ∀ z, |v z| ≤ B) →
    let u := solitonForwardTransition A j s v
    ∀ t ∈ Ioo (s : ℝ) (-1), ∀ x, j x ∉ bad →
      ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (t,x) ∧
        HasDerivAt (fun r => u r x) ((-t)⁻¹ * (laplacian (LeviCivita g) g (u t) x -
          g.inner x (gradientFun g (u t) x) (gradientFun g f x))) t) ∧
  ∀ (e : I), (e : ℝ) ∈ Ioo (-2) (-1) → ∀ m : ProbabilityMeasure (F.Slice e),
    let u := solitonTerminalAverage A j e m
    ∀ a ∈ Ioo (-(e : ℝ)) 2, ∀ x, j x ∉ bad →
      ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (a,x) ∧
        HasDerivAt (fun r => u r x) (a⁻¹ * (laplacian (LeviCivita g) g (u a) x +
          g.inner x (gradientFun g (u a) x) (gradientFun g f x) -
          metricScalarAt g x * u a x)) a

end RicciFlow.VolumeDichotomy
