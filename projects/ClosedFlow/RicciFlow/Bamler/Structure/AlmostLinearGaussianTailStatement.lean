/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

/-! # Gaussian tails of almost linear functions: the statement

Bamler III, arXiv:2009.03243v2, `Lem_almost_linear_Gaussian`. The pole time is `b`
and the slice is at `b - r ^ 2`; the source's interval `[-r ^ 2, 0]` is the case
`b = 0`. The function `Ψ(δ | Z)` is encoded by quantifier order: the threshold for
`δ` is chosen after `Z` and the additive error `ε`, and before the flow.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

universe uE uH uM

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X

/-- Statement of Bamler III, `Lem_almost_linear_Gaussian`, for an actual Ricci flow
on a closed manifold and its conjugate heat kernel based at `(x, b)`. -/
def Lem124Statement : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 0 ≤ Z → ∀ ε : ℝ, 0 < ε →
  ∃ δbar : ℝ, 0 < δbar ∧
  ∀ (E : Type uE) (H : Type uH) (M : Type uM) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M],
  Module.finrank ℝ E = n →
  ∀ (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (a b r δ : ℝ) (x : M) (y : M → ℝ),
  IsSolutionOn S → IsEvolvingHeatKernel S.base.metric a b K →
  MetricFamilyLocallySmoothOn S.base.metric a b → Ioo a b ⊆ J.regular →
  0 < r → a ≤ b - r ^ 2 →
  ContMDiff I 𝓘(ℝ, ℝ) ∞ y →
  (∫⁻ z, ENNReal.ofReal |(S.base.metric (b - r ^ 2)).inner z
      (gradientFun (S.base.metric (b - r ^ 2)) y z)
      (gradientFun (S.base.metric (b - r ^ 2)) y z) - 1|
    ∂conjugateKernelMeasure S.base.metric K b x (b - r ^ 2)) ≤ ENNReal.ofReal δ →
  δ ≤ δbar →
  (∫ z, y z ∂conjugateKernelMeasure S.base.metric K b x (b - r ^ 2)) = 0 →
  conjugateKernelMeasure S.base.metric K b x (b - r ^ 2) {z | Z * r ≤ |y z|} ≤
    ENNReal.ofReal (C * Real.exp (-Z ^ 2 / 4) + ε)

end RicciFlow.Bamler.Structure
