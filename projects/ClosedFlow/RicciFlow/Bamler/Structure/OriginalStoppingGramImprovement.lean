/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpoint

/-! # Improved Gram error at a passing radius (statement)

Bamler III, arXiv:2009.03243v2, `Lem_transformation_estimates` /
`eq_trafo_lemma_goal`, used in `Prop_Transformation_Theorem`: on the strong
normalized branch, a passing stopping test at every radius from `r` up to the
fixed range gives a STRICT improvement of the transformed Gram error at `r`.

This module names the analytic improvement as a proposition (the core child of
the endpoint). It is proved as `originalStoppingGramImprovement` in
`OriginalStoppingPairEndpointProof.lean`. The pole, kernel and coordinates are the original ones.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- **Core analytic child (Chat A).** After fixing `A, F, η, σ`, there are a fixed
range `rmin` and an original threshold `δ₀` such that at every retained pole of an
actual closed row and every `r ∈ (0, rmin]`: if the stopping test passes
(non-strictly) at every radius of `[r, 1/10]` and the normalized strong branch
with error `≤ η` exists on `[r, 1]`, then the normalizer at `r` has STRICT Gram
error `< η` (with the strict diagonal and norm reserves). -/
def OriginalStoppingGramImprovementStatement : Prop :=
  ∀ (A F : ℝ), ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 20 ∧
  ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ σ₀ : ℝ, σ₀ ∈ Ioc (0 : ℝ) (1 / 2) ∧
  ∀ σ ∈ Ioc (0 : ℝ) σ₀, ∃ rmin : ℝ, rmin ∈ Ioc (0 : ℝ) (1 / 10) ∧
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 512 ∧
    ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = 4 →
    ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
    ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    X.kernelStart ≤ splittingStart X.time δ 1 →
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    -A ≤ X.entropy → X.almostStatic δ →
    ∀ (y : Fin 2 → ℝ → X.data.M → ℝ),
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M,
    Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) →
    let g := X.data.S.base.metric
    let z := poleShiftedCoordinates y t q
    let M1 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedGradientLength g (y 0) 0 v x ∂conjugateKernelMeasure g X.kernel t q v
    let M2 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedOrderedTwoJacobian g y 0 v x ∂conjugateKernelMeasure g X.kernel t q v
    ∀ r ∈ Ioc (0 : ℝ) rmin,
    (∀ r' ∈ Icc r (1 / 10 : ℝ),
      twoCoordinateStoppingCost g X.kernel y t q (t - r' ^ 2) (t - σ * r' ^ 2) ≤
        (σ / r' ^ 2) * min (M1 r') (M2 r')) →
    (∀ r' ∈ Icc r 1, ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r' q z) B ∧
      IsStrongSplittingMap g X.kernel t η r' q (splittingLinearAction B z) ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r' q z B i j ≤ η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B‖ < 10 * Real.rpow r' (-η)) →
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j < η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-η)

end RicciFlow.Bamler.Structure
