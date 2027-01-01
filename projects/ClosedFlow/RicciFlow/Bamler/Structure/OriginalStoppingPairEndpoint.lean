/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalPositiveStoppingRadius
import RicciFlow.Bamler.Structure.ShiftedStrongSplitting
import RicciFlow.Bamler.Structure.SplittingGramClosedStrongEndpoint

/-! # The transformed strong pair at an original positive stop (statement)

Bamler III, arXiv:2009.03243v2, `Prop_Transformation_Theorem` applied in the
proof of `Prop_good_fibers` (Proposition 17.3) at a positive stopping radius.

This module only names the target endpoint as a proposition, so that the
bad-center charge and fiber-selection work can consume it as an explicit
hypothesis. It is proved as `originalStoppingPairEndpoint` in
`OriginalStoppingPairEndpointProof.lean`. The pole is the retained pole `(q, t)` of the
actual original closed row, the coordinates are the original ones shifted by
their value at the pole, and the kernel is the original kernel.

Quantifier order follows the handoff: the pair tolerance `η`, then the stopping
tolerance `σ` (any `σ ≤ σ₀`), then the fixed upper range `rmin` and the original
row threshold `δ₀`, all before the source.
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

/-- The shifted original coordinates at a retained pole `(q, t)`. -/
def poleShiftedCoordinates {M : Type*} {k : ℕ} (y : Fin k → ℝ → M → ℝ) (t : ℝ) (q : M) :
    Fin k → ℝ → M → ℝ :=
  fun i s x => y i s x - y i t q

/-- **Target endpoint (Chat A).** For the arbitrary entropy bound `A` and potential
cutoff `F`, a pair tolerance `η` is fixed first; for every small stopping tolerance
`σ` there is a fixed upper range `rmin` and an original threshold `δ₀` such that on
every actual closed four-dimensional row, at every retained pole with a strict
failure at `0 < rb < rmin`, the positive stop `ρ ∈ (rb, rmin)` has

* the equality/strict-passage conclusions of
  `exists_original_row_positive_stopping_radius_threshold`;
* a positive lower-triangular normalizer `Aρ` of the averaged Gram matrix of the
  shifted original pair at `(q, t)` on the `η`-band at scale `ρ`, whose transform is
  `η`-strong, with diagonal entries `> 1 - η` and operator norm `< 10 ρ^(-η)`;
* the transformed prefix lower bounds `ρ²/4 ≤ (Aρ)₀₀ M₁(ρ)` and `ρ²/4 ≤ det Aρ · M₂(ρ)`
  for the raw half-age integrals (the input of the bad-center charge);
* the strong normalized branch at every radius in `[ρ, 1]` (which with
  `positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch`
  gives the relative growth bound), agreeing with `Aρ` at `ρ`. -/
def OriginalStoppingPairEndpointStatement : Prop :=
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
    ∀ rb ∈ Ioo (0 : ℝ) rmin,
    0 < twoCoordinateStoppingDefect X.data.S.base.metric X.kernel y t q σ rb →
    let g := X.data.S.base.metric
    let z := poleShiftedCoordinates y t q
    let M1 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedGradientLength g (y 0) 0 v x ∂conjugateKernelMeasure g X.kernel t q v
    let M2 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedOrderedTwoJacobian g y 0 v x ∂conjugateKernelMeasure g X.kernel t q v
    ∃ ρ ∈ Ioo rb rmin,
      twoCoordinateStoppingCost g X.kernel y t q (t - ρ ^ 2) (t - σ * ρ ^ 2) =
        (σ / ρ ^ 2) * min (M1 ρ) (M2 ρ) ∧
      (∀ r ∈ Ioc ρ (1 / 10 : ℝ),
        twoCoordinateStoppingCost g X.kernel y t q (t - r ^ 2) (t - σ * r ^ 2) <
          (σ / r ^ 2) * min (M1 r) (M2 r)) ∧
      ∃ Aρ : Matrix (Fin 2) (Fin 2) ℝ,
        IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η ρ q z) Aρ ∧
        IsStrongSplittingMap g X.kernel t η ρ q (splittingLinearAction Aρ z) ∧
        (∀ i j, transformedSplittingGramError g X.kernel t η ρ q z Aρ i j ≤ η) ∧
        (∀ i, 1 - η < Aρ i i) ∧
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Aρ‖ < 10 * Real.rpow ρ (-η) ∧
        ρ ^ 2 / 4 ≤ Aρ 0 0 * M1 ρ ∧ ρ ^ 2 / 4 ≤ Aρ.det * M2 ρ ∧
        ∀ r ∈ Icc ρ 1, ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
          IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
          IsStrongSplittingMap g X.kernel t η r q (splittingLinearAction B z) ∧
          (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
          (∀ i, 1 - η < B i i) ∧
          ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-η) ∧
          (r = ρ → B = Aρ)

end RicciFlow.Bamler.Structure
