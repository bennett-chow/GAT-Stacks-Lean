/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeVitali
import RicciFlow.Bamler.Structure.OriginalSlicingChargeMeasure

/-! # Statement: one charged radius at every transformed stop

Statement only (proved in `BadCenterChargeRadius.lean`). At a retained pole
of an actual closed row with the transformed stopping data of
`OriginalStoppingPairEndpointStatement`, a small regularization and small
total charge, one P-star ball below a fixed radius carries positive charge
and controls the projected fivefold box. All constants precede the row.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal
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

/-- One charged dyadic radius at every transformed stop. -/
def ChargedRadiusAtStopStatement : Prop :=
  ∃ η₁ : ℝ, 0 < η₁ ∧
  ∀ η ∈ Ioc (0 : ℝ) η₁, ∀ (A F σ α : ℝ), σ ∈ Ioc (0 : ℝ) (1 / 2) →
    α ∈ Ioc (0 : ℝ) (1 / 30720) →
  ∃ K Rmax : ℝ≥0, 0 < Rmax ∧ ∃ mstar : ℝ, 0 < mstar ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E], Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
  ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) (1 / 512) → δ ≤ η / 32 →
  X.kernelStart ≤ splittingStart X.time δ 1 →
  Icc X.kernelStart X.time ⊆ X.domain.regular →
  -A ≤ X.entropy → X.almostStatic δ →
  ∀ (y : Fin 2 → ℝ → X.data.M → ℝ),
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ {t ρ β : ℝ}, t ∈ Icc (-2 : ℝ) (-1) → ρ ∈ Ioc (0 : ℝ) (1 / 10) → 0 < β →
  ∀ q : X.data.M,
  kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F →
  let g := X.data.S.base.metric
  let z := poleShiftedCoordinates y t q
  let M1 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
    regularizedGradientLength g (y 0) 0 v x ∂conjugateKernelMeasure g X.kernel t q v
  let M2 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
    regularizedOrderedTwoJacobian g y 0 v x ∂conjugateKernelMeasure g X.kernel t q v
  twoCoordinateStoppingCost g X.kernel y t q (t - ρ ^ 2) (t - σ * ρ ^ 2) =
    (σ / ρ ^ 2) * min (M1 ρ) (M2 ρ) →
  ∀ Aρ : Matrix (Fin 2) (Fin 2) ℝ,
  IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η ρ q z) Aρ →
  (∀ i, 1 - η < Aρ i i) →
  ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Aρ‖ < 10 * Real.rpow ρ (-η) →
  ρ ^ 2 / 4 ≤ Aρ 0 0 * M1 ρ → ρ ^ 2 / 4 ≤ Aρ.det * M2 ρ →
  (∀ r ∈ Icc ρ 1, ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
    IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
    IsStrongSplittingMap g X.kernel t η r q (splittingLinearAction B z)) →
  2 * β ≤ σ * (1 - η) * ρ ^ (2 * η) / 800 →
  (X.slicingChargeMeasure y α β univ).toReal ≤ mstar →
  ∃ R : ℝ≥0, 0 < R ∧ R ≤ Rmax ∧ t ≤ X.time ∧
    X.kernelStart ≤ t - ((5 * R) ^ 2 : ℝ≥0) ∧
    0 < X.slicingChargeMeasure y α β (kernelParabolicBall X.isKernel (q, t) R) ∧
    (volume.prod (volume.prod volume))
      ((fun w : X.data.M × ℝ => (w.2, y 0 w.2 w.1, y 1 w.2 w.1)) ''
        kernelParabolicBall X.isKernel (q, t) (5 * R)) ≤
      (K : ℝ≥0∞) * X.slicingChargeMeasure y α β (kernelParabolicBall X.isKernel (q, t) R)

end RicciFlow.Bamler.Structure
