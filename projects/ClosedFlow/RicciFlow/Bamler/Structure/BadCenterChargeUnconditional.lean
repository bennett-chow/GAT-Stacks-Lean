/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeSelectorEndpoint
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointProof

/-! # The bad-center charge and the stopping-test selector, unconditionally

The projected stopping-failure sets vanish along the actual closed rows, and the
regular-fiber selector passes the stopping test, with the transformed endpoint
supplied by `originalStoppingPairEndpoint` and the charged radius by
`chargedRadiusAtStopStatement`. Only the transverse-disk inputs of the selector
remain as hypotheses.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Unconditional form: for each integer cutoff, fixed stopping parameters make the projected
failures of the stopping test vanish along the rows. -/
theorem exists_stopping_test_projected_bad_tendsto_zero_unconditional
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (m : ℕ) :
    ∃ σ rmin : ℝ, σ ∈ Ioc (0 : ℝ) (1 / 2) ∧ rmin ∈ Ioc (0 : ℝ) (1 / 10) ∧
    ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
      (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
    (∀ i, (X i).time = 0) → (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) →
    (∀ i, (X i).kernelStart ≤ splittingStart (X i).time (δ i) 1) →
    (∀ i, Icc (X i).kernelStart (X i).time ⊆ (X i).domain.regular) →
    (∀ i, -A ≤ (X i).entropy) → (∀ i, (X i).almostStatic (δ i)) →
    (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel 0 (δ i) 1
      (X i).data.basepoint (y i)) →
    Tendsto (fun i => (volume.prod (volume.prod volume))
      (closedRowProjectedBadSet (X i) (y i)
        (fun _ t x => noStrictStoppingFailure (X i) (y i) σ rmin t x) m)) atTop (𝓝 0) :=
  exists_stopping_test_projected_bad_tendsto_zero originalStoppingPairEndpoint
    chargedRadiusAtStopStatement hdim A m

/-- Common regular fibers on the closed rows whose points below each real
potential cutoff pass the stopping test, eventually along the rows. Unconditional. -/
theorem exists_common_actual_closed_row_regular_fibers_passing_stopping_test
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (htime : ∀ i, (X i).time = 0) (hδpos : ∀ i, 0 < δ i) (hδ : Tendsto δ atTop (𝓝 0))
    (hδ4 : ∀ i, δ i ≤ 1 / 4)
    (ha : ∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1)
    (hJ : ∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular)
    (hN : ∀ i, -A ≤ (X i).entropy)
    (hy : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
      0 (δ i) 1 (X i).data.basepoint (y i))
    (hss : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel
      0 (δ i) 1 (X i).data.basepoint)
    (hst : ∀ i, (X i).almostStatic (δ i))
    (Ψ : ∀ i, ℝ → EuclideanSpace ℝ (Fin 2) → (X i).data.M) (F₀ : ℝ)
    (hΨdiff : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) → ∀ z ∈ Metric.closedBall 0 3,
      DifferentiableAt ℝ (fun z => WithLp.toLp 2 (fun j => y i j t (Ψ i t z))) z)
    (hΨderiv : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) → ∀ z ∈ Metric.closedBall 0 3,
      ‖fderiv ℝ (fun z => WithLp.toLp 2 (fun j => y i j t (Ψ i t z))) z -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 4)
    (hΨcenter : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) →
      ‖WithLp.toLp 2 (fun j => y i j t (Ψ i t 0))‖ ≤ 1 / 4)
    (hΨpotential : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) → ∀ z ∈ Metric.closedBall 0 3,
      kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint
        (Ψ i t z) ≤ F₀) :
    ∃ σ rmin : ℕ → ℝ, (∀ m, σ m ∈ Ioc (0 : ℝ) (1 / 2) ∧ rmin m ∈ Ioc (0 : ℝ) (1 / 10)) ∧
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      let g4 := fun i t => ((X i).data.S.base.metric t).transContinuousLinearEquiv e
      let w := fun i t x => ENNReal.ofReal
        (normGradSqFun ((X i).data.S.base.metric t)
          (kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint) x ^ 2 *
          Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
            (X i).data.basepoint x))
      let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
      ∃ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y i 0) (y i 1) (w i) 0
          (((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2),
        (∀ i, ∃ x : (X i).data.M, y i 0 (z i).time x = (z i).first ∧
          y i 1 (z i).time x = (z i).second ∧
          kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
            (X i).data.basepoint x ≤ F₀) ∧
        ∀ F : ℝ, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
          y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
            kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
              (X i).data.basepoint x ≤ F →
            noStrictStoppingFailure (X i) (y i) (σ (max 1 (Nat.ceil F)))
              (rmin (max 1 (Nat.ceil F))) (z i).time x :=
  exists_common_actual_closed_row_regular_fibers_of_endpoint originalStoppingPairEndpoint
    hdim A X δ y htime hδpos hδ hδ4 ha hJ hN hy hss hst Ψ F₀ hΨdiff hΨderiv hΨcenter hΨpotential

end RicciFlow.Bamler.Structure
