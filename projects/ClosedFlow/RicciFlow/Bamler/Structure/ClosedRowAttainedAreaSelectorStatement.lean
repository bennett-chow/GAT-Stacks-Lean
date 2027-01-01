/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeUnconditional

/-! # Statements: the stopping-test selector from attained area or kernel mass

Statements only. Bamler III (arXiv:2009.03243v2), Proposition 17.3: the
selector needs only some regular value whose fiber is nonempty at bounded
potential. These statements replace the exact transverse disks `Ψ` of
`exists_common_actual_closed_row_regular_fibers_passing_stopping_test`.

* `ClosedRowAttainedAreaSelectorStatement`: if, on every row, the parameters
  `(t, a, b)` in `(-2,-1) × (-1,1)²` attained at potential at most `F₀` have
  outer measure at least `κ > 0`, the selector conclusion holds with fiber
  energy bound `2(C+1)/κ + 2`.
* `ClosedRowAttainedAreaOfKernelMassStatement`: positive actual kernel mass
  `m₀` of `y(t)⁻¹([-1/2,1/2]²) ∩ {f ≤ F₀}` on a set of times of measure at least
  `1/2` gives a uniform attained area on late rows (good-fiber note:
  Gram-weighted pushforward and target translations).

Mass of preimages of small balls alone would only make the attained set dense,
which does not beat bad sets of unknown vanishing rate; an area bound is the
input that does.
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
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M :=
  borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The parameters `(t, a, b)` attained on row `X` at potential at most `F₀`. -/
def closedRowAttainedSet {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (F₀ : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {p | p.1 ∈ Ioo (-2 : ℝ) (-1) ∧ p.2.1 ∈ Ioo (-1 : ℝ) 1 ∧ p.2.2 ∈ Ioo (-1 : ℝ) 1 ∧
    ∃ x : X.data.M, y 0 p.1 x = p.2.1 ∧ y 1 p.1 x = p.2.2 ∧
      kernelPotential X.data.S.base.metric X.kernel p.1 0 X.data.basepoint x ≤ F₀}

/-- The stopping-test selector from a uniform attained area. -/
def ClosedRowAttainedAreaSelectorStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 → ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  (∀ i, (X i).time = 0) → (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) →
  (∀ i, δ i ≤ 1 / 4) →
  (∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1) →
  (∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular) →
  (∀ i, -A ≤ (X i).entropy) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
    0 (δ i) 1 (X i).data.basepoint (y i)) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel 0 (δ i) 1 (X i).data.basepoint) →
  (∀ i, (X i).almostStatic (δ i)) →
  ∀ (F₀ : ℝ) (κ : ℝ≥0), 0 < κ →
  (∀ i, (κ : ℝ≥0∞) ≤ (volume.prod (volume.prod volume))
    (closedRowAttainedSet (X i) (y i) F₀)) →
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
          (((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) + 2),
        (∀ i, ∃ x : (X i).data.M, y i 0 (z i).time x = (z i).first ∧
          y i 1 (z i).time x = (z i).second ∧
          kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
            (X i).data.basepoint x ≤ F₀) ∧
        ∀ F : ℝ, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
          y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
            kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
              (X i).data.basepoint x ≤ F →
            noStrictStoppingFailure (X i) (y i) (σ (max 1 (Nat.ceil F)))
              (rmin (max 1 (Nat.ceil F))) (z i).time x

/-- Uniform attained area on late rows from positive kernel mass of the
central sublevel set on half of the times. -/
def ClosedRowAttainedAreaOfKernelMassStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 → ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  (∀ i, (X i).time = 0) → (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) →
  (∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1) →
  (∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular) →
  (∀ i, -A ≤ (X i).entropy) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
    0 (δ i) 1 (X i).data.basepoint (y i)) →
  (∀ i, (X i).almostStatic (δ i)) →
  ∀ (F₀ m₀ : ℝ), 0 < m₀ →
  (∀ i, ∃ T : Set ℝ, T ⊆ Ioo (-2 : ℝ) (-1) ∧ ENNReal.ofReal (1 / 2) ≤ volume T ∧
    ∀ t ∈ T, ENNReal.ofReal m₀ ≤ conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      0 (X i).data.basepoint t {x | y i 0 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
        y i 1 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
        kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤ F₀}) →
  ∃ κ : ℝ≥0, 0 < κ ∧ ∀ᶠ i in atTop, (κ : ℝ≥0∞) ≤ (volume.prod (volume.prod volume))
    (closedRowAttainedSet (X i) (y i) F₀)

end RicciFlow.Bamler.Structure
