/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelector
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaUnconditional

/-! # The stopping-test selector on the Proposition 17.3 rows

Bamler III (arXiv:2009.03243v2), Proposition 17.3, disk-free stopping-test
selector. On `NormalizedTwoSplitRows`, the attained area is bounded below on a
tail (`closedRowAttainedAreaOfNormalizedRows`); every other hypothesis of the
selector `closedRowAttainedAreaSelector` is a field of the row structure. So on
the shifted rows `i ↦ X (i + N)` the selector conclusion holds with no further
hypothesis.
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

/-- The stopping-test selector on normalized rows, after a shift `N`. -/
def ClosedRowAttainedAreaSelectorRowsStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 → ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∃ (N : ℕ) (F₀ : ℝ) (κ : ℝ≥0), 0 < κ ∧
    ∃ σ rmin : ℕ → ℝ, (∀ m, σ m ∈ Ioc (0 : ℝ) (1 / 2) ∧ rmin m ∈ Ioc (0 : ℝ) (1 / 10)) ∧
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      let g4 := fun i t => ((X (i + N)).data.S.base.metric t).transContinuousLinearEquiv e
      let w := fun i t x => ENNReal.ofReal
        (normGradSqFun ((X (i + N)).data.S.base.metric t)
          (kernelPotential (X (i + N)).data.S.base.metric (X (i + N)).kernel t 0
            (X (i + N)).data.basepoint) x ^ 2 *
          Real.exp (-kernelPotential (X (i + N)).data.S.base.metric (X (i + N)).kernel t 0
            (X (i + N)).data.basepoint x))
      let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
      ∃ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y (i + N) 0) (y (i + N) 1) (w i) 0
          (((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) + 2),
        (∀ i, ∃ x : (X (i + N)).data.M, y (i + N) 0 (z i).time x = (z i).first ∧
          y (i + N) 1 (z i).time x = (z i).second ∧
          kernelPotential (X (i + N)).data.S.base.metric (X (i + N)).kernel (z i).time 0
            (X (i + N)).data.basepoint x ≤ F₀) ∧
        ∀ F : ℝ, ∀ᶠ i in atTop, ∀ x : (X (i + N)).data.M,
          y (i + N) 0 (z i).time x = (z i).first → y (i + N) 1 (z i).time x = (z i).second →
            kernelPotential (X (i + N)).data.S.base.metric (X (i + N)).kernel (z i).time 0
              (X (i + N)).data.basepoint x ≤ F →
            noStrictStoppingFailure (X (i + N)) (y (i + N)) (σ (max 1 (Nat.ceil F)))
              (rmin (max 1 (Nat.ceil F))) (z i).time x

/-- **Common regular fibers passing the stopping test on normalized rows.** -/
theorem exists_common_actual_closed_row_regular_fibers_of_normalizedRows
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 4) {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}
    (h : NormalizedTwoSplitRows A X δ y) :
    ∃ (N : ℕ) (F₀ : ℝ) (κ : ℝ≥0), 0 < κ ∧
    ∃ σ rmin : ℕ → ℝ, (∀ m, σ m ∈ Ioc (0 : ℝ) (1 / 2) ∧ rmin m ∈ Ioc (0 : ℝ) (1 / 10)) ∧
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      let g4 := fun i t => ((X (i + N)).data.S.base.metric t).transContinuousLinearEquiv e
      let w := fun i t x => ENNReal.ofReal
        (normGradSqFun ((X (i + N)).data.S.base.metric t)
          (kernelPotential (X (i + N)).data.S.base.metric (X (i + N)).kernel t 0
            (X (i + N)).data.basepoint) x ^ 2 *
          Real.exp (-kernelPotential (X (i + N)).data.S.base.metric (X (i + N)).kernel t 0
            (X (i + N)).data.basepoint x))
      let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
      ∃ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y (i + N) 0) (y (i + N) 1) (w i) 0
          (((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) + 2),
        (∀ i, ∃ x : (X (i + N)).data.M, y (i + N) 0 (z i).time x = (z i).first ∧
          y (i + N) 1 (z i).time x = (z i).second ∧
          kernelPotential (X (i + N)).data.S.base.metric (X (i + N)).kernel (z i).time 0
            (X (i + N)).data.basepoint x ≤ F₀) ∧
        ∀ F : ℝ, ∀ᶠ i in atTop, ∀ x : (X (i + N)).data.M,
          y (i + N) 0 (z i).time x = (z i).first → y (i + N) 1 (z i).time x = (z i).second →
            kernelPotential (X (i + N)).data.S.base.metric (X (i + N)).kernel (z i).time 0
              (X (i + N)).data.basepoint x ≤ F →
            noStrictStoppingFailure (X (i + N)) (y (i + N)) (σ (max 1 (Nat.ceil F)))
              (rmin (max 1 (Nat.ceil F))) (z i).time x := by
  obtain ⟨F₀, κ, hκ, hev⟩ := closedRowAttainedAreaOfNormalizedRows.{u, uE} E hdim A X δ y h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have h' := h.shift N
  exact ⟨N, F₀, κ, hκ, closedRowAttainedAreaSelector.{u, uE} E hdim A (fun i => X (i + N))
    (fun i => δ (i + N)) (fun i => y (i + N)) h'.time_eq h'.tolerance_pos
    h'.tolerance_tendsto h'.tolerance_le h'.kernel_start h'.regular h'.entropy h'.split
    h'.selfsimilar h'.static F₀ κ hκ (fun i => hN (i + N) (Nat.le_add_left N i))⟩

/-- **The stopping-test selector on normalized rows**, unconditionally. -/
theorem closedRowAttainedAreaSelectorRows : ClosedRowAttainedAreaSelectorRowsStatement.{u, uE} :=
  fun _ _ _ _ hdim _ _ _ _ h =>
    exists_common_actual_closed_row_regular_fibers_of_normalizedRows hdim h

end RicciFlow.Bamler.Structure
