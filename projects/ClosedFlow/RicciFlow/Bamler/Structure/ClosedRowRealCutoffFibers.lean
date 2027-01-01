/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowSlicingFibers

/-! # Every real cutoff on the same actual regular fiber sequence

The projected failures on each integer potential sublevel have small measure.
One common regular nonempty fiber sequence then works eventually for EVERY
fixed real cutoff. The actual source tests, transverse disk geometry, and
vanishing projected-image assumptions remain visible.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- One actual regular nonempty fiber per row serves every fixed real
potential cutoff eventually, with one uniformly bounded energy and the same
fixed finite-sublevel witness. No cutoff-dependent fibers are chosen. -/
theorem exists_common_actual_closed_row_regular_fibers_on_real_cutoffs
    (hdim : Module.finrank ℝ E = 4) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (htime : ∀ i, (X i).time = 0) (hδ : ∀ i, δ i ≤ 1 / 4)
    (ha : ∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1)
    (hJ : ∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular)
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
        (Ψ i t z) ≤ F₀)
    (P : ∀ i, ℕ → ℝ → (X i).data.M → Prop)
    (B : ℕ → ℕ → Set (ℝ × (ℝ × ℝ))) (hB : ∀ i m, MeasurableSet (B i m))
    (hsmall : ∀ m, Tendsto (fun i => (volume.prod (volume.prod volume)) (B i m))
      atTop (𝓝 0))
    (hbad : ∀ i (m : ℕ) t, t ∈ Ioo (-2 : ℝ) (-1) → ∀ x : (X i).data.M,
      y i 0 t x ∈ Ioo (-1 : ℝ) 1 → y i 1 t x ∈ Ioo (-1 : ℝ) 1 →
      kernelPotential (X i).data.S.base.metric (X i).kernel t 0
        (X i).data.basepoint x ≤ (m : ℝ) →
      ¬ P i m t x → (t, (y i 0 t x, y i 1 t x)) ∈ B i m) :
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
              (X i).data.basepoint x ≤ F → P i (max 1 (Nat.ceil F)) (z i).time x := by
  classical
  let Good := fun i (m : ℕ) t (x : (X i).data.M) =>
    kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤
      (m : ℝ) → P i m t x
  obtain ⟨e, z, hzwitness, hzgood⟩ := exists_common_actual_closed_row_regular_fibers
    hdim X δ y htime hδ ha hJ hy hss hst Ψ F₀ hΨdiff hΨderiv hΨcenter hΨpotential
    Good B hB hsmall (by
      intro i m t ht x hx₀ hx₁ hnot
      dsimp only [Good] at hnot
      obtain ⟨hcut, hfail⟩ := not_imp.mp hnot
      exact hbad i m t ht x hx₀ hx₁ hcut hfail)
  refine ⟨e, z, hzwitness, ?_⟩
  intro F
  let m : ℕ := max 1 (Nat.ceil F)
  have hFm : F ≤ (m : ℝ) :=
    (Nat.le_ceil F).trans (by exact_mod_cast le_max_right 1 (Nat.ceil F))
  filter_upwards [hzgood m] with i hi
  intro x hx₀ hx₁ hF
  exact hi x hx₀ hx₁ (hF.trans hFm)

end RicciFlow.Bamler.Structure
