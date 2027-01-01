/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowSlicingFibers
import RicciFlow.Analysis.Manifold.Coarea.SelectedIntrinsicOscillationBound

/-! # Intrinsic oscillation on the selected actual closed source row

The supplied kernel produces the smooth potential and the exact original-model
weight. Model transport preserves its gradient energy. Consequently the
bounded coarea energy returned by the common-row selector gives the intrinsic
oscillation below, with no additional potential smoothness, weight identity or
energy hypothesis. Uniform genuine slice charts remain geometric inputs.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (p : Y → Prop) :
    MeasurableSpace {x : Y // p x} := borel _
private local instance {Y : Type*} [TopologicalSpace Y] (p : Y → Prop) :
    BorelSpace {x : Y // p x} := ⟨rfl⟩

/-- The actual original source potential on the same realized fiber selected by
`exists_common_actual_closed_row_regular_fibers` obeys whole-intrinsic-ball
oscillation once uniform slice charts and their original Gram upper bound are
produced. No global connectedness of the fiber is required. -/
theorem ClosedUnitRicciSource.selected_fiber_potential_oscillation_le
    (X : ClosedUnitRicciSource.{u} E)
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (htime : X.time = 0) (ha : X.kernelStart ≤ -2)
    (f h : ℝ → X.data.M → ℝ) :
    let g := fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e
    let w := fun t x => ENNReal.ofReal
      (normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2 *
        Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x))
    let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
    ∀ z : RegularTimeTwoScalarFiber (n := 2) g f h w 0
      (((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2),
    let θ := kernelPotential X.data.S.base.metric X.kernel z.time 0 X.data.basepoint
    z.IntrinsicCutoffOscillationBound θ (((2 * (C + 1) + 2 : ℝ≥0) : ℝ)) := by
  intro g w C z θ
  have ht : z.time ∈ Ioo (-2 : ℝ) (-1) := by
    simpa only [zero_sub] using z.time_mem
  have hθold : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ θ :=
    kernelPotential_contMDiff X.isKernel (by linarith only [ha, ht.1])
      (by linarith only [ht.2]) (by simp only [htime, le_refl]) X.data.basepoint
  have hθ : ContMDiff ((𝓘(ℝ, E)).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞ θ :=
    e.contMDiff_transContinuousLinearEquiv_left.mpr hθold
  have hw : ∀ x, w z.time x = ENNReal.ofReal
      (normGradSqFun (g z.time) θ x ^ 2 * Real.exp (-θ x)) := by
    intro x
    dsimp only [g, w, θ]
    rw [normGradSqFun_transContinuousLinearEquiv _ e _ x
      (hθold.mdifferentiableAt (by simp))]
  have hL : ((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2 ≤
      ENNReal.ofReal (((2 * (C + 1) + 2 : ℝ≥0) : ℝ)) := by
    simp only [ENNReal.ofReal_coe_nnreal, ENNReal.coe_add, ENNReal.coe_ofNat, le_refl]
  exact z.intrinsicCutoffOscillationBound hθ hw
    (NNReal.coe_nonneg (2 * (C + 1) + 2)) hL

end RicciFlow.Bamler.Structure
