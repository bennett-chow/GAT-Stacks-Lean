/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPresentationDiagonalSelection

/-! # Closed noncollapsed presentations are closed under genuine diagonals -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The selected original closed rows realize the same target pair, with the
same entropy floor. The new correspondence is supplied by native intrinsic
compact-window realization; no limit geometry is an input. -/
def ClosedPresentationDiagonalData.presentation {L : ℝ}
    {F : Option ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}
    {P : ∀ i, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F (some i))}
    (D : ClosedPresentationDiagonalData F P) :
    ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F none) := by
  classical
  let d := fun k => (P (D.outer k)).depth (D.inner k)
  let g := fun k => (P (D.outer k)).metric (D.inner k)
  let hg := fun k => (P (D.outer k)).ricciFlow (D.inner k)
  let p := fun k => (P (D.outer k)).pole (D.inner k)
  let R := fun k => closedPoleHeatPair (le_refl (0 : ℝ)) (d k) (g k) (hg k) (p k)
  have herror : Tendsto (fun k => closedPresentationDiagonalError k+
      closedPresentationDiagonalError k) atTop (𝓝 0) := by
    simpa only [add_zero] using
      closedPresentationDiagonalError_tendsto.add closedPresentationDiagonalError_tendsto
  have hlocal : ∀ a b : ℝ, ∀ hab : Icc a b ⊆ Iic (0 : ℝ), ∀ ε : ℝ≥0∞, 0 < ε →
      ∀ᶠ k in atTop, ∃ h : Icc a b ⊆ (closedPoleSlab (d k) 0 (le_refl 0)).carrier,
        fDistance ((R k).restrict h) ((F none).restrict hab) (∅ ∩ Icc a b) < ε := by
    intro a b hab ε hε
    filter_upwards [closedPresentationIntegerWindow_eventually a b hab,
      herror.eventually_lt_const hε] with k hW hsmall
    let hrow := closedPresentationRow_window (P (D.outer k)) (D.depth_le k)
    refine ⟨hW.trans hrow,?_⟩
    have hsub := fDistance_restrict_le_of_subset (R k) (F none) hrow
      (closedPresentationIntegerWindow_subset k) hW measurableSet_Icc ∅
    simp only [empty_inter] at hsub ⊢
    exact hsub.trans_lt ((D.distance k).trans hsmall)
  let HC := exists_convergesWithinOnCompacts
    (varyingFamily R (F none)) ordConnected_Iic ∅ hlocal
  let C := HC.choose
  have hC := HC.choose_spec.2.2.2
  exact {
    depth := d
    depth_tendsto := by
      apply tendsto_atTop.mpr
      intro k
      filter_upwards [eventually_ge_atTop k] with j hj
      exact hj.trans (D.depth_le j)
    metric := g
    ricciFlow := hg
    pole := p
    comparison := C
    converges := hC
    entropy := Eventually.of_forall D.entropy }

/-- Generic closure under diagonals on the same closed source N, with one
original L before all inner and outer rows and with the original F none as target. -/
theorem exists_closedNoncollapsedPresentation_diagonal {L : ℝ}
    (F : Option ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))) {A : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (F o).flow) A)
    (hconv : ConvergesWithinOnCompacts F C ∅)
    (P : ∀ i, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F (some i))) :
    Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F none)) := by
  obtain ⟨D⟩ := exists_closedPresentationDiagonalData F C hconv P
  exact ⟨D.presentation⟩

end RicciFlow.VolumeDichotomy
