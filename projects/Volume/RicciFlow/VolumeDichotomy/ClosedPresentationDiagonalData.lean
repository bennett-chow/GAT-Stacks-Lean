/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation
import RicciFlow.Bamler.MetricFlow.PairConvergenceRealizationCompact
import RicciFlow.Bamler.MetricFlow.PairConvergenceUniqueness
import RicciFlow.Bamler.MetricFlow.PairIntrinsicTriangle
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Actual row data for a diagonal of closed noncollapsed presentations -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The fixed window used at diagonal stage k. -/
def closedPresentationIntegerWindow (k : ℕ) : Set ℝ := Icc (-((k : ℝ)+1)) 0

theorem closedPresentationIntegerWindow_subset (k : ℕ) :
    closedPresentationIntegerWindow k ⊆ Iic (0 : ℝ) := fun _ ht => ht.2

/-- A vanishing positive intrinsic-distance budget, independent of every row. -/
def closedPresentationDiagonalError (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((k : ℝ)+1)⁻¹)

theorem closedPresentationDiagonalError_pos (k : ℕ) :
    0 < closedPresentationDiagonalError k := ENNReal.ofReal_pos.mpr (by positivity)

theorem closedPresentationDiagonalError_tendsto :
    Tendsto closedPresentationDiagonalError atTop (𝓝 0) := by
  have hh : Tendsto (fun k : ℕ => ((k : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  change Tendsto (fun k : ℕ => ENNReal.ofReal (((k : ℝ)+1)⁻¹)) atTop (𝓝 0)
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hh

theorem closedPresentationIntegerWindow_eventually (a b : ℝ)
    (hab : Icc a b ⊆ Iic (0 : ℝ)) :
    ∀ᶠ k : ℕ in atTop, Icc a b ⊆ closedPresentationIntegerWindow k := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (-a))] with k hk t ht
  exact ⟨by linarith [ht.1],hab ht⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The genuine closed row of the supplied presentation. -/
abbrev closedPresentationRow {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl (0 : ℝ)) L Q)
    (j : ℕ) := closedPoleHeatPair (le_refl (0 : ℝ)) (P.depth j)
      (P.metric j) (P.ricciFlow j) (P.pole j)

theorem closedPresentationRow_window {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl (0 : ℝ)) L Q)
    {j k : ℕ} (hk : k ≤ P.depth j) :
    closedPresentationIntegerWindow k ⊆ (closedPoleSlab (P.depth j) 0 (le_refl 0)).carrier := by
  intro t ht
  refine ⟨?_,ht.2⟩
  have hc : (k : ℝ) ≤ P.depth j := by exact_mod_cast hk
  linarith [ht.1]

/-- Both distances and the entropy belong to the same selected inner row. -/
structure ClosedPresentationDiagonalData {L : ℝ}
    (F : Option ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (P : ∀ i, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F (some i))) where
  outer : ℕ → ℕ
  inner : ℕ → ℕ
  outer_le : ∀ k, k ≤ outer k
  depth_le : ∀ k, k ≤ (P (outer k)).depth (inner k)
  entropy : ∀ k, L ≤ pointedNashEntropy ((P (outer k)).metric (inner k))
    (heatKernelOverOfLocallySmooth ((P (outer k)).metric (inner k)) ordConnected_Icc
      ((P (outer k)).ricciFlow (inner k)).locallySmooth) (0-1) 0 ((P (outer k)).pole (inner k))
  distance : ∀ k, fDistance
    ((closedPresentationRow (P (outer k)) (inner k)).restrict
      (closedPresentationRow_window (P (outer k)) (depth_le k)))
    ((F none).restrict (closedPresentationIntegerWindow_subset k)) ∅ <
      closedPresentationDiagonalError k + closedPresentationDiagonalError k

/-- The selected outer rows also escape every finite prefix. -/
theorem ClosedPresentationDiagonalData.outer_tendsto {L : ℝ}
    {F : Option ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}
    {P : ∀ i, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F (some i))}
    (D : ClosedPresentationDiagonalData F P) : Tendsto D.outer atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  exact hn.trans (D.outer_le n)

end RicciFlow.VolumeDichotomy
