/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRebasedNativeConvergence
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence

/-! # Point convergence in the actual varying-row subsequence

The proof works interval by interval, without converting a generic
Option.map correspondence into a varying-family correspondence.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Actual varying-family point convergence survives an increasing source
subsequence, with the retained time set unchanged. -/
theorem original_varying_points_subsequence_converge
    {I : ℕ → Set ℝ} {L A J : Set ℝ}
    {P : ∀ k, MetricFlowPair.{u} (I k)} {Q : MetricFlowPair.{u} L}
    (C : Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (X : ∀ o, (varyingFamily P Q o).flow.SpaceTime)
    (hX : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J) :
    let Y : ∀ o,
        (varyingFamily (I := I ∘ κ) (fun k => P (κ k)) Q o).flow.SpaceTime :=
      fun o => match o with
      | none => X none
      | some k => X (some (κ k))
    (varyingReindex C κ).PointConvergesWithin
      (fun o => (Y o).time) (fun o => (Y o).point) J := by
  intro Y
  refine ⟨hX.1.comp hκ.tendsto_atTop, fun a b hab => ?_⟩
  exact (hX.2 a b hab).comp_strictMono hκ

end RicciFlow.VolumeDichotomy
