/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.WaitingPointLocalization
import RicciFlow.Bamler.MetricFlow.PairTerminalPointConvergence
/-! # Waiting localization from compact pair convergence
Singleton terminal slices supply terminal point convergence. Compact pair convergence
supplies the common time windows and conullness, so no separate localization or
terminal convergence input is required.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
/-- Construct the source slab, positive waiting margin and finite Pstar localization
from actual compact pair convergence and an interior point-convergent family. -/
theorem ConvergesWithinOnCompacts.exists_waiting_parabolic_localization
    (h : ConvergesWithinOnCompacts P C ∅)
    (hfull : ∀ k, (P (some k)).IsFullyDefinedOn (I (some k)))
    (hi : ∀ o, (P o).times.OrdConnected)
    (hleft : ∀ t ∈ (P none).times, ∃ s ∈ (P none).times, s < t)
    {H : ℝ≥0} (hH : (P none).flow.IsHConcentrated H)
    {T τ₀ : ℝ} (hT : ∀ o, IsGreatest (P o).times T)
    (hsub : ∀ o, Subsingleton ((P o).flow.Slice ⟨T, (hT o).1⟩))
    (hτ₀ : 0 < τ₀) (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (P (some k)).times)
    (x : ∀ o, (P o).flow.Slice ⟨T, (hT o).1⟩) (y : ∀ o, (P o).flow.SpaceTime)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    (ht : ((y none).time : ℝ) < T) :
    ∃ (a : ℝ) (R m δ : ℝ≥0), 0 < R ∧ 0 < δ ∧
      a < ((y none).time : ℝ) ∧ a ≤ T - m - 2 * δ ∧ (δ : ℝ) ≤ τ₀ ∧ a ≤ T - τ₀ ∧
      (∀ᶠ k in atTop, Icc a T ⊆ (P (some k)).times) ∧
      ∀ᶠ k in atTop, ∃ hb : T - m ∈ (P (some k)).times,
        y (some k) ∈ (P (some k)).flow.parabolicNeighborhood
          ⟨⟨T, (hT (some k)).1⟩, x (some k)⟩ R m 0 hb := by
  apply Correspondence.exists_waiting_parabolic_localization
    (fun a b hab => (h a b (hab.trans (P none).subset)).1) hi hleft hH hT hτ₀ hanchor
    (fun a b hab => ?_) x y (h.pointConvergesWithin_of_singleton_terminal hT hsub x) hy ht
  exact (h a b (hab.trans (P none).subset)).2.1.mono fun k hk => hk.1.trans (hfull k)
end Bamler.MetricFlowPair
