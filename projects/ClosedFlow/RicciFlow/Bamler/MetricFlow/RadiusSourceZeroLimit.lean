/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.NaturalTopology
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
/-! # Vanishing source radii outside a fixed capture locus
For an actual correspondence, positive source liminf under every strict index map
captures the same original locus. Along any fixed strict subsequence, every point
sequence converging outside that locus therefore has radius tending to zero.
The compact ENNReal limsup argument retains native composed-index convergence.
No openness, continuity, finite-radius conversion or new selection is required.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
/-- Positive native-subsequence liminf capture forces zero along the SAME selected sequence. -/
theorem tendsto_zero_of_source_liminf_capture_subseq
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} F A)
    (R : ∀ k, (F (some k)).SpaceTime → ℝ≥0∞)
    (U : Set (F none).SpaceTime) (z : (F none).SpaceTime) (hz : z ∉ U)
    (hpositive : ∀ (κ : ℕ → ℕ), StrictMono κ →
      ∀ xs : ∀ k, (F (some (κ k))).SpaceTime,
        let X : ∀ o, (F (Option.map κ o)).SpaceTime := fun o => match o with
          | none => z | some k => xs k
        (C.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) J →
        0 < liminf (fun k => R (κ k) (xs k)) atTop → z ∈ U)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (xs : ∀ k, (F (some (σ k))).SpaceTime) :
    let X : ∀ o, (F (Option.map σ o)).SpaceTime := fun o => match o with
      | none => z | some k => xs k
    (C.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) J →
    Tendsto (fun k => R (σ k) (xs k)) atTop (𝓝 0) := by
  intro X hx
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  by_contra! hpos
  obtain ⟨η, hη, hlim⟩ := (MapClusterPt.limsup
    (u := fun k => R (σ k) (xs k)) (f := atTop)).tendsto_subseq
  have hrad : 0 < liminf (fun k => R (σ (η k)) (xs (η k))) atTop :=
    hlim.liminf_eq.symm ▸ hpos
  have hpoint := hx.comp_strictMono hη
  apply hz
  apply hpositive (σ ∘ η) (hσ.comp hη) (fun k => xs (η k))
  · exact ⟨hpoint.1, fun a b hab => hpoint.2 a b hab⟩
  · exact hrad
end Bamler.MetricFlow.Correspondence
