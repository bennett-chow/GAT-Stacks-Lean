/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPresentationPoleRows
import RicciFlow.Bamler.MetricFlow.PairWaitingPointLocalization

/-! # Waiting localization on the original closed rows

Compact convergence localizes every strictly past convergent source point in
one terminal P-star neighborhood, with a uniform earlier time buffer. The
source slices, comparison and original closed kernels are unchanged.
-/
noncomputable section
open RicciFlow.Geometry
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open Bamler.SmoothFlow
open scoped Topology NNReal Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The native waiting localization applies to the literal original rows,
without a source-left-open assumption or an independently supplied chart. -/
theorem exists_original_waiting_localization (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h)
    (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (hX : P.comparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    (hpast : ((X none).time : ℝ) < h) :
    ∃ a : ℝ, ∃ R m δ : ℝ≥0, 0 < R ∧ 0 < δ ∧
      a < ((X none).time : ℝ) ∧ a ≤ h - (m : ℝ) - 2 * δ ∧
      δ ≤ 1 ∧ a ≤ h - 1 ∧
      (∀ᶠ k in atTop, Icc a h ⊆ (P.poleRows (some k)).times) ∧
      ∀ᶠ k in atTop, ∃ hb : h - (m : ℝ) ∈ (P.poleRows (some k)).times,
        X (some k) ∈ (P.poleRows (some k)).flow.parabolicNeighborhood
          (P.terminalRow k) R m 0 hb := by
  have htop (o : Option ℕ) : IsGreatest (P.poleRows o).times h := by
    cases o with
    | none => exact full.symm ▸ isGreatest_Iic
    | some k => exact P.rowGreatest k
  have hsingle (o : Option ℕ) :
      Subsingleton ((P.poleRows o).flow.Slice ⟨h, (htop o).1⟩) := by
    cases o with
    | none => exact hterminal.choose_spec
    | some k => exact (P.row_concentrated_singleton k).2.choose_spec
  let terminal (o : Option ℕ) : (P.poleRows o).flow.Slice ⟨h, (htop o).1⟩ :=
    Classical.choice ((P.poleRows o).nonempty_slice _)
  have hdepth : Tendsto (fun k => (P.depth k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hanchor : ∀ᶠ k in atTop, h - (1 : ℝ≥0) ∈ (P.poleRows (some k)).times := by
    filter_upwards [hdepth.eventually (eventually_ge_atTop (1 - h))] with k hk
    change -((P.depth k : ℝ) + 1) ≤ h - 1 ∧ h - 1 ≤ h
    constructor <;> linarith
  have hi (o : Option ℕ) : OrdConnected (P.poleRows o).times := by
    cases o with
    | none => exact full.symm ▸ ordConnected_Iic
    | some k => exact ordConnected_Icc
  have hleft : ∀ t ∈ Q.times, ∃ s ∈ Q.times, s < t := by
    intro t ht
    refine ⟨t - 1, ?_, by linarith⟩
    rw [full] at ht ⊢
    exact (sub_le_self t zero_le_one).trans ht
  obtain ⟨a, R, m, δ, hR, hδ, ha₁, ha₂, hδ₁, ha₃, hs, hp⟩ :=
    P.converges.exists_waiting_parabolic_localization
      (fun _ => Subset.rfl) hi hleft hH htop hsingle
      (show (0 : ℝ) < 1 by norm_num) hanchor terminal X hX hpast
  refine ⟨a, R, m, δ, hR, hδ, ha₁, ha₂, ?_, ha₃, hs, ?_⟩
  · exact_mod_cast hδ₁
  · simpa only [terminal, terminalRow] using hp
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
