/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWaitingBall
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact

/-! # Waiting localization directly on selected original rows -/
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

/-- The native waiting theorem on a generic reindex of the original rows;
no conversion to a separately constructed presentation is required. -/
theorem exists_reindexed_original_terminal_ball (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h)
    (X : ∀ o, (P.poleRows (o.map σ)).flow.SpaceTime)
    (hX : (P.comparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    (hpast : ((X none).time : ℝ) < h) :
    ∃ R : ℝ≥0, 1 ≤ R ∧ ∀ᶠ k in atTop,
      -((P.depth (σ k) : ℝ) + 1) ≤ h - 2 * (R : ℝ) ^ 2 ∧
      ∃ hb : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ k))).times,
        X (some k) ∈ (P.poleRows (some (σ k))).flow.parabolicBall
          (P.terminalRow (σ k)) R hb := by
  have htop (o : Option ℕ) : IsGreatest (P.poleRows (o.map σ)).times h := by
    cases o with
    | none => exact full.symm ▸ isGreatest_Iic
    | some k => exact P.rowGreatest (σ k)
  have hsingle (o : Option ℕ) :
      Subsingleton ((P.poleRows (o.map σ)).flow.Slice ⟨h, (htop o).1⟩) := by
    cases o with
    | none => exact hterminal.choose_spec
    | some k => exact (P.row_concentrated_singleton (σ k)).2.choose_spec
  let terminal (o : Option ℕ) : (P.poleRows (o.map σ)).flow.Slice ⟨h, (htop o).1⟩ := by
    cases o with
    | none => exact Classical.choice ((P.poleRows none).nonempty_slice _)
    | some k => exact (P.terminalRow (σ k)).point
  have hdepth : Tendsto (fun k => (P.depth (σ k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop)
  have hanchor : ∀ᶠ k in atTop, h - (1 : ℝ≥0) ∈ (P.poleRows (some (σ k))).times := by
    filter_upwards [hdepth.eventually (eventually_ge_atTop (1 - h))] with k hk
    change -((P.depth (σ k) : ℝ) + 1) ≤ h - 1 ∧ h - 1 ≤ h
    constructor <;> linarith
  have hi (o : Option ℕ) : OrdConnected (P.poleRows (o.map σ)).times := by
    cases o with
    | none => exact full.symm ▸ ordConnected_Iic
    | some k => exact ordConnected_Icc
  have hleft : ∀ t ∈ Q.times, ∃ s ∈ Q.times, s < t := by
    intro t ht
    refine ⟨t - 1, ?_, by linarith⟩
    rw [full] at ht ⊢
    exact (sub_le_self t zero_le_one).trans ht
  obtain ⟨a, A, m, δ, hA, hδ, ha₁, ha₂, hδ₁, ha₃, hs, hloc⟩ :=
    (P.converges.comp_strictMono hσ).exists_waiting_parabolic_localization
      (fun _ => Subset.rfl) hi hleft hH htop hsingle
      (show (0 : ℝ) < 1 by norm_num) hanchor terminal X hX hpast
  let R : ℝ≥0 := A + m + 2
  have hR : 1 ≤ R := by
    dsimp only [R]
    exact (show (1 : ℝ≥0) ≤ 2 by norm_num).trans
      (le_add_of_nonneg_left (add_nonneg (zero_le : (0 : ℝ≥0) ≤ A) (zero_le : (0 : ℝ≥0) ≤ m)))
  have hAR : A ≤ R :=
    (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ m)).trans
      (le_add_of_nonneg_right (by positivity))
  have hmR : m ≤ R :=
    (le_add_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ A)).trans (le_add_of_nonneg_right (by positivity))
  have hRR : R ≤ R ^ 2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hR (zero_le : (0 : ℝ≥0) ≤ R)
  have hm : m ≤ R ^ 2 := hmR.trans hRR
  refine ⟨R, hR, ?_⟩
  filter_upwards [hloc, hdepth.eventually (eventually_ge_atTop (2 * (R : ℝ)^2 - h))]
    with k hk hkdepth
  obtain ⟨hb, hx⟩ := hk
  have hbuffer : -((P.depth (σ k) : ℝ) + 1) ≤ h - 2 * (R : ℝ)^2 := by linarith
  have hbase : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ k))).times := by
    change -((P.depth (σ k) : ℝ) + 1) ≤ h - (R ^ 2 : ℝ≥0) ∧ h - (R ^ 2 : ℝ≥0) ≤ h
    rw [NNReal.coe_pow]
    constructor
    · nlinarith [sq_nonneg (R : ℝ)]
    · exact sub_le_self _ (sq_nonneg _)
  have hx' : X (some k) ∈ (P.poleRows (some (σ k))).flow.parabolicNeighborhood
      (P.terminalRow (σ k)) A m 0 hb := by
    change X (some k) ∈ (P.poleRows (some (σ k))).flow.parabolicNeighborhood
      ⟨⟨h, (htop (some k)).1⟩, terminal (some k)⟩ A m 0 hb at hx
    exact hx
  refine ⟨hbuffer, hbase, ?_⟩
  exact (P.poleRows (some (σ k))).flow.parabolicNeighborhood_mono (P.terminalRow (σ k))
    hAR hm zero_le hb hbase hx'
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
