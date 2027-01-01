/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWaitingLocalization

/-! # Buffered original source balls from actual compact convergence -/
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

/-- One original terminal ball contains the converging source family, with
an additional full radius-squared buffer before its backward base. -/
theorem exists_original_buffered_terminal_ball (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h)
    (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (hX : P.comparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    (hpast : ((X none).time : ℝ) < h) :
    ∃ R : ℝ≥0, 1 ≤ R ∧ ∀ᶠ k in atTop,
      -((P.depth k : ℝ) + 1) ≤ h - 2 * (R : ℝ) ^ 2 ∧
      ∃ hb : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times,
        X (some k) ∈ (P.poleRows (some k)).flow.parabolicBall (P.terminalRow k) R hb := by
  obtain ⟨a, A, m, δ, hA, hδ, hat, hab, hd, ha, hs, hloc⟩ :=
    P.exists_original_waiting_localization full hH hterminal X hX hpast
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
  have hdepth : Tendsto (fun k => (P.depth k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [hloc, hdepth.eventually (eventually_ge_atTop (2 * (R : ℝ)^2 - h))]
    with k hk hkdepth
  obtain ⟨hb, hx⟩ := hk
  have hbuffer : -((P.depth k : ℝ) + 1) ≤ h - 2 * (R : ℝ)^2 := by linarith
  have hbase : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times := by
    change -((P.depth k : ℝ) + 1) ≤ h - (R ^ 2 : ℝ≥0) ∧ h - (R ^ 2 : ℝ≥0) ≤ h
    rw [NNReal.coe_pow]
    constructor
    · nlinarith [sq_nonneg (R : ℝ)]
    · exact sub_le_self _ (sq_nonneg _)
  refine ⟨hbuffer, hbase, ?_⟩
  exact (P.poleRows (some k)).flow.parabolicNeighborhood_mono (P.terminalRow k)
    hAR hm zero_le hb hbase hx
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
