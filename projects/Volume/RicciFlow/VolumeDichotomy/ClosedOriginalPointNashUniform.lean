/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNash
import RicciFlow.VolumeDichotomy.ClosedOriginalWaitingBall
import RicciFlow.VolumeDichotomy.ClosedSliceNashWindow
import RicciFlow.Bamler.Entropy.ParabolicBallLower
import RicciFlow.Bamler.MetricFlow.TerminalSupportPoint

/-! # Original pole entropy transfers to actual source points -/
noncomputable section
open RicciFlow.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open scoped Topology NNReal Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On each fixed original terminal ball the Nash floor is chosen before
all source indices, source points and positive target ages at most R/2. -/
theorem eventually_original_terminal_ball_nash_floor {R : ℝ≥0} (hR : 1 ≤ R) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ᶠ k in atTop,
      ∃ hb : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times,
        ∀ z : (P.poleRows (some k)).flow.SpaceTime,
          z ∈ (P.poleRows (some k)).flow.parabolicBall (P.terminalRow k) R hb →
          ∀ ρ ∈ Ioc (0 : ℝ) ((R : ℝ) / 2),
            -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy (P.metric k)
              (heatKernelOverOfLocallySmooth (P.metric k) ordConnected_Icc
                (P.ricciFlow k).locallySmooth) ((z.time : ℝ) - ρ ^ 2) z.time z.point.val := by
  have hRreal : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : h - (R : ℝ) ^ 2 ≤ h - 1 := by nlinarith [sq_nonneg ((R : ℝ) - 1)]
  obtain ⟨B, hB⟩ := P.eventually_fixed_scale_nash_lower hs
  let Y₀ := RicciFlow.Bamler.Entropy.parabolicBallNashLowerBudget
    (Module.finrank ℝ E) (-B)
  refine ⟨max Y₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  have hdepth : Tendsto (fun k => (P.depth k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [hB, hdepth.eventually (eventually_ge_atTop (2 * (R : ℝ) ^ 2 - h))]
    with k hNk hk
  let a := -((P.depth k : ℝ) + 1)
  have hbuffer : a ≤ h - 2 * (R : ℝ) ^ 2 := by dsimp only [a]; linarith
  have hb : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times := by
    change a ≤ h - (R ^ 2 : ℝ≥0) ∧ h - (R ^ 2 : ℝ≥0) ≤ h
    rw [NNReal.coe_pow]
    constructor
    · nlinarith [sq_nonneg (R : ℝ)]
    · exact sub_le_self _ (sq_nonneg _)
  refine ⟨hb, ?_⟩
  intro z hz ρ hρ
  have hah : a < h := by
    dsimp only [a]
    have := Nat.cast_nonneg (α := ℝ) (P.depth k)
    linarith
  let K := heatKernelOverOfLocallySmooth (P.metric k) ordConnected_Icc
    (P.ricciFlow k).locallySmooth
  have ha : a ∈ (closedPoleSlab (P.depth k) h hh).carrier := left_mem_Icc.mpr hah.le
  have ht : h ∈ (closedPoleSlab (P.depth k) h hh).carrier := right_mem_Icc.mpr hah.le
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
    (P.metric k) ordConnected_Icc (P.ricciFlow k).locallySmooth a ha h ht hah.le
  have hphysical := closed_original_support_ball_mem_kernelBall hh (P.depth k)
    (P.metric k) (P.ricciFlow k) (P.pole k) (P.terminalRow k) z R hb hz hK
  have hpole : (P.terminalRow k).point.val = P.pole k :=
    ofConjugateHeatFlowSupport_terminal_val _ _ _
  rw [hpole] at hphysical
  let S := toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh)
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hah (P.ricciFlow k)
  have H := RicciFlow.Bamler.Entropy.pointedNashEntropy_ge_of_mem_kernelParabolicBall (Y := -B)
    S hS hK ((P.ricciFlow k).locallySmooth a ha h ht hah.le)
    (Subset.rfl : Ioo a h ⊆ (closedPoleSlab (P.depth k) h hh).regular)
    (Subset.rfl : Icc a h ⊆ (closedPoleSlab (P.depth k) h hh).carrier)
    (P.pole k, h) (z.point.val, z.time) R
    (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hR)) hbuffer hphysical hρ
    (by simpa only [neg_neg, S, toSolutionOn, SolutionOn.family_metric] using hNk)
  simpa only [S, toSolutionOn, SolutionOn.family_metric] using
    (neg_le_neg (le_max_left Y₀ 1)).trans H

/-- Actual convergence to a strict-past point gives one positive Nash floor
on one common source tail for all sufficiently small positive ages. -/
theorem exists_original_convergent_row_nash_floor (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h)
    (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (hX : P.comparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    (hpast : ((X none).time : ℝ) < h) :
    ∃ R : ℝ≥0, 1 ≤ R ∧ ∃ Y : ℝ, 0 < Y ∧ ∀ᶠ k in atTop,
      ∀ ρ ∈ Ioc (0 : ℝ) ((R : ℝ) / 2),
        -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy (P.metric k)
          (heatKernelOverOfLocallySmooth (P.metric k) ordConnected_Icc
            (P.ricciFlow k).locallySmooth)
          (((X (some k)).time : ℝ) - ρ ^ 2) (X (some k)).time (X (some k)).point.val := by
  obtain ⟨R, hR, hball⟩ := P.exists_original_buffered_terminal_ball full hH hterminal X hX hpast
  obtain ⟨Y, hY, hfloor⟩ := P.eventually_original_terminal_ball_nash_floor hR
  refine ⟨R, hR, Y, hY, ?_⟩
  filter_upwards [hball, hfloor] with k hk hF
  obtain ⟨_, hb, hx⟩ := hk
  obtain ⟨hb', hF⟩ := hF
  exact hF (X (some k)) hx

/-- The age interval can be fixed universally: only the floor and source
tail depend on the convergent original family. -/
theorem exists_original_convergent_row_small_age_nash_floor (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h)
    (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (hX : P.comparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    (hpast : ((X none).time : ℝ) < h) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ᶠ k in atTop, ∀ ρ ∈ Ioc (0 : ℝ) (1 / 2),
      -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy (P.metric k)
        (heatKernelOverOfLocallySmooth (P.metric k) ordConnected_Icc
          (P.ricciFlow k).locallySmooth) ((X (some k)).time - ρ ^ 2)
            (X (some k)).time (X (some k)).point.val := by
  obtain ⟨R, hR, Y, hY, hN⟩ :=
    P.exists_original_convergent_row_nash_floor full hH hterminal X hX hpast
  have hRreal : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine ⟨Y, hY, hN.mono fun k hk ρ hρ => hk ρ ⟨hρ.1, ?_⟩⟩
  linarith [hρ.2]
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
