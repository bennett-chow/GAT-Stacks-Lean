/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSupportBall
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

/-- A buffered original terminal ball transfers the presentation's original
pole entropy to every fixed positive age at most half its radius. -/
theorem eventually_original_point_nash_lower_of_terminal_ball
    (X : ∀ k, (P.poleRows (some k)).flow.SpaceTime)
    {R : ℝ≥0} (hR : 1 ≤ R) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) ((R : ℝ) / 2))
    (hball : ∀ᶠ k in atTop,
      -((P.depth k : ℝ) + 1) ≤ h - 2 * (R : ℝ) ^ 2 ∧
      ∃ hb : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times,
        X k ∈ (P.poleRows (some k)).flow.parabolicBall (P.terminalRow k) R hb) :
    ∃ Y : ℝ, ∀ᶠ k in atTop,
      -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy (P.metric k)
        (RicciFlow.Analysis.Heat.Evolving.heatKernelOverOfLocallySmooth
          (P.metric k) ordConnected_Icc (P.ricciFlow k).locallySmooth)
        ((X k).time - ρ ^ 2) (X k).time (X k).point.val := by
  have hRreal : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : h - (R : ℝ) ^ 2 ≤ h - 1 := by nlinarith [sq_nonneg ((R : ℝ) - 1)]
  obtain ⟨B, hB⟩ := P.eventually_fixed_scale_nash_lower hs
  refine ⟨RicciFlow.Bamler.Entropy.parabolicBallNashLowerBudget
    (Module.finrank ℝ E) (-B), ?_⟩
  filter_upwards [hball, hB] with k hk hNk
  obtain ⟨hbuffer, hb, hx⟩ := hk
  let a := -((P.depth k : ℝ) + 1)
  have hah : a < h := by
    dsimp only [a]
    have := Nat.cast_nonneg (α := ℝ) (P.depth k)
    linarith
  let K := RicciFlow.Analysis.Heat.Evolving.heatKernelOverOfLocallySmooth
    (P.metric k) ordConnected_Icc (P.ricciFlow k).locallySmooth
  have ha : a ∈ (closedPoleSlab (P.depth k) h hh).carrier := left_mem_Icc.mpr hah.le
  have ht : h ∈ (closedPoleSlab (P.depth k) h hh).carrier := right_mem_Icc.mpr hah.le
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
    (P.metric k) ordConnected_Icc (P.ricciFlow k).locallySmooth a ha h ht hah.le
  have hphysical := closed_original_support_ball_mem_kernelBall hh (P.depth k)
    (P.metric k) (P.ricciFlow k) (P.pole k) (P.terminalRow k) (X k) R hb hx hK
  have hpole : (P.terminalRow k).point.val = P.pole k := by
    exact ofConjugateHeatFlowSupport_terminal_val _ _ _
  rw [hpole] at hphysical
  let S := toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh)
  have hS : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn S :=
    isSolutionOn_closed_of_isRicciFlowOn hah (P.ricciFlow k)
  have H := RicciFlow.Bamler.Entropy.pointedNashEntropy_ge_of_mem_kernelParabolicBall (Y := -B)
    S hS hK ((P.ricciFlow k).locallySmooth a ha h ht hah.le)
    (Subset.rfl : Ioo a h ⊆ (closedPoleSlab (P.depth k) h hh).regular)
    (Subset.rfl : Icc a h ⊆ (closedPoleSlab (P.depth k) h hh).carrier)
    (P.pole k, h) ((X k).point.val, (X k).time) R
    (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hR)) hbuffer hphysical hρ
    (by simpa only [neg_neg, S, toSolutionOn, SolutionOn.family_metric] using hNk)
  simpa only [S, toSolutionOn, SolutionOn.family_metric] using H
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
