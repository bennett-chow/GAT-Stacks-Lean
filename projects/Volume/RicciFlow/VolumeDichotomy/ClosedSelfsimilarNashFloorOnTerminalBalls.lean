/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNashUniform
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarNashFloorOnAllFixedWindows

/-! # One entropy budget for all original terminal parabolic balls -/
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
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On asymptotically selfsimilar closed rows, a single source Nash floor applies
to every radius and every pole in its terminal parabolic ball. The index at which
the ball is admissible may depend on its radius. -/
theorem original_one_nash_budget_on_all_terminal_balls
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ R : ℝ≥0, 1 ≤ R → ∀ᶠ k in atTop,
      ∃ hb : (0 : ℝ) - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times,
        ∀ z : (P.poleRows (some k)).flow.SpaceTime,
          z ∈ (P.poleRows (some k)).flow.parabolicBall (P.terminalRow k) R hb →
          ∀ ρ ∈ Ioc (0 : ℝ) ((R : ℝ) / 2),
            -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy (P.metric k)
              (heatKernelOverOfLocallySmooth (P.metric k) ordConnected_Icc
                (P.ricciFlow k).locallySmooth) ((z.time : ℝ) - ρ ^ 2) z.time z.point.val := by
  let Y₀ := RicciFlow.Bamler.Entropy.parabolicBallNashLowerBudget
    (Module.finrank ℝ E) (-(L - 1))
  refine ⟨max Y₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro R hR
  have positive : 0 < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hR)
  let b := 0 - (R : ℝ) ^ 2
  have neg : b < 0 := sub_lt_self _ (sq_pos_of_pos positive)
  have hB := (P.original_selfsimilar_nash_floor_on_all_fixed_windows vanish good b b neg).mono
    (fun i hi => hi b ⟨le_rfl,le_rfl⟩)
  have hdepth : Tendsto (fun k => (P.depth k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [hB, hdepth.eventually (eventually_ge_atTop (2 * (R : ℝ) ^ 2 - 0))]
    with k hNk hk
  let a := -((P.depth k : ℝ) + 1)
  have hbuffer : a ≤ 0 - 2 * (R : ℝ) ^ 2 := by dsimp only [a]; linarith
  have hb : (0 : ℝ) - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times := by
    change a ≤ (0 : ℝ) - (R ^ 2 : ℝ≥0) ∧ (0 : ℝ) - (R ^ 2 : ℝ≥0) ≤ 0
    rw [NNReal.coe_pow]
    constructor
    · nlinarith [sq_nonneg (R : ℝ)]
    · exact sub_le_self _ (sq_nonneg _)
  refine ⟨hb, ?_⟩
  intro z hz ρ hρ
  have hah : a < 0 := by
    dsimp only [a]
    have := Nat.cast_nonneg (α := ℝ) (P.depth k)
    linarith
  let K := heatKernelOverOfLocallySmooth (P.metric k) ordConnected_Icc
    (P.ricciFlow k).locallySmooth
  have ha : a ∈ (closedPoleSlab (P.depth k) 0 (le_refl 0)).carrier := left_mem_Icc.mpr hah.le
  have ht : 0 ∈ (closedPoleSlab (P.depth k) 0 (le_refl 0)).carrier := right_mem_Icc.mpr hah.le
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
    (P.metric k) ordConnected_Icc (P.ricciFlow k).locallySmooth a ha 0 ht hah.le
  have hphysical := closed_original_support_ball_mem_kernelBall (le_refl 0) (P.depth k)
    (P.metric k) (P.ricciFlow k) (P.pole k) (P.terminalRow k) z R hb hz hK
  have hpole : (P.terminalRow k).point.val = P.pole k :=
    ofConjugateHeatFlowSupport_terminal_val _ _ _
  rw [hpole] at hphysical
  let S := toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) 0 (le_refl 0))
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hah (P.ricciFlow k)
  have H := RicciFlow.Bamler.Entropy.pointedNashEntropy_ge_of_mem_kernelParabolicBall
    (Y := -(L - 1))
    S hS hK ((P.ricciFlow k).locallySmooth a ha 0 ht hah.le)
    (Subset.rfl : Ioo a 0 ⊆ (closedPoleSlab (P.depth k) 0 (le_refl 0)).regular)
    (Subset.rfl : Icc a 0 ⊆ (closedPoleSlab (P.depth k) 0 (le_refl 0)).carrier)
    (P.pole k, 0) (z.point.val, z.time) R
    (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hR)) hbuffer hphysical hρ
    (by simpa only [neg_neg, S, toSolutionOn, SolutionOn.family_metric] using hNk)
  simpa only [S, toSolutionOn, SolutionOn.family_metric] using
    (neg_le_neg (le_max_left Y₀ 1)).trans H

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
