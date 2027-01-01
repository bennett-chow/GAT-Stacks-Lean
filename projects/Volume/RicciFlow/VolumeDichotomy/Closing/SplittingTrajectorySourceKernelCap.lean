/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNashUniform
import RicciFlow.Bamler.Entropy.NashUniform

/-! # A uniform cap for the original moving-pole transition densities

Bamler III v2 `Lem_limit_HK_bound` uses source Nash variation and the
entropy-normalized heat-kernel bound. Here the checked original-ball Nash
floor and the actual original scalar history give a cap before all poles
in that ball and all ages in a separated compact range. This concerns the
literal original closed heat kernel, not the distinguished density.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.HeatKernelBootstrap
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- One cap for the original transition kernel on a whole original pole
ball, chosen before the source index, pole, positive age and earlier point. -/
theorem eventually_original_terminal_ball_kernel_cap
    (hdim : Module.finrank ℝ E = 4) {R : ℝ≥0} (hR : 1 ≤ R)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      ∃ hb : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times,
        ∀ z : (P.poleRows (some k)).flow.SpaceTime,
          z ∈ (P.poleRows (some k)).flow.parabolicBall (P.terminalRow k) R hb →
          ∀ ρ ∈ Icc α ((R : ℝ) / 2), ∀ w : N,
            heatKernelOverOfLocallySmooth (P.metric k) ordConnected_Icc
              (P.ricciFlow k).locallySmooth z.point.val z.time w (z.time - ρ ^ 2) ≤ C := by
  obtain ⟨Y, _hY, hY⟩ := P.eventually_original_terminal_ball_nash_floor hR
  let A := kernelBound 4 ((R : ℝ) ^ 2)
  have hA : 0 < A := kernelBound_pos (by norm_num) (sq_nonneg _)
  refine ⟨A / α ^ 4 * Real.exp Y, by positivity, ?_⟩
  let a₀ := h - 2 * (R : ℝ) ^ 2 - 1
  have hdepth : Tendsto (fun k => (P.depth k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [hY, hdepth.eventually (eventually_ge_atTop (-a₀))] with k hk hd
  obtain ⟨hb, hNk⟩ := hk
  refine ⟨hb, ?_⟩
  intro z hz ρ hρ w
  have hρpos : 0 < ρ := hα.trans_le hρ.1
  have hρsq : ρ ^ 2 ≤ (R : ℝ) ^ 2 / 4 := by
    have hp := pow_le_pow_left₀ hρpos.le hρ.2 2
    nlinarith [hp]
  have hzt : h - (R : ℝ) ^ 2 ≤ (z.time : ℝ) := by
    have hl : ((P.terminalRow k).time : ℝ) - (R ^ 2 : ℝ≥0) ≤ (z.time : ℝ) := hz.1
    simpa only [terminalRow, NNReal.coe_pow] using hl
  have hzle : (z.time : ℝ) ≤ h := z.time.2.2
  let a := -((P.depth k : ℝ) + 1)
  have haa : a ≤ a₀ := by dsimp only [a]; linarith
  have hah : a < h := by
    dsimp only [a]
    have := Nat.cast_nonneg (α := ℝ) (P.depth k)
    linarith
  let S := toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh)
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hah (P.ricciFlow k)
  have ha : a ∈ (closedPoleSlab (P.depth k) h hh).carrier := left_mem_Icc.mpr hah.le
  have ht : h ∈ (closedPoleSlab (P.depth k) h hh).carrier := right_mem_Icc.mpr hah.le
  let K := heatKernelOverOfLocallySmooth (P.metric k) ordConnected_Icc
    (P.ricciFlow k).locallySmooth
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
    (P.metric k) ordConnected_Icc (P.ricciFlow k).locallySmooth a ha h ht hah.le
  have hgap : 1 ≤ (z.time : ℝ) - ρ ^ 2 - a₀ := by
    dsimp only [a₀]
    nlinarith [sq_nonneg (R : ℝ)]
  have hstart : a ≤ (z.time : ℝ) - ρ ^ 2 := by linarith
  have hscal (v : N) : (-2 : ℝ) ≤ metricScalarAt (P.metric k (z.time - ρ ^ 2)) v := by
    have hs := scalar_lower_bound_from_earlier_slice S hS
      (show a₀ < (z.time : ℝ) - ρ ^ 2 by linarith)
      (show Icc a₀ ((z.time : ℝ) - ρ ^ 2) ⊆ (closedPoleSlab (P.depth k) h hh).carrier from
        fun _ hx => ⟨haa.trans hx.1, hx.2.trans (by nlinarith [sq_nonneg ρ])⟩)
      (show Ioo a₀ ((z.time : ℝ) - ρ ^ 2) ⊆ (closedPoleSlab (P.depth k) h hh).regular from
        fun _ hx => ⟨haa.trans_lt hx.1, hx.2.trans_le (by nlinarith [sq_nonneg ρ])⟩) v
    have hquot : (-2 : ℝ) ≤ -4 / (2 * ((z.time : ℝ) - ρ ^ 2 - a₀)) := by
      apply (le_div_iff₀ (by linarith)).mpr
      nlinarith
    exact hquot.trans (by
      simpa [S, toSolutionOn, SolutionOn.scalar, SolutionFamily.scalar, hdim] using hs.le)
  have hcap := kernel_le_entropy_normalized S hS hK
    ((P.ricciFlow k).locallySmooth a ha h ht hah.le)
    (Subset.rfl : Ioo a h ⊆ (closedPoleSlab (P.depth k) h hh).regular)
    (Subset.rfl : Icc a h ⊆ (closedPoleSlab (P.depth k) h hh).carrier)
    hstart (show (z.time : ℝ) - ρ ^ 2 < z.time by nlinarith [sq_pos_of_pos hρpos])
    hzle (by omega : 0 < Module.finrank ℝ E) (-2) hscal z.point.val w
  have hc : kernelBound 4 (max 0 (2 * ρ ^ 2)) ≤ A :=
    kernelBound_monotoneOn (by norm_num)
      (by change 0 ≤ max 0 (2 * ρ ^ 2); exact le_max_left _ _)
      (by change 0 ≤ (R : ℝ) ^ 2; exact sq_nonneg _)
      (max_le (sq_nonneg _) (by nlinarith))
  have he : Real.exp (-pointedNashEntropy (P.metric k) K (z.time - ρ ^ 2)
      z.time z.point.val) ≤ Real.exp Y :=
    Real.exp_le_exp.mpr (by linarith [hNk z hz ρ ⟨hρpos, hρ.2⟩])
  have hp : α ^ 4 ≤ ρ ^ 4 := pow_le_pow_left₀ hα.le hρ.1 4
  have hcoef : kernelBound 4 (max 0 (2 * ρ ^ 2)) / ρ ^ 4 ≤ A / α ^ 4 :=
    div_le_div₀ hA.le hc (by positivity) hp
  have hpow : (ρ ^ 2 : ℝ) ^ (((4 : ℕ) : ℝ) / 2) = ρ ^ 4 := by
    rw [show (((4 : ℕ) : ℝ) / 2) = 2 by norm_num, Real.rpow_two]
    ring
  have hcap' : K z.point.val z.time w (z.time - ρ ^ 2) ≤
      kernelBound 4 (max 0 (2 * ρ ^ 2)) / ρ ^ 4 *
        Real.exp (-pointedNashEntropy (P.metric k) K (z.time - ρ ^ 2) z.time z.point.val) := by
    simpa only [S, toSolutionOn, SolutionOn.family_metric, hdim, sub_sub_cancel,
      neg_mul, neg_neg, hpow] using hcap
  exact hcap'.trans (mul_le_mul hcoef he (Real.exp_pos _).le (by positivity))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
