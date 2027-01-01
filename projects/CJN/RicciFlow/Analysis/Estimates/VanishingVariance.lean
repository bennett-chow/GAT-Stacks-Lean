/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Pointwise rigidity from vanishing variance under a full-support measure. -/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Estimates
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Zero variance of a continuous scalar on a ball gives pointwise constancy
there when the measure has full support. -/
theorem eqOn_const_of_integral_sub_sq_eq_zero (z : X) (r c : ℝ) {u : X → ℝ}
    (hu : ContinuousOn u (closedBall z r))
    (hzero : ∫ x in ball z r, (u x - c) ^ 2 ∂μ = 0) :
    EqOn u (fun _ => c) (ball z r) := by
  have hi : IntegrableOn (fun x => (u x - c) ^ 2) (ball z r) μ :=
    ((hu.sub continuousOn_const).pow 2).integrableOn_compact
      (isCompact_closedBall z r) |>.mono_set ball_subset_closedBall
  have hae : (fun x => (u x - c) ^ 2) =ᵐ[μ.restrict (ball z r)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u x - c)) hi).mp hzero
  have heq : u =ᵐ[μ.restrict (ball z r)] (fun _ => c) := by
    filter_upwards [hae] with x hx
    have hh : (u x - c) ^ 2 = 0 := hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  exact Measure.eqOn_open_of_ae_eq heq isOpen_ball
    (hu.mono ball_subset_closedBall) continuousOn_const

/-- Vanishing centered variance on an exhausting family of balls forces a
continuous scalar to equal its value at the common center everywhere. -/
theorem eq_const_of_exhausting_ball_variance_zero (z : X) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) {u : X → ℝ} (hu : Continuous u)
    (hzero : ∀ m, ∫ x in ball z (R m),
      (u x - (∫ y in ball z (R m), u y ∂μ) / (μ (ball z (R m))).toReal) ^ 2 ∂μ = 0) :
    ∀ x, u x = u z := by
  intro x
  obtain ⟨m, hm⟩ := (hR.eventually_gt_atTop (max (dist x z) 0)).exists
  have hh := eqOn_const_of_integral_sub_sq_eq_zero z (R m)
    ((∫ y in ball z (R m), u y ∂μ) / (μ (ball z (R m))).toReal)
    hu.continuousOn (hzero m)
  exact (hh (lt_of_le_of_lt (le_max_left _ _) hm)).trans
    (hh (mem_ball_self (lt_of_le_of_lt (le_max_right _ _) hm))).symm

end RicciFlow.Analysis.Estimates
