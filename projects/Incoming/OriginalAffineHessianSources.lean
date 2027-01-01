/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineHessian
import OriginalStrictDiskSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeBallMean

/-! # From the strict line test to a Haar ball mean -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A pointwise strict line trace on the open ball suffices. The
function need only be continuous on its closure and can be arbitrary
outside. No strict inequality is imposed on the zero direction. -/
def nativeStrictBallContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (f : E → ℝ) (y : E) (s : ℝ), 0 < s → ContinuousOn f (Metric.closedBall y s) →
    (∀ p ∈ Metric.ball y s, ContDiffAt ℝ 2 f p ∧ ∀ v : E, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ f) p v v +
        fderiv ℝ (fderiv ℝ f) p (Complex.I • v) (Complex.I • v)) →
    ρ.real (Metric.ball y s) * f y ≤ ∫ x in Metric.ball y s, f x ∂ρ

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem inside_line {y w : E} {s : ℝ} (hw : ‖w‖ < s)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : y + z • w ∈ ball y s := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg w) (mem_closedBall_zero_iff.mp hz)).trans_lt hw

private theorem strict_line_mean {f : E → ℝ} {y w : E} {s : ℝ} (hw : ‖w‖ < s)
    (hc : ContinuousOn f (closedBall y s))
    (ht : ∀ p ∈ ball y s, ContDiffAt ℝ 2 f p ∧ ∀ v : E, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ f) p v v +
        fderiv ℝ (fderiv ℝ f) p (Complex.I • v) (Complex.I • v)) :
    f y ≤ Real.circleAverage (fun z : ℂ => f (y + z • w)) 0 1 := by
  by_cases hn : w = 0
  · simp [hn, Real.circleAverage_const]
  let g := fun z : ℂ => f (y + z • w)
  have hg : ContinuousOn g (closedBall 0 1) := by
    exact hc.comp (show ContinuousOn (fun z : ℂ => y + z • w) _ by fun_prop)
      (fun _ hz => ball_subset_closedBall (inside_line hw hz))
  have h0 : g 0 = f y := by simp [g]
  rw [← h0]
  apply native_strict_circle g hg
  intro a ha
  let v := a • w
  have hv : ‖v‖ = ‖w‖ := by simp [v, norm_smul, ha]
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne (norm_ne_zero_iff.mpr hn))
  let L : ℂ →L[ℝ] E :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  have he : (fun z => g (a * z)) = (fun z => f (y + L z)) := by
    funext z
    change f (y + (a * z) • w) = f (y + z • a • w)
    rw [mul_comm, mul_smul]
  intro u z hz
  unfold u
  have hp : y + L z ∈ ball y s :=
    inside_line (hv.trans_lt hw) (ball_subset_closedBall hz)
  obtain ⟨hd, hpos⟩ := ht _ hp
  obtain ⟨h₂, hh⟩ := native_affine_hessian f y L z hd
  rw [he]
  refine ⟨h₂, ?_⟩
  rw [hh, hh, show L 1 = v from one_smul ℂ v]
  exact hpos v hv0

/-- Extend by zero just for integration. All lines used in the
disk calculation stay in the open ball, even at their endpoints. -/
theorem native_strict_ball : nativeStrictBallContract := by
  intro X _ _ _ _ _ ρ _ f y s hs hc ht
  classical
  let : ProperSpace X := FiniteDimensional.proper ℂ X
  let F := (ball y s).indicator f
  have hF : Measurable F := by
    unfold F
    rw [← Set.piecewise_eq_indicator]
    exact (hc.mono ball_subset_closedBall).measurable_piecewise continuousOn_const
      measurableSet_ball
  have he : EqOn F f (ball y s) := fun _ hx => Set.indicator_of_mem hx f
  have hb : ∃ B : ℝ, ∀ x ∈ ball y s, |F x| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
    refine ⟨B, fun x hx => ?_⟩
    rw [he hx, ← Real.norm_eq_abs]
    exact hB x (ball_subset_closedBall hx)
  rw [← setIntegral_congr_fun measurableSet_ball he, ← he (mem_ball_self hs)]
  apply native_ball_mean ρ F y s hs hF hb
  intro x hx
  have hw : ‖x - y‖ < s := by rwa [mem_ball, dist_eq_norm] at hx
  have he' : EqOn (fun z : ℂ => F (y + z • (x - y))) (fun z => f (y + z • (x - y)))
      (sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]
    exact fun _ hz => he (inside_line hw (sphere_subset_closedBall hz))
  rw [he (mem_ball_self hs), Real.circleAverage_congr_sphere he']
  exact strict_line_mean hw hc ht

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_strict_ball))

end DifferentialGeometry.PDE.RicciFlow
end
