/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSubmean
import OriginalDiscRadialSources

/-! # The area comparison on the same closed disc -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Rules on the original disc, with no outside values prescribed. -/
def nativeDiscRulesContract : Prop :=
  let K := closedBall (0 : ℂ) 1
  (∀ c : ℝ, nativeDiscMean (fun _ => c) = c) ∧
  (∀ (c : ℝ) (f : ℂ → ℝ), nativeDiscMean (fun z => c * f z) = c * nativeDiscMean f) ∧
  (∀ f g : ℂ → ℝ, ContinuousOn f K → ContinuousOn g K →
    nativeDiscMean (fun z => f z + g z) = nativeDiscMean f + nativeDiscMean g) ∧
  (∀ f g : ℂ → ℝ, ContinuousOn f K → ContinuousOn g K →
    (∀ z ∈ K, f z ≤ g z) → nativeDiscMean f ≤ nativeDiscMean g)

/-- A lower bound on the planar trace yields a lower bound
on the area defect. Harmonic changes give exactly zero. -/
def nativeDiscComparisonContract : Prop :=
  ∀ (W : ℂ → ℝ) (R : ℝ), 1 < R → ContDiffOn ℝ 2 W (ball 0 R) →
    let H := fderiv ℝ (fderiv ℝ W)
    let d := fun z => H z 1 1 + H z Complex.I Complex.I
    (∀ c : ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, 4 * c ≤ d z) →
      c / 2 ≤ nativeDiscMean W - W 0) ∧
    ((∀ z ∈ closedBall (0 : ℂ) 1, d z = 0) → nativeDiscMean W = W 0)

open Real

private theorem mass_formula (x c : ℝ) :
    (∫ r in (0 : ℝ)..1, 2 * r * (x + c * r ^ 2)) = x + c / 2 := by
  have he : (fun r : ℝ => 2 * r * (x + c * r ^ 2)) =
      (fun r => 2 * x * r ^ 1 + 2 * c * r ^ 3) := by
    ext r
    ring
  rw [he, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num
  ring

private theorem weighted_int {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntervalIntegrable (fun r => 2 * r * circleAverage f 0 r) volume 0 1 := by
  have ht : ContinuousOn (circleAverage f 0) (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.circleAverage _ (fun _ h => h.1)
    exact hf.mono fun _ hz => mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz.2)
  exact ((continuous_const.mul continuous_id).continuousOn.mul ht).intervalIntegrable_of_Icc
    zero_le_one

private theorem radius_sub (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    sphere (0 : ℂ) |r| ⊆ closedBall 0 1 :=
  sphere_subset_closedBall.trans (closedBall_subset_closedBall (by
    rw [abs_of_nonneg hr.1]
    exact hr.2))

/-- The area functional is positive on the original domain. -/
theorem native_disc_rules : nativeDiscRulesContract := by
  unfold nativeDiscRulesContract
  intro K
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    unfold nativeDiscMean
    simp_rw [circleAverage_const]
    simpa using mass_formula c 0
  · intro c f
    unfold nativeDiscMean
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    simp only
    change 2 * r * circleAverage (fun z => c • f z) 0 r = _
    rw [circleAverage_fun_smul, smul_eq_mul, mul_left_comm]
  · intro f g hf hg
    unfold nativeDiscMean
    rw [← intervalIntegral.integral_add (weighted_int hf) (weighted_int hg)]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have hs := radius_sub r hr
    simp only [circleAverage_fun_add (hf.mono hs).circleIntegrable'
      (hg.mono hs).circleIntegrable', mul_add]
  · intro f g hf hg h
    refine intervalIntegral.integral_mono_on zero_le_one (weighted_int hf) (weighted_int hg) ?_
    intro r hr
    have hs := radius_sub r hr
    exact mul_le_mul_of_nonneg_left (circleAverage_mono (hf.mono hs).circleIntegrable'
      (hg.mono hs).circleIntegrable' (fun z hz => h z (hs hz)))
      (mul_nonneg (by norm_num) hr.1)

private theorem mean_floor (W : ℂ → ℝ) (R c : ℝ) (hr : 1 < R)
    (hw : ContDiffOn ℝ 2 W (ball 0 R))
    (hl : ∀ z ∈ closedBall (0 : ℂ) 1, 4 * c ≤
      fderiv ℝ (fderiv ℝ W) z 1 1 + fderiv ℝ (fderiv ℝ W) z Complex.I Complex.I) :
    c / 2 ≤ nativeDiscMean W - W 0 := by
  rw [le_sub_iff_add_le, add_comm, ← mass_formula]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (weighted_int (hw.continuousOn.mono (closedBall_subset_ball hr))) ?_
  intro r h
  exact mul_le_mul_of_nonneg_left (native_disc_submean W R c hr hw hl r h)
    (mul_nonneg (by norm_num) h.1)

/-- For a harmonic difference use both signs of the same
trace estimate on this disc. -/
theorem native_disc_comparison : nativeDiscComparisonContract := by
  intro W R hr hw H d
  refine ⟨fun c => mean_floor W R c hr hw, ?_⟩
  intro h
  have hi := mean_floor W R 0 hr hw (fun z hz => by
    change 4 * 0 ≤ d z
    rw [h z hz]
    norm_num)
  have he : fderiv ℝ (-W) = -fderiv ℝ W := funext fun _ => fderiv_neg
  have hl := mean_floor (-W) R 0 hr hw.neg (by
    intro z hz
    rw [he, fderiv_neg]
    have ht := h z hz
    unfold d H at ht
    simp only [neg_apply]
    linarith only [ht])
  have hn := native_disc_rules.2.1 (-1) W
  have he' : nativeDiscMean (-W) = -nativeDiscMean W := by
    simpa only [neg_one_mul] using! hn
  rw [he', Pi.neg_apply] at hl
  linarith only [hi, hl]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_rules))
run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_comparison))

end DifferentialGeometry.PDE.RicciFlow
end
