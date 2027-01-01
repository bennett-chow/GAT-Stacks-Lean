/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import RicciFlow.Geometry.Flow.RicciFlow.NativeAnnulus

/-! # The volume submean from complex circles -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Average the circle inequality over all displacements in the
actual ball. The volume can have any Haar normalization. -/
def nativeBallMeanContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (v : E → ℝ) (y : E) (s : ℝ), 0 < s → Measurable v →
    (∃ B : ℝ, ∀ x ∈ Metric.ball y s, |v x| ≤ B) →
    (∀ x ∈ Metric.ball y s, v y ≤
      Real.circleAverage (fun z : ℂ => v (y + z • (x - y))) 0 1) →
    ρ.real (Metric.ball y s) * v y ≤ ∫ x in Metric.ball y s, v x ∂ρ

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]

private theorem rotate_volume {z : ℂ} (hz : ‖z‖ = 1) :
    MeasurePreserving (fun x : E => z • x) ρ ρ := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  let e := LinearEquiv.smulOfNeZero ℂ E z hz0
  have he : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hmap := Measure.isAddLeftInvariant_eq_smul (ρ.map e) ρ
  have hpre : e ⁻¹' ball (0 : E) 1 = ball 0 1 := by
    ext x
    change z • x ∈ ball (0 : E) 1 ↔ _
    simp [mem_ball, norm_smul, hz]
  have hc := congrArg (fun μ : Measure E => μ (ball 0 1)) hmap
  rw [Measure.map_apply he measurableSet_ball, hpre, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul] at hc
  have hi := (ENNReal.mul_left_inj (measure_ball_pos ρ (0 : E) zero_lt_one).ne'
    measure_ball_ne_top).mp (hc.symm.trans (one_mul _).symm)
  have h1 := ENNReal.coe_eq_one.mp hi
  rw [h1, one_smul] at hmap
  exact ⟨he, hmap⟩

private theorem rotate_ball (y : E) (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    MeasurePreserving (fun x : E => y + z • (x - y))
      (ρ.restrict (ball y s)) (ρ.restrict (ball y s)) := by
  let f := fun x : E => y + z • (x - y)
  have hf : MeasurePreserving f ρ ρ :=
    (measurePreserving_add_left ρ y).comp
      ((rotate_volume ρ hz).comp (measurePreserving_sub_right ρ y))
  have he : f ⁻¹' ball y s = ball y s := by
    ext x
    simp [f, mem_ball, dist_eq_norm, norm_smul, hz]
  refine ⟨hf.measurable, ?_⟩
  have hm := Measure.restrict_map (μ := ρ) hf.measurable (measurableSet_ball (x := y) (ε := s))
  rw [he, hf.map_eq] at hm
  exact hm.symm

/-- Average the circle submean over the volume of the ball. Each
fixed phase preserves this same restricted measure. -/
theorem native_ball_mean : nativeBallMeanContract := by
  intro X _ _ _ _ _ μ _ v y s _ hv hb hmean
  obtain ⟨B, hB⟩ := hb
  let ν := μ.restrict (ball y s)
  let τ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hτ : IsFiniteMeasure τ := by unfold τ; infer_instance
  let f := fun x : X => fun θ : ℝ => v (y + circleMap 0 1 θ • (x - y))
  have hphase (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  have ha : ∀ᵐ x ∂ν, x ∈ ball y s := ae_restrict_mem measurableSet_ball
  have hf : Integrable (Function.uncurry f) (ν.prod τ) := by
    have hc : Continuous (fun p : X × ℝ => y + circleMap 0 1 p.2 • (p.1 - y)) :=
      continuous_const.add (((continuous_circleMap _ _).comp continuous_snd).smul
        (continuous_fst.sub continuous_const))
    refine Integrable.of_bound (hv.comp hc.measurable).aestronglyMeasurable B ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with p hp
    rw [Real.norm_eq_abs]
    apply hB
    simpa [mem_ball, dist_eq_norm, norm_smul, hphase] using hp
  have hlo : (∫ _ : X, 2 * Real.pi * v y ∂ν) ≤ ∫ x, ∫ θ, f x θ ∂τ ∂ν := by
    apply integral_mono_ae (integrable_const _) hf.integral_prod_left
    filter_upwards [ha] with x hx
    have hh := hmean x hx
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      smul_eq_mul, le_inv_mul_iff₀ Real.two_pi_pos] at hh
    exact hh
  have hrot (θ : ℝ) : (∫ x, f x θ ∂ν) = ∫ x, v x ∂ν := by
    have hm := rotate_ball μ y s (hphase θ)
    exact (integral_map hm.measurable.aemeasurable hv.aestronglyMeasurable).symm.trans
      (by rw [hm.map_eq])
  rw [integral_integral_swap (f := f) hf] at hlo
  simp_rw [hrot] at hlo
  have hmass : τ.real univ = 2 * Real.pi := by
    simp [τ, Real.volume_real_Ioc_of_le Real.two_pi_pos.le]
  rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, hmass] at hlo
  unfold ν at hlo
  rw [measureReal_restrict_apply_univ, mul_left_comm] at hlo
  exact le_of_mul_le_mul_left hlo Real.two_pi_pos

end DifferentialGeometry.PDE.RicciFlow
end
