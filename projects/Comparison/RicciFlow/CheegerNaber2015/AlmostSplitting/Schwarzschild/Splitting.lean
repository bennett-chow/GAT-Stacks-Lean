/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.ErrorIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Splitting.Component

/-! # Arbitrarily accurate centered harmonic splittings on the actual Schwarzschild ball -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ProbabilityTheory Manifold

namespace DifferentialGeometry.Schwarzschild

private local instance : MeasurableSpace chartDomain := borel _
private local instance : BorelSpace chartDomain := ⟨rfl⟩

def meanErrorConstant : ℝ := (errorIntegralConstant / innerMassConstant).toReal

theorem meanErrorConstant_nonneg : 0 ≤ meanErrorConstant := ENNReal.toReal_nonneg

theorem mean_error_le {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 64) (e : Direction)
    {F : chartDomain → ℝ} (hF : ∀ z ∈ splitBall hm e,
      F z ≤ errorMajor m (productRadius m (productCoord z).1)) :
    (∫⁻ z, ENNReal.ofReal (F z) ∂(metricVolume hm)[|splitBall hm e]) ≤
      ENNReal.ofReal (m*meanErrorConstant) := by
  rw [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul]
  have hb := ENNReal.inv_le_inv.mpr (volume_splitBall_lower hm hm₁ e)
  have hI := error_integral_le hm (hm₁.trans (by norm_num)) e hF
  have hp : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  apply (mul_le_mul' hb hI).trans_eq
  rw [ENNReal.mul_inv (Or.inl hp) (Or.inl ENNReal.ofReal_ne_top),ENNReal.ofReal_pow hm.le,
    ENNReal.ofReal_mul hm.le,meanErrorConstant,
    ENNReal.ofReal_toReal
      (ENNReal.div_ne_top errorIntegralConstant_ne_top innerMassConstant_pos.ne')]
  calc
    _ = ((ENNReal.ofReal m)⁻¹ * ENNReal.ofReal m) *
        (ENNReal.ofReal m * (errorIntegralConstant / innerMassConstant)) := by
      rw [ENNReal.div_eq_inv_mul,sq]; ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hp ENNReal.ofReal_ne_top,one_mul]

theorem componentSplitting {m ε : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 64) (e : Direction)
    (hε : 0 < ε) (hg : 2 * m ≤ ε) (hE : m * meanErrorConstant < ε ^ 2) :
    IsComponentSplittingOnBall (metric m hm) (cartComponent m e) (boltLine e 0) (1/4) ε := by
  let : NeZero (Module.finrank ℝ Model) := ⟨by rw [model_finrank]; decide⟩
  have hb := riemannianBall_volume_ne_zero_ne_top (metric m hm) (metric_complete hm) (boltLine e 0)
    (by norm_num : (0:ℝ) < 1/4)
  have hmass := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (mul_nonneg hm.le meanErrorConstant_nonneg)).mpr hE
  have hquarter : m ≤ 1/4 := hm₁.trans (by norm_num)
  refine ⟨by norm_num,hε,hb.1,hb.2,fun a => (contMDiff_cartComponent hm e a).contMDiffOn,
    fun a x _ => laplacian_cartComponent hm e a x,?_,?_,?_⟩
  · intro a x hx
    exact (small_ball_gradient hm hquarter e a hx).trans (add_le_add_right hg _)
  · intro a b
    exact (mean_error_le hm hm₁ e
      (fun _ hx => gram_error_le_major hm hquarter e a b hx)).trans_lt hmass
  · intro a
    have h := (mean_error_le hm hm₁ e
      (fun _ hx => hessian_energy_le_major hm hquarter e a hx)).trans_lt hmass
    exact (mul_le_of_le_one_left zero_le (by norm_num : ENNReal.ofReal ((1/4:ℝ)^2) ≤ 1)).trans_lt h

theorem exists_mass_parameter {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 / 64 ∧ 2 * m ≤ ε ∧ m * meanErrorConstant < ε ^ 2 := by
  let D := meanErrorConstant+1
  have hD : 0 < D := by dsimp [D]; linarith [meanErrorConstant_nonneg]
  let m := min (1/64) (min (ε/2) (ε^2/(2*D)))
  have hm : 0 < m := by dsimp [m]; positivity
  have hm₁ : m ≤ 1/64 := min_le_left _ _
  have hm₂ : m ≤ ε/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ ε^2/(2*D) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hm₃
  refine ⟨m,hm,hm₁,by linarith,?_⟩
  dsimp [D] at hm₃
  nlinarith [sq_pos_of_pos hε,mul_nonneg hm.le meanErrorConstant_nonneg]

theorem exists_componentSplitting {ε : ℝ} (hε : 0 < ε) (e : Direction) :
    ∃ m : ℝ, ∃ hm : 0 < m, m ≤ 1/64 ∧
      IsComponentSplittingOnBall (metric m hm) (cartComponent m e) (boltLine e 0) (1/4) ε := by
  obtain ⟨m,hm,hm₁,hg,hE⟩ := exists_mass_parameter hε
  exact ⟨m,hm,hm₁,componentSplitting hm hm₁ e hε hg hE⟩

end DifferentialGeometry.Schwarzschild
