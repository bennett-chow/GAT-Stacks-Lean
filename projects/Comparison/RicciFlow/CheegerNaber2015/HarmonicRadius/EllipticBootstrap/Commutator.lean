/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.Translation
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.Kernel

/-! # Uniform Hölder control for the differentiated mollifier commutator -/

noncomputable section
open Set Metric MeasureTheory
open scoped Topology NNReal ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Sobolev

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def coefficientCommutator (w a v : E → ℝ) (x : E) : ℝ :=
  ∫ z, w z * ((a x - a (x - z)) * v (x - z))

theorem commutator_integrand_integrable {w a v : E → ℝ} (hw : Continuous w)
    (hwS : HasCompactSupport w) (ha : Continuous a) (hv : Continuous v) (x : E) :
    Integrable (fun z => w z * ((a x - a (x - z)) * v (x - z))) :=
  (hw.mul ((continuous_const.sub (ha.comp (continuous_const.sub continuous_id))).mul
    (hv.comp (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport hwS.mul_right

theorem norm_coefficientCommutator_le {w a v : E → ℝ} (hw : Continuous w) (hc : HasCompactSupport w)
    {L J : ℝ≥0} (hL : LipschitzWith L a) (hV : ∀ x, ‖v x‖ ≤ J) (x : E) :
    ‖coefficientCommutator w a v x‖ ≤ ((L : ℝ) * J) * ∫ z, ‖w z‖ * ‖z‖ := by
  let D : E → ℝ := fun z => ‖w z‖ * ‖z‖
  have hD : Integrable D := (hw.norm.mul continuous_norm).integrable_of_hasCompactSupport
    (hc.norm.mul_right)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hD.const_mul _)
  filter_upwards with z
  have hb := hL.dist_le_mul x (x - z)
  simp only [dist_eq_norm, sub_sub_cancel] at hb
  simp only [norm_mul]
  calc
    ‖w z‖ * (‖a x - a (x - z)‖ * ‖v (x - z)‖) ≤ ‖w z‖ * ((L * ‖z‖) * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hb (hV _) (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    _ = _ := by dsimp only [D]; ring

theorem holderWith_coefficientCommutator {w a v : E → ℝ} (hw : Continuous w)
    (hc : HasCompactSupport w) (ha : Differentiable ℝ a) {K α L V J : ℝ≥0}
    (haD : HolderWith K α (fderiv ℝ a)) (haL : LipschitzWith L a)
    (hv : HolderWith V α v) (hvc : Continuous v) (hb : ∀ x, ‖v x‖ ≤ J) :
    HolderWith ((K * J + L * V) * Real.toNNReal (∫ z, ‖w z‖ * ‖z‖)) α
      (coefficientCommutator w a v) := by
  let D : E → ℝ := fun z => ‖w z‖ * ‖z‖
  have hD : Integrable D := (hw.norm.mul continuous_norm).integrable_of_hasCompactSupport
    (hc.norm.mul_right)
  have hnon : 0 ≤ ∫ z, ‖w z‖ * ‖z‖ :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [holderWith_iff_dist_bound]
  intro x y
  rw [dist_eq_norm, coefficientCommutator, coefficientCommutator,
    ← integral_sub (commutator_integrand_integrable hw hc ha.continuous hvc x)
      (commutator_integrand_integrable hw hc ha.continuous hvc y)]
  simp only [NNReal.coe_mul, NNReal.coe_add, Real.coe_toNNReal _ hnon]
  let C := ((K : ℝ) * J + L * V) * dist x y ^ (α : ℝ)
  calc
    _ ≤ ∫ z, C * D z := by
      apply norm_integral_le_of_norm_le (hD.const_mul C)
      filter_upwards with z
      rw [← mul_sub, norm_mul]
      refine (mul_le_mul_of_nonneg_left
        (norm_commutator_integrand_sub_le ha haD haL hv hb x y z) (norm_nonneg _)).trans ?_
      exact le_of_eq (by dsimp only [C, D]; ring)
    _ = _ := by rw [integral_const_mul]; dsimp only [D, C]; ring

theorem derivativeKernel_continuous_compact {ε : ℝ} (hε : 0 < ε) (b : E) :
    Continuous (fun z => fderiv ℝ (scaledKernel n ε) z b) ∧
      HasCompactSupport (fun z => fderiv ℝ (scaledKernel n ε) z b) :=
  ⟨((scaledKernel_smooth ε).continuous_fderiv (by simp)).clm_apply continuous_const,
    ((scaledKernel_compact hε).fderiv ℝ).comp_left (g := fun a : E →L[ℝ] ℝ => a b) rfl⟩

end DifferentialGeometry.HarmonicRadius
