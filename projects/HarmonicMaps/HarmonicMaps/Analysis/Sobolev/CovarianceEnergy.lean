/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyDrop
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergyCenter
import HarmonicMaps.Probability.CovarianceDirection
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Covariance directions controlled by regularized energy drops

For a probability measure concentrated in the unit ball, each unit covariance
eigenvector gives a directional-energy estimate for a genuine weakly stationary
map. Product integrability justifies Fubini even when the probability measure is
singular. The radius interval `[3, 4]` gives an explicit dimension-only constant.

Source: Chow--Jiang--Naber, `Chapter7.tex`, `p:energy_est_secondmoment`, snapshot
`received-2026-10-23`. Containment of `B₅(0)` suffices for the proof; the source's
`B₁₀(0)` hypothesis is a specialization. Only domain stationarity is used.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem memLp_id_of_ae_ball {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.ball (0 : E) 1) (p : ℝ≥0∞) : MemLp id p μ := by
  apply MemLp.of_bound (by fun_prop) 1
  filter_upwards [hμ] with x hx
  exact (show ‖x‖ < 1 by simpa only [Metric.mem_ball, dist_zero_right] using hx).le

private theorem integrable_prod_radial_weakEnergy
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hball : Metric.ball (0 : E) 2 ⊆ Ω)
    {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.ball (0 : E) 1) :
    Integrable (fun p : E × E => ‖weakDifferential hu p.2 (p.1 - p.2)‖ ^ 2)
      (μ.prod (volume.restrict (Metric.ball (0 : E) 2))) := by
  let ν := volume.restrict (Metric.ball (0 : E) 2)
  let : IsFiniteMeasure ν := ⟨by
    simpa only [ν, Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := (volume : Measure E)) (x := 0) (r := 2))⟩
  have hA : MemLp (weakDifferential hu) 2 ν :=
    (memLp_weakDifferential hu).mono_measure (Measure.restrict_mono hball le_rfl)
  have hy : MemLp (id : E → E) ∞ ν := by
    apply MemLp.of_bound (by fun_prop) 2
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with y hy
    exact (show ‖y‖ < 2 by simpa only [Metric.mem_ball, dist_zero_right] using hy).le
  have hh := (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).memLp_of_bilin 2
    (hA.comp_snd μ) (((memLp_id_of_ae_ball hμ ∞).comp_fst ν).sub (hy.comp_snd μ))
  exact hh.norm.integrable_sq

private theorem integral_covariance_direction_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hball : Metric.ball (0 : E) 2 ⊆ Ω)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.ball (0 : E) 1)
    {v : E} {c : ℝ} (hv : ‖v‖ = 1)
    (heig : centeredCovarianceOperator μ v = c • v) :
    c * (∫ y in Metric.ball (0 : E) 2, ‖weakDifferential hu y v‖ ^ 2) ≤
      ∫ x, (∫ y in Metric.ball (0 : E) 2, ‖weakDifferential hu y (x - y)‖ ^ 2) ∂μ := by
  let ν := volume.restrict (Metric.ball (0 : E) 2)
  have hprod := integrable_prod_radial_weakEnergy hu hball hμ
  have hvint : Integrable (fun y => ‖weakDifferential hu y v‖ ^ 2) ν :=
    ((memLp_weakDifferential_apply hu v).mono_measure
      (Measure.restrict_mono hball le_rfl)).norm.integrable_sq
  have hmono := integral_mono_ae (hvint.const_mul c) hprod.integral_prod_right
    (Eventually.of_forall fun y => covariance_eigenvalue_mul_norm_sq_le
      (memLp_id_of_ae_ball hμ 2) (weakDifferential hu y) hv heig y)
  rw [integral_const_mul, ← integral_integral_swap hprod] at hmono
  exact hmono

/-- The covariance-direction energy estimate with an explicit dimension-only constant. -/
theorem IsDomainStationary.covariance_eigenvalue_mul_integral_le_energyDrop
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hball : Metric.ball (0 : E) 5 ⊆ Ω)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.ball (0 : E) 1)
    {v : E} {c : ℝ} (hv : ‖v‖ = 1)
    (heig : centeredCovarianceOperator μ v = c • v) :
    c * (∫ y in Metric.ball (0 : E) 2, ‖weakDifferential hu y v‖ ^ 2) ≤
      ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
        ∫ x, (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) ∂μ := by
  have hball2 : Metric.ball (0 : E) 2 ⊆ Ω :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5)).trans hball
  let C := 4 / (d : ℝ) * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ)))
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : (4 : ℝ) ^ (-(d : ℝ)) < (3 : ℝ) ^ (-(d : ℝ)) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (neg_neg_of_pos hdpos)
  have hC : 0 < C := mul_pos (div_pos (by norm_num) hdpos) (sub_pos.mpr hpow)
  have hp := integral_covariance_direction_le hu hball2 hμ hv heig
  have hprod := integrable_prod_radial_weakEnergy hu hball2 hμ
  have hi := (integrable_regularizedDirichletEnergy_center hu μ 4).sub
    (integrable_regularizedDirichletEnergy_center hu μ 1)
  have hbound : C * (c * (∫ y in Metric.ball (0 : E) 2,
      ‖weakDifferential hu y v‖ ^ 2)) ≤
      ∫ x, (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) ∂μ := by
    apply (mul_le_mul_of_nonneg_left hp hC.le).trans
    rw [← integral_const_mul]
    apply integral_mono_ae (hprod.integral_prod_left.const_mul C) hi
    filter_upwards [hμ] with x hx
    exact h.radial_residual_le_regularizedDirichletEnergy_sub hd hΩ hΩb hball hx
  have hdiv : c * (∫ y in Metric.ball (0 : E) 2, ‖weakDifferential hu y v‖ ^ 2) ≤
      (∫ x, (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) ∂μ) / C := by
    apply (le_div_iff₀ hC).mpr
    rw [mul_comm]
    exact hbound
  convert hdiv using 1
  dsimp [C]
  field_simp

end DeGiorgi
