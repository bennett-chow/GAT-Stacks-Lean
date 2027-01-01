/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The canonical Euclidean Perelman Gaussian

At scale one the quadratic potential gives an integrable density of mass one.
One positive threshold controls every larger source ball of radius `2 * sqrt Z`.
This is the final Gaussian comparison in Bamler III, arXiv:2009.03243v2,
`Lem_lower_bound_WW`, following `eq_tdw0_small`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

/-- Integrability of the actual scale-one density for the Euclidean quadratic potential. -/
theorem perelmanDensity_euclidean_quadratic_integrable (n : ℕ) :
    Integrable (perelmanDensity n 1
      (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2 / 4)) volume := by
  have hc : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      Complex.exp ((-(‖x‖ ^ 2 / 4) : ℝ) : ℂ)) volume := by
    convert GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (1 / 4 : ℂ)) (by norm_num) 0 (0 : EuclideanSpace ℝ (Fin n)) using 1
    ext x
    congr 1
    push_cast
    ring
  have hr : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      Real.exp (-(‖x‖ ^ 2 / 4))) volume := by
    have hr' : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        (Complex.exp ((-(‖x‖ ^ 2 / 4) : ℝ) : ℂ)).re) volume := hc.re
    simpa only [← Complex.ofReal_exp, Complex.ofReal_re] using hr'
  exact hr.const_mul (perelmanDensityPrefactor n 1)

/-- The canonical Euclidean quadratic Perelman density has total mass one in all dimensions. -/
theorem integral_perelmanDensity_euclidean_quadratic (n : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin n),
      perelmanDensity n 1 (fun x => ‖x‖ ^ 2 / 4) x ∂volume) = 1 := by
  have heq (x : EuclideanSpace ℝ (Fin n)) :
      -(‖x‖ ^ 2 / 4) = -(1 / 4 : ℝ) * ‖x‖ ^ 2 := by ring
  simp only [perelmanDensity, heq, integral_const_mul]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 4)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, perelmanDensityPrefactor, mul_one]
  have hpi : Real.pi / (1 / 4) = 4 * Real.pi := by ring
  rw [hpi]
  change (4 * Real.pi) ^ (-(n : ℝ) / 2) * (4 * Real.pi) ^ ((n : ℝ) / 2) = 1
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < 4 * Real.pi)]
  have hn : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
  rw [hn, Real.rpow_zero]

/-- A single positive threshold gives the Gaussian lower mass bound on every larger
source ball, including the threshold itself and dimension zero. -/
theorem exists_pos_perelmanDensity_euclidean_ball_mass_ge
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ Z' : ℝ, Z ≤ Z' →
      1 - ε ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * Real.sqrt Z'),
        perelmanDensity n 1 (fun x => ‖x‖ ^ 2 / 4) x ∂volume := by
  have hcover := aecover_ball (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x := 0) (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop)
  have ht := hcover.integral_tendsto_of_countably_generated
    (perelmanDensity_euclidean_quadratic_integrable n)
  rw [integral_perelmanDensity_euclidean_quadratic] at ht
  obtain ⟨R, hR⟩ := eventually_atTop.mp (ht.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1)))
  have hm : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine ⟨(max R 1) ^ 2, sq_pos_of_pos hm, ?_⟩
  intro Z' hZ'
  have hs : max R 1 ≤ Real.sqrt Z' := by
    simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hm] using Real.sqrt_le_sqrt hZ'
  have hr : R ≤ 2 * Real.sqrt Z' := by linarith [le_max_left R 1]
  exact (hR (2 * Real.sqrt Z') hr).le

end DifferentialGeometry.PDE.RicciFlow.Entropy
