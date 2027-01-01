/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Subcritical moments from scale sublevel estimates

The tail exponent is strictly larger than the moment exponent. Layer cake
gives an explicit finite coefficient, uniform over the measured region.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace DifferentialGeometry.RegularityScale
variable {X : Type*} [MeasurableSpace X]

private theorem lintegral_tail_bound (μ : Measure X) {f : X → ℝ}
    (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f) (A : ℝ≥0∞) {a : ℝ} (ha : a < -1)
    (h : ∀ t : ℝ, 1 < t → μ {x | t < f x} ≤ A * ENNReal.ofReal (t ^ a)) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ μ univ + A * ENNReal.ofReal (-1 / (a + 1)) := by
  let F (t : ℝ) := μ {x | t < f x}
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      by_cases ht1 : t ≤ 1
      · exact Or.inl ⟨ht, ht1⟩
      · exact Or.inr (lt_of_not_ge ht1)
    · rintro (ht | ht)
      · exact ht.1
      · linarith
  rw [lintegral_eq_lintegral_meas_lt μ hf0 hf, hunion]
  apply (lintegral_union_le F _ _).trans (add_le_add ?_ ?_)
  · calc
      ∫⁻ t in Ioc (0 : ℝ) 1, F t ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, μ univ :=
        lintegral_mono fun _ => measure_mono (subset_univ _)
      _ = _ := by simp [Real.volume_Ioc]
  · calc
      ∫⁻ t in Ioi (1 : ℝ), F t ≤ ∫⁻ t in Ioi (1 : ℝ), A * ENNReal.ofReal (t ^ a) :=
        setLIntegral_mono' measurableSet_Ioi h
      _ = A * ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ a) :=
        lintegral_const_mul _ (by fun_prop)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha zero_lt_one),
          integral_Ioi_rpow_of_lt ha zero_lt_one, Real.one_rpow]
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _

private theorem scale_mem_sublevel_of_power_gt {K ρ q t : ℝ} (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hKρ : K ≤ 1 / ρ ^ 2) (hq : 0 < q) (ht : 0 < t) (h : t < K ^ q) :
    ρ ≤ t ^ (-1 / (2 * q)) := by
  by_contra! hbad
  have hb := Real.rpow_lt_rpow (Real.rpow_nonneg ht.le _) hbad (mul_pos two_pos hq)
  rw [← Real.rpow_mul ht.le, show (-1 / (2 * q)) * (2 * q) = -1 by field_simp,
    Real.rpow_neg_one] at hb
  have hbound := Real.rpow_le_rpow hK hKρ hq.le
  have he : (1 / ρ ^ 2) ^ q = (ρ ^ (2 * q))⁻¹ := by
    rw [one_div, Real.inv_rpow (sq_nonneg _), Real.rpow_mul hρ.le]
    norm_cast
  rw [he] at hbound
  have hi := (inv_le_comm₀ ht (Real.rpow_pos_of_pos hρ _)).mp hb.le
  exact (not_lt_of_ge hi) (h.trans_le hbound)

/-- If a positive radius controls curvature by ρ⁻² and its sublevel volumes
decay as r^(2p), then all moments of order q < p satisfy a uniform bound. -/
theorem lintegral_rpow_le_of_scale_sublevel (μ : Measure X) {K ρ : X → ℝ}
    (hK : AEMeasurable K μ) (hK0 : ∀ x, 0 ≤ K x) (hρ : ∀ x, 0 < ρ x)
    (hKρ : ∀ x, K x ≤ 1 / ρ x ^ 2) {p q : ℝ} (hq : 0 < q) (hqp : q < p)
    (A : ℝ≥0∞) (hsub : ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ {x | ρ x ≤ r} ≤ A * ENNReal.ofReal (r ^ (2 * p))) :
    ∫⁻ x, ENNReal.ofReal (K x ^ q) ∂μ ≤ μ univ + A * ENNReal.ofReal (q / (p - q)) := by
  have ha : -(p / q) < -1 := by linarith [(one_lt_div hq).mpr hqp]
  have hc : -1 / (-(p / q) + 1) = q / (p - q) := by
    apply (div_eq_div_iff (show -(p/q) + 1 ≠ 0 by linarith) (sub_ne_zero.mpr hqp.ne')).mpr
    field_simp
    ring
  rw [← hc]
  refine lintegral_tail_bound μ (hK.pow_const q)
    (.of_forall fun x => Real.rpow_nonneg (hK0 x) _) A ha ?_
  intro t ht
  have ht0 := zero_lt_one.trans ht
  let r := t ^ (-1 / (2 * q))
  have hr : 0 < r := Real.rpow_pos_of_pos ht0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht.le
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have he : r ^ (2 * p) = t ^ (-(p / q)) := by
    rw [← Real.rpow_mul ht0.le]
    congr 1
    field_simp
  exact (measure_mono (fun x hx =>
    scale_mem_sublevel_of_power_gt (hK0 x) (hρ x) (hKρ x) hq ht0 hx)).trans
    ((hsub r hr hr1).trans_eq (by rw [he]))

end DifferentialGeometry.RegularityScale
