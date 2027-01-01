/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-!
# ClosedDissipation

Closed energy differentiation and exact weighted dissipation.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
namespace intervalIntegral
/-- Signed reverse weighted dissipation from the actual closed energy derivative. -/
theorem reverse_weighted_dissipation_closed
    {a b : ℝ} (hab : a ≤ b) {A D : ℝ → ℝ}
    (hA : ContinuousOn A (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivAt A (-D r) r) :
    (∫ r in a..b, A r) - (b-a)*A b = ∫ r in a..b, (r-a)*D r := by
  have hiA : IntervalIntegrable A volume a b := hA.intervalIntegrable_of_Icc hab
  have hiD : IntervalIntegrable (fun r => (r-a)*D r) volume a b :=
    (((continuous_id.sub continuous_const).continuousOn).mul hD).intervalIntegrable_of_Icc hab
  have hh := integral_eq_sub_of_hasDerivAt_of_le hab
    (((continuous_id.sub continuous_const).continuousOn).mul hA)
    (fun r hr => (((hasDerivAt_id r).sub_const a).mul (hd r hr)).congr_deriv
      (by simp only [id_eq, one_mul]; ring)) (hiA.sub hiD)
  rw [integral_sub hiA hiD] at hh
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq, sub_self, zero_mul, sub_zero] at hh
  linarith

/-- Signed forward weighted dissipation with the opposite endpoint weight. -/
theorem forward_weighted_dissipation_closed
    {a b : ℝ} (hab : a ≤ b) {A D : ℝ → ℝ}
    (hA : ContinuousOn A (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivAt A (-D r) r) :
    (b-a)*A a - (∫ r in a..b, A r) = ∫ r in a..b, (b-r)*D r := by
  have hiA : IntervalIntegrable A volume a b := hA.intervalIntegrable_of_Icc hab
  have hiD : IntervalIntegrable (fun r => (b-r)*D r) volume a b :=
    (((continuous_const.sub continuous_id).continuousOn).mul hD).intervalIntegrable_of_Icc hab
  have hh := integral_eq_sub_of_hasDerivAt_of_le hab
    (((continuous_const.sub continuous_id).continuousOn).mul hA)
    (fun r hr => (((hasDerivAt_const r b).sub (hasDerivAt_id r)).mul (hd r hr)).congr_deriv
      (by simp only [Pi.sub_apply, Pi.neg_apply, id_eq, zero_sub]; ring)) (hiA.neg.sub hiD)
  rw [integral_sub hiA.neg hiD] at hh
  simp only [Pi.neg_apply, integral_neg] at hh
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq, sub_self, zero_mul, zero_sub] at hh
  linarith

/-- A positive interior weight detects every interior zero of a continuous
nonnegative density; no positive lower bound on the weight is needed. -/
theorem weighted_integral_eq_zero_iff
    {a b : ℝ} (hab : a ≤ b) {w D : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hwpos : ∀ r ∈ Ioo a b, 0 < w r) (hDnonneg : ∀ r ∈ Ioo a b, 0 ≤ D r) :
    (∫ r in a..b, w r * D r) = 0 ↔ ∀ r ∈ Ioo a b, D r = 0 := by
  have hi : IntervalIntegrable (fun r => w r * D r) volume a b :=
    (hw.mul hD).intervalIntegrable_of_Icc hab
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun r => w r * D r) := by
    apply ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall (fun r hr => mul_nonneg (hwpos r hr).le (hDnonneg r hr))
  constructor
  · intro hz
    have he := (integral_eq_zero_iff_of_le_of_nonneg_ae hab hnn hi).mp hz
    have heo : (fun r => w r * D r) =ᵐ[volume.restrict (Ioo a b)] (0 : ℝ → ℝ) := by
      change ∀ᵐ r ∂volume.restrict (Ioo a b), w r * D r = 0
      change ∀ᵐ r ∂volume.restrict (Ioc a b), w r * D r = 0 at he
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp he] with r hr hro
      exact hr (Ioo_subset_Ioc_self hro)
    have heq := Measure.eqOn_open_of_ae_eq heo isOpen_Ioo
      ((hw.mul hD).mono Ioo_subset_Icc_self) continuous_zero.continuousOn
    intro r hr
    exact (mul_eq_zero.mp (heq hr)).resolve_left (hwpos r hr).ne'
  · intro hz
    apply (integral_eq_zero_iff_of_le_of_nonneg_ae hab hnn hi).mpr
    change ∀ᵐ r ∂volume.restrict (Ioc a b), w r * D r = 0
    apply ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall (fun r hr => by simp only [hz r hr, mul_zero])
end intervalIntegral
