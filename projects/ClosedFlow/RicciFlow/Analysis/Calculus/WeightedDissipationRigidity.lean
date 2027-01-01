/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ClosedDissipation
/-!
# WeightedDissipationRigidity

Positive weights detect an integrable interior dissipation.
No finite endpoint density is assumed.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
namespace intervalIntegral
/-- A positive interior weight detects every interior zero of a continuous
nonnegative density; no positive lower bound on the weight is needed. -/
theorem weighted_integral_eq_zero_iff_of_integrable
    {a b : ℝ} (hab : a ≤ b) {w D : ℝ → ℝ}
    (hw : ContinuousOn w (Ioo a b)) (hD : ContinuousOn D (Ioo a b))
    (hi : IntervalIntegrable (fun r => w r * D r) volume a b)
    (hwpos : ∀ r ∈ Ioo a b, 0 < w r) (hDnonneg : ∀ r ∈ Ioo a b, 0 ≤ D r) :
    (∫ r in a..b, w r * D r) = 0 ↔ ∀ r ∈ Ioo a b, D r = 0 := by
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
      (hw.mul hD) continuous_zero.continuousOn
    intro r hr
    exact (mul_eq_zero.mp (heq hr)).resolve_left (hwpos r hr).ne'
  · intro hz
    apply (integral_eq_zero_iff_of_le_of_nonneg_ae hab hnn hi).mpr
    change ∀ᵐ r ∂volume.restrict (Ioc a b), w r * D r = 0
    apply ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall (fun r hr => by simp only [hz r hr, mul_zero])
end intervalIntegral
