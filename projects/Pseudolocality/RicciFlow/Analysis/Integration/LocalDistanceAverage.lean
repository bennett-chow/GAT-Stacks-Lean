/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.DistanceAverage

/-! # Normalized local kernel averages approximate distance -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
namespace RicciFlow.Analysis.Integration

/-- A nonnegative integrable kernel with positive mass and support in a ball
has an integrable distance numerator. Its actual normalized average differs
from distance by at most the support radius. -/
theorem normalized_local_distance_average_close
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (p x : X) {k : X → ℝ} {r : ℝ}
    (hk : ∀ y, 0 ≤ k y) (hki : Integrable k μ) (hmass : 0 < ∫ y, k y ∂μ)
    (hsupport : ∀ y, k y ≠ 0 → dist x y ≤ r) :
    Integrable (fun y => k y * dist p y) μ ∧
      |(∫ y, k y * dist p y ∂μ) / (∫ y, k y ∂μ) - dist p x| ≤ r := by
  let N := ∫ y, k y ∂μ
  have hN : 0 < N := hmass
  have hm : Integrable (fun y => k y * dist x y) μ := by
    apply (hki.mul_const r).mono'
      (hki.aestronglyMeasurable.mul
        (continuous_const.dist continuous_id).aestronglyMeasurable)
    apply Eventually.of_forall
    intro y
    change ‖k y * dist x y‖ ≤ k y * r
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk y) dist_nonneg)]
    by_cases hy : k y = 0
    · simp only [hy, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left (hsupport y hy) (hk y)
  have hmb : (∫ y, k y * dist x y ∂μ) ≤ r * N := by
    calc
      _ ≤ ∫ y, k y * r ∂μ := by
        apply integral_mono hm (hki.mul_const r)
        intro y
        by_cases hy : k y = 0
        · simp only [hy, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hsupport y hy) (hk y)
      _ = r * N := by rw [integral_mul_const]; ring
  have hnormmass : ∫ y, k y / N ∂μ = 1 := by
    rw [integral_div]
    exact div_self hN.ne'
  have hnormmoment : Integrable (fun y => (k y / N) * dist x y) μ := by
    convert hm.div_const N using 1
    ext y
    ring
  obtain ⟨hi, hb⟩ := distance_average_integrable_and_close μ p x
    (fun y => div_nonneg (hk y) hN.le) (hki.div_const N) hnormmass hnormmoment
  have hraw : Integrable (fun y => k y * dist p y) μ := by
    convert hi.mul_const N using 1
    ext y
    field_simp
  refine ⟨hraw, ?_⟩
  have he (q : X) : (∫ y, (k y / N) * dist q y ∂μ) =
      (∫ y, k y * dist q y ∂μ) / N := by
    rw [← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by ring)
  rw [he p, he x] at hb
  exact hb.trans ((div_le_iff₀ hN).mpr hmb)

end RicciFlow.Analysis.Integration
