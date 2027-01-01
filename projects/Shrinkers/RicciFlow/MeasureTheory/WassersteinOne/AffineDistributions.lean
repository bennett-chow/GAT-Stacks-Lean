/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.CalibratedMap

/-! # Exact transport between unequal affine dilations of one distribution

The common-input coupling is optimal even when the two centers differ. A
distance function from the center of their relative homothety calibrates it.
The result applies to arbitrary finite-first-moment distributions, including
the isotropic Gaussian laws used in the parabolic-distance model calculation.
-/

set_option autoImplicit false
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- For two distinct nonnegative scales, the common-input affine coupling is
optimal. The smaller scale may be zero, giving a point mass. -/
theorem wassersteinOnePrimal_map_affine_smul_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : ProbabilityMeasure E) (m₁ m₂ : E) {s₁ s₂ : ℝ}
    (hs₂ : 0 ≤ s₂) (hs : s₂ < s₁) (hμ : Integrable id (μ : Measure E)) :
    wassersteinOnePrimal (μ.map (fun x => m₁ + s₁ • x))
      (μ.map (fun x => m₂ + s₂ • x)) =
        ∫⁻ x, ENNReal.ofReal ‖(m₁ - m₂) + (s₁ - s₂) • x‖ ∂(μ : Measure E) := by
  have hs₁ : 0 < s₁ := hs₂.trans_lt hs
  let a := s₂ / s₁
  have ha0 : 0 ≤ a := div_nonneg hs₂ hs₁.le
  have ha1 : a < 1 := (div_lt_one hs₁).mpr hs
  have ha : a * s₁ = s₂ := div_mul_cancel₀ _ hs₁.ne'
  let c := (1 - a)⁻¹ • (m₂ - a • m₁)
  have hc : (1 - a) • c = m₂ - a • m₁ := by
    dsimp only [c]
    rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr ha1).ne', one_smul]
  have hm : m₂ = (1 - a) • c + a • m₁ := by rw [hc]; abel
  have hrel (x : E) : m₂ + s₂ • x - c = a • (m₁ + s₁ • x - c) := by
    rw [hm]
    simp only [sub_smul, one_smul, smul_sub, smul_add, smul_smul, ha]
    abel
  have hleft (x : E) : dist (m₁ + s₁ • x) (m₂ + s₂ • x) =
      (1 - a) * dist (m₁ + s₁ • x) c := by
    rw [dist_eq_norm]
    have he : (m₁ + s₁ • x) - (m₂ + s₂ • x) =
        (1 - a) • (m₁ + s₁ • x - c) := by
      calc
        _ = (m₁ + s₁ • x - c) - (m₂ + s₂ • x - c) := by abel
        _ = _ := by rw [hrel, sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha1.le), dist_eq_norm]
  have hright (x : E) : dist (m₂ + s₂ • x) c = a * dist (m₁ + s₁ • x) c := by
    rw [dist_eq_norm, hrel, norm_smul, Real.norm_of_nonneg ha0, dist_eq_norm]
  have hint : Integrable (fun x => m₁ + s₁ • x - c) (μ : Measure E) :=
    ((integrable_const m₁).add (hμ.smul s₁)).sub (integrable_const c)
  have hfinite : (∫⁻ x, ENNReal.ofReal (dist (m₁ + s₁ • x) c)
      ∂(μ : Measure E)) ≠ ⊤ := by
    simpa only [dist_eq_norm] using
      (hasFiniteIntegral_iff_norm _ |>.mp hint.hasFiniteIntegral).ne
  rw [wassersteinOnePrimal_map_eq_of_calibration μ (by fun_prop) (by fun_prop)
    (LipschitzWith.dist_left c) (fun _ => dist_nonneg) hfinite
    (fun x => by rw [hleft, hright]; ring)]
  apply lintegral_congr
  intro x
  rw [edist_dist, dist_eq_norm]
  congr 2
  rw [sub_smul]
  abel

end MeasureTheory.ProbabilityMeasure
