/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedBoundaryPerturbation
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeAlgebra
import CheegerColdingNaber.MeasureTheory.L2Norm

/-! Relaxed boundary comparison for an arbitrary Lipschitz reference. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- A lower energy bound for Lipschitz competitors in the boundary class of
any Lipschitz reference survives canonical L2 relaxation. Its Lipschitz
constant need not be one. The almost-everywhere boundary condition is retained. -/
theorem le_energy_relaxedSlope_of_lipschitz_boundary_lower_bound
    (μ : Measure X) [IsProbabilityMeasure μ] (p : X) {R : ℝ} (hR : 0 < R)
    (hmass : μ (ball p R) = 1) {H : X → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    {r₀ : ℝ} (hr₀ : r₀ < R) {c : ℝ}
    (hlower : ∀ (V : X → ℝ) (A : ℝ≥0), LipschitzWith A V →
      ∀ r : ℝ, 0 < r → r < R → (∀ x, r ≤ dist x p → V x = H x) →
        c ≤ ∫ x, (pointwiseLipschitz V x).toReal ^ 2 ∂μ)
    {f g : Lp ℝ 2 μ}
    (hboundary : ∀ᵐ x ∂μ, r₀ ≤ dist x p → f x = H x)
    (hrel : IsRelaxedSlope μ f g) :
    c ≤ ∫ x, g x ^ 2 ∂μ := by
  let s : ℝ := (K : ℝ) + 1
  have hs : 0 < s := by dsimp [s]; positivity
  have hcoef : ‖s⁻¹‖₊ * K ≤ 1 := by
    change ‖s⁻¹‖ * (K : ℝ) ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have hks : (K : ℝ) ≤ s := by dsimp [s]; linarith
    exact (mul_le_mul_of_nonneg_left hks (inv_pos.mpr hs).le).trans_eq
      (inv_mul_cancel₀ hs.ne')
  have hscaled : LipschitzWith 1 (fun x => s⁻¹ * H x) :=
    ((lipschitzWith_smul s⁻¹).comp hH).weaken hcoef
  have hlowerScaled : ∀ (V : X → ℝ) (A : ℝ≥0), LipschitzWith A V →
      ∀ r : ℝ, 0 < r → r < R → (∀ x, r ≤ dist x p → V x = s⁻¹ * H x) →
        c * (s⁻¹) ^ 2 ≤ ∫ x, (pointwiseLipschitz V x).toReal ^ 2 ∂μ := by
    intro V A hV r hr hrR hag
    have hback := hlower (fun x => s * V x) (‖s‖₊ * A)
      ((lipschitzWith_smul s).comp hV) r hr hrR (fun x hx => by
        rw [hag x hx, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul])
    have he : (∫ x, (pointwiseLipschitz (fun y => s * V y) x).toReal ^ 2 ∂μ) =
        s ^ 2 * ∫ x, (pointwiseLipschitz V x).toReal ^ 2 ∂μ := by
      simp only [pointwiseLipschitz_const_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg s), mul_pow, sq_abs, integral_const_mul]
    rw [he] at hback
    have hh := mul_le_mul_of_nonneg_left hback (sq_nonneg s⁻¹)
    calc
      c * (s⁻¹) ^ 2 = (s⁻¹) ^ 2 * c := mul_comm _ _
      _ ≤ (s⁻¹) ^ 2 * (s ^ 2 * ∫ x, (pointwiseLipschitz V x).toReal ^ 2 ∂μ) := hh
      _ = _ := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow, one_mul]
  have hboundaryScaled : ∀ᵐ x ∂μ, r₀ ≤ dist x p → (s⁻¹ • f) x = s⁻¹ * H x := by
    filter_upwards [hboundary, Lp.coeFn_smul s⁻¹ f] with x hx hfx
    intro hxr
    simp only [hfx, Pi.smul_apply, smul_eq_mul, hx hxr]
  have hh := le_energy_relaxedSlope_of_ae_boundary_lower_bound μ p hR hmass hscaled
    hr₀ hlowerScaled hboundaryScaled (hrel.smul s⁻¹)
  rw [← Lp.norm_sq_eq_integral_sq, norm_smul, Real.norm_eq_abs, abs_abs, mul_pow,
    sq_abs, Lp.norm_sq_eq_integral_sq] at hh
  exact le_of_mul_le_mul_left
    (by simpa only [mul_comm c] using hh) (sq_pos_of_pos (inv_pos.mpr hs))
end MeasureTheory
