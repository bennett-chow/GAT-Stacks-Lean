/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Covering.VariationCharge

/-!
# Total variation charge on the reference ball

The numerator is the sum of the positive-degree prefix Laplacian variations.
The lower wedge-mass comparison on the reference ball cancels its ordinary
volume and gives a dimension-uniform tolerance for the bad image.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

/-- After normalization by the total wedge mass, the charge of all prefix
variations is bounded by the higher-order error times an explicit constant. -/
theorem normalized_prefix_variation_charge_le {X : Type*} [MeasurableSpace X]
    (k : ℕ) (v : Fin k → Measure X) (U : Set X) (m W : ℝ≥0∞) (hm : m ≠ 0) (hf : m ≠ ⊤)
    (hW : ENNReal.ofReal (1 / 2) * m ≤ W) {C η θ : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hv : ∀ j, v j U ≤ ENNReal.ofReal θ * m) :
    ENNReal.ofReal C * (ENNReal.ofReal C) ^ 3 * W⁻¹ * (ENNReal.ofReal η)⁻¹ *
      (2 : ℝ≥0∞) ^ k * (∑ j, v j) U ≤
      ENNReal.ofReal (2 * C * C ^ 3 * η⁻¹ * 2 ^ k * (k : ℝ) * θ) := by
  classical
  have hhalf : ENNReal.ofReal (1 / 2) ≠ 0 := by norm_num
  have hsum : (∑ j, v j) U ≤ (k : ℝ≥0∞) * (ENNReal.ofReal θ * m) := by
    rw [Measure.finsetSum_apply]
    exact (Finset.sum_le_sum (fun j _ => hv j)).trans_eq (by simp)
  have hinv : W⁻¹ ≤ 2 * m⁻¹ := by
    apply (ENNReal.inv_le_inv' hW).trans_eq
    rw [ENNReal.mul_inv (Or.inl hhalf) (Or.inl ENNReal.ofReal_ne_top)]
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  calc
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C) ^ 3 * (2 * m⁻¹) * (ENNReal.ofReal η)⁻¹ *
        (2 : ℝ≥0∞) ^ k * ((k : ℝ≥0∞) * (ENNReal.ofReal θ * m)) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hinv) le_rfl) le_rfl) hsum
    _ = (m⁻¹ * m) * (2 * ENNReal.ofReal C * (ENNReal.ofReal C) ^ 3 * (ENNReal.ofReal η)⁻¹ *
        (2 : ℝ≥0∞) ^ k * (k : ℝ≥0∞) * ENNReal.ofReal θ) := by ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hm hf, one_mul]
      simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C * C ^ 3 * η⁻¹ * 2 ^ k * (k : ℝ)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C * C ^ 3 * η⁻¹ * 2 ^ k),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C * C ^ 3 * η⁻¹),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C * C ^ 3),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow hC.le,
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos hη, ENNReal.ofReal_ofNat]

end MeasureTheory
