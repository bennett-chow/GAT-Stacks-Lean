/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PackingMeasure

/-! Exact positive-center reductions and finite atomic packing-mass bounds. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber

/-- Strict positivity at every center makes the zero-radius set empty. -/
theorem zeroRadiusCenters_eq_empty_of_pos {X : Type*} {C : Set X} {r : C → ℝ≥0}
    (hpos : ∀ x, 0 < r x) : zeroRadiusCenters C r = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨y, hy, rfl⟩
  exact (hpos y).ne' hy

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Finite positive centers with a common radius upper bound have actual
packing mass at most cardinality times that radius power. The Hausdorff
component is proved zero; no packing estimate is assumed. -/
theorem neckPackingMeasure_univ_le_card_mul_radius_bound (k : ℕ) {C : Set X}
    (r : C → ℝ≥0) (hC : C.Finite) (hpos : ∀ x, 0 < r x)
    {U : ℝ} (hbound : ∀ x, (r x : ℝ) ≤ U) :
    neckPackingMeasure k C r univ ≤ (Nat.card C : ℝ≥0∞) * ENNReal.ofReal (U ^ k) := by
  classical
  let : Fintype C := hC.fintype
  rw [neckPackingMeasure_univ, zeroRadiusCenters_eq_empty_of_pos hpos,
    measure_empty, add_zero]
  calc
    _ ≤ ∑' x : C, (r x : ℝ≥0∞) ^ k :=
      ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun x => (r x : ℝ≥0∞) ^ k)
    _ ≤ ∑' _x : C, ENNReal.ofReal (U ^ k) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have hp := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (r x).coe_nonneg (hbound x) k)
      simpa only [ENNReal.ofReal_pow (r x).coe_nonneg, ENNReal.ofReal_coe_nnreal] using hp
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- A positive radius floor supplies an actual atomic lower bound on every
positive ball centered at a selected neck center, independently of other atoms. -/
theorem neckPackingMeasure_ball_lower_of_radius_floor (k : ℕ) {C : Set X}
    (r : C → ℝ≥0) (x : C) {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s)
    (hfloor : ℓ ≤ (r x : ℝ)) :
    ENNReal.ofReal (ℓ ^ k) ≤ neckPackingMeasure k C r (ball (x : X) s) := by
  have hx : 0 < r x := by exact_mod_cast hℓ.trans_le hfloor
  have hp := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hℓ.le hfloor k)
  have hp' : ENNReal.ofReal (ℓ ^ k) ≤ (r x : ℝ≥0∞) ^ k := by
    simpa only [ENNReal.ofReal_pow (r x).coe_nonneg, ENNReal.ofReal_coe_nnreal] using hp
  exact hp'.trans ((radius_pow_le_neckPackingMeasure_singleton k r x hx).trans
    (measure_mono (singleton_subset_iff.mpr (mem_ball_self hs))))

end CheegerJiangNaber
