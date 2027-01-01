/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PackingBoundsContract

/-! An active basepoint forces the provisional packing constant to be at least one. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X} {N : NeckGeometry n k δ η p} {B : ℝ}

/-- Apply both S3 bounds to the same unit ball at an active basepoint.
No metric volume comparison or positivity assumption on packing mass is needed. -/
theorem HasAdmissibleNeckPackingBounds.one_le_of_base_radius_le
    (h : HasAdmissibleNeckPackingBounds N B) (hbase : N.radius ⟨p, N.base_mem⟩ ≤ 1) :
    1 ≤ B := by
  obtain ⟨hl, hu⟩ := h.2 ⟨p, N.base_mem⟩ 1 (by norm_num) hbase le_rfl
    (by simp only [NNReal.coe_one, mul_one]; exact subset_rfl)
  have he : ENNReal.ofReal B⁻¹ ≤ ENNReal.ofReal B := by
    simpa only [NNReal.coe_one, one_pow, mul_one] using hl.trans hu
  have hinv : B⁻¹ ≤ B := (ENNReal.ofReal_le_ofReal_iff h.1.le).mp he
  rw [← one_div] at hinv
  have hsq : 1 ≤ B * B := (div_le_iff₀ h.1).mp hinv
  nlinarith only [hsq, h.1]

end CheegerJiangNaber
