/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.MeasureTheory.VariationSingularScale
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp

/-! Actual singular scales under a positive change of radius and measure units. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace MeasureTheory
variable {X J : Type*} [MeasurableSpace X]

/-- Radius dilation and the corresponding inverse-square normalization of
the variation measure transform the actual threshold infimum and its cap. -/
theorem variationSingularScale_rescale_radius
    (B : ℝ → Set X) (V W : J → Measure X) (δ : ℝ)
    {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) :
    variationSingularScale (fun r => B (a * r))
      (fun j => ENNReal.ofReal (a ^ 2) • V j) W δ (R / a) =
        variationSingularScale B V W δ R / a := by
  let S := {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s ≤ r → r < R → ∀ j,
    ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r)}
  let T := {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s ≤ r → r < R / a → ∀ j,
    ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (a ^ 2) • V j) (B (a * r)) ≤
      ENNReal.ofReal δ * W j (B (a * r))}
  have heq (r : ℝ) (j : J) :
      ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (a ^ 2) • V j) (B (a * r)) =
        ENNReal.ofReal ((a * r) ^ 2) * V j (B (a * r)) := by
    change ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (a ^ 2) * V j (B (a * r))) = _
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg a)]
    simpa only [mul_assoc] using mul_left_comm
      (ENNReal.ofReal (r ^ 2)) (ENNReal.ofReal (a ^ 2)) (V j (B (a * r)))
  let e := OrderIso.mulLeft₀ a ha
  have himage : e '' T = S := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨mul_nonneg ha.le ht.1, ?_⟩
      intro r htr hrR j
      have hh := ht.2 (r / a) ((le_div_iff₀ ha).2 (by simpa [e, mul_comm] using htr))
        ((div_lt_div_iff_of_pos_right ha).2 hrR) j
      rw [heq] at hh
      simpa only [mul_div_cancel₀ r ha.ne'] using hh
    · intro hs
      refine ⟨s / a, ⟨div_nonneg hs.1 ha.le, ?_⟩, ?_⟩
      · intro r hsr hrR j
        rw [heq]
        apply hs.2 (a * r)
        · simpa only [mul_comm] using (div_le_iff₀ ha).1 hsr
        · simpa only [mul_comm] using (lt_div_iff₀ ha).1 hrR
      · change a * (s / a) = s
        field_simp
  have hcap : R / a ∈ T :=
    ⟨div_nonneg hR ha.le, fun r hr hrR => (not_lt_of_ge hr hrR).elim⟩
  have hh := e.map_csInf' ⟨R / a, hcap⟩ (show BddBelow T from ⟨0, fun _ hs => hs.1⟩)
  rw [himage] at hh
  change a * sInf T = sInf S at hh
  change sInf T = sInf S / a
  apply (eq_div_iff ha.ne').2
  simpa only [mul_comm] using hh
end MeasureTheory
