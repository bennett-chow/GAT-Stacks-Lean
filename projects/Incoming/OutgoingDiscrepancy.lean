/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact

/-! # The lower bound for the logarithmic density ratio

On a common compact model use the same normalized squared sizes for
both density factorizations. The effective discrepancy difference gives
the exponent order. All singular powers are evaluated on the open set.
-/

open Set

namespace MMPCheck.Projective

/-- The smooth positive factors are compared on the compact model.
The divisorial factors are compared only on the common regular locus,
where every normalized squared size is positive and at most one. -/
theorem outgoing_log_ratio_lower {Y X ι : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [Fintype ι] (j : X → Y) (r : Y → ι → ℝ) (αplus αminus : ι → ℝ)
    (p₀ m₀ : Y → ℝ) (p m P : X → ℝ)
    (hc : Continuous p₀) (hd : Continuous m₀) (hp₀ : ∀ y, 0 < p₀ y) (hm₀ : ∀ y, 0 < m₀ y)
    (hr : ∀ x i, 0 < r (j x) i ∧ r (j x) i ≤ 1)
    (he : ∀ i, αminus i ≤ αplus i)
    (hp : ∀ x, p x = p₀ (j x) * ∏ i, r (j x) i ^ (αplus i))
    (hm : ∀ x, m x = m₀ (j x) * ∏ i, r (j x) i ^ (αminus i))
    (hP : ∀ x, P x = Real.log (m x / p x)) :
    ∃ L : ℝ, ∀ x, L ≤ P x := by
  have hlog : Continuous (fun y => Real.log (m₀ y / p₀ y)) :=
    (hd.div hc (fun y => (hp₀ y).ne')).log fun y => (div_pos (hm₀ y) (hp₀ y)).ne'
  obtain ⟨L, hL⟩ := isCompact_univ.bddBelow_image hlog.continuousOn
  refine ⟨L, ?_⟩
  intro x
  have hx : L ≤ Real.log (m₀ (j x) / p₀ (j x)) := hL ⟨j x, mem_univ _, rfl⟩
  apply hx.trans
  rw [hP, hm, hp]
  apply Real.log_le_log (div_pos (hm₀ _) (hp₀ _))
  have hpos : 0 < ∏ i, r (j x) i ^ (αplus i) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hr x i).1 _
  have hcmp : (∏ i, r (j x) i ^ (αplus i)) ≤ ∏ i, r (j x) i ^ (αminus i) :=
    Finset.prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos (hr x i).1 _).le)
      (fun i _ => Real.rpow_le_rpow_of_exponent_ge (hr x i).1 (hr x i).2 (he i))
  exact (mul_div_mul_right (m₀ (j x)) (p₀ (j x)) hpos.ne').symm.le.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcmp (hm₀ _).le)
      (mul_pos (hp₀ _) hpos).le)

end MMPCheck.Projective
