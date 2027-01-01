/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.QuadricCone
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # The invariant map from complex two-space to the quadratic cone -/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.Kummer

/-- The actual invariant polynomial map `(z₁,z₂) ↦ (z₁²,z₁z₂,z₂²)`. -/
@[expose] def quadraticMap : C(ℂ × ℂ, QuadricCone) where
  toFun z := ⟨(z.1 ^ 2, z.1 * z.2, z.2 ^ 2), by ring⟩
  continuous_toFun := by fun_prop

@[simp]
theorem quadraticMap_neg (z : ℂ × ℂ) : quadraticMap (-z) = quadraticMap z := by
  apply Subtype.ext
  simp [quadraticMap]

/-- The invariant coordinates distinguish precisely the antipodal orbits. -/
theorem quadraticMap_eq_iff (z w : ℂ × ℂ) :
    quadraticMap z = quadraticMap w ↔ z = w ∨ z = -w := by
  constructor
  · intro h
    have hX := congrArg (fun q : QuadricCone => q.1.1) h
    have hY := congrArg (fun q : QuadricCone => q.1.2.1) h
    have hZ := congrArg (fun q : QuadricCone => q.1.2.2) h
    change z.1 ^ 2 = w.1 ^ 2 at hX
    change z.1 * z.2 = w.1 * w.2 at hY
    change z.2 ^ 2 = w.2 ^ 2 at hZ
    by_cases hz : z.1 = 0
    · have hw : w.1 = 0 := eq_zero_of_pow_eq_zero (n := 2)
        (by simpa only [hz, zero_pow (by decide : 2 ≠ 0)] using hX.symm)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hZ with h2 | h2
      · exact Or.inl (Prod.ext (hz.trans hw.symm) h2)
      · exact Or.inr (Prod.ext (by simp [hz, hw]) h2)
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hX with h1 | h1
      · rw [← h1] at hY
        exact Or.inl (Prod.ext h1 (mul_left_cancel₀ hz hY))
      · have h2 : z.1 * z.2 = z.1 * (-w.2) := by
          calc
            z.1 * z.2 = w.1 * w.2 := hY
            _ = z.1 * (-w.2) := by rw [h1]; ring
        exact Or.inr (Prod.ext h1 (mul_left_cancel₀ hz h2))
  · rintro (rfl | rfl)
    · rfl
    · exact quadraticMap_neg w

/-- Every point of the quadratic cone is represented by an actual pair of
complex numbers; complex square roots supply the two coordinate cases. -/
theorem quadraticMap_surjective : Function.Surjective quadraticMap := by
  intro q
  by_cases hx : q.1.1 = 0
  · have hy : q.1.2.1 = 0 := by
      apply eq_zero_of_pow_eq_zero
      simpa only [hx, zero_mul] using q.property.symm
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq q.1.2.2 (by decide : 0 < 2)
    refine ⟨(0, b), Subtype.ext ?_⟩
    change ((0 : ℂ) ^ 2, 0 * b, b ^ 2) = q.1
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, hb]
    exact Prod.ext hx.symm (Prod.ext hy.symm rfl)
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq q.1.1 (by decide : 0 < 2)
    have ha0 : a ≠ 0 := by intro h; simp [h] at ha; exact hx ha.symm
    refine ⟨(a, q.1.2.1 / a), Subtype.ext ?_⟩
    change (a ^ 2, a * (q.1.2.1 / a), (q.1.2.1 / a) ^ 2) = q.1
    refine Prod.ext ha (Prod.ext ?_ ?_)
    · field_simp
    · rw [div_pow, ha]
      exact (div_eq_iff hx).mpr (by simpa only [mul_comm] using q.property.symm)

/-- The polynomial quotient map is proper: bounded invariant coordinates bound
both original complex coordinates through their squared norms. -/
theorem isProperMap_quadraticMap : IsProperMap quadraticMap := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨quadraticMap.continuous, ?_⟩
  intro K hK
  obtain ⟨R, hR⟩ := (hK.image continuous_subtype_val).isBounded.subset_closedBall
    (0 : ℂ × ℂ × ℂ)
  apply (isCompact_closedBall (0 : ℂ × ℂ) (max R 1)).of_isClosed_subset
    (hK.isClosed.preimage quadraticMap.continuous)
  intro z hz
  have hbound : ‖(quadraticMap z).1‖ ≤ R := by
    simpa only [mem_closedBall, dist_zero_right] using hR (mem_image_of_mem Subtype.val hz)
  have h1 := (norm_fst_le (quadraticMap z).1).trans hbound
  have h2 := ((norm_snd_le (quadraticMap z).1.2).trans
    (norm_snd_le (quadraticMap z).1)).trans hbound
  change ‖z.1 ^ 2‖ ≤ R at h1
  change ‖z.2 ^ 2‖ ≤ R at h2
  rw [norm_pow] at h1 h2
  rw [mem_closedBall, dist_zero_right, norm_prod_le_iff]
  constructor <;> nlinarith [le_max_left R 1, le_max_right R 1]

end Smoothability.Kummer
