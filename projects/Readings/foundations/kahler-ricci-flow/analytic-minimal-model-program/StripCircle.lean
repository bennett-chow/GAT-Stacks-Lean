/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StripCap
import RicciFlow.Topology.MetricSpace.CircleLipschitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The capped family and its chord modulus

The distance on a circle is the length of a shorter arc. The sine of the
corresponding half angle controls that distance after rescaling. This
gives the squared modulus used for comparison on the product.
-/

open Set

namespace Real

variable {X : Type*} {v : X → ℝ → ℝ} {L C R K : ℝ}

/-- The quadratic correction costs at most four times the coefficient
times the radius in the Lipschitz estimate. Taking a maximum costs nothing. -/
theorem abs_sub_stripCap_le (hc : 0 ≤ C)
    (bound : ∀ x r s, |r| ≤ R → |s| ≤ R → |v x r - v x s| ≤ L * |r - s|)
    (x : X) {r s : ℝ} (hr : |r| ≤ R) (hs : |s| ≤ R) :
    |stripCap v C K x r - stripCap v C K x s| ≤ (L + 4 * C * R) * |r - s| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show v x r - 2 * C * r ^ 2 - (v x s - 2 * C * s ^ 2) =
    v x r - v x s - 2 * C * (r + s) * (r - s) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul (2 * C), abs_of_nonneg (show 0 ≤ 2 * C by positivity)]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((abs_add_le r s).trans (add_le_add hr hs))
      (show 0 ≤ 2 * C by positivity)) (abs_nonneg (r - s))
  linarith [bound x r s hr hs]

/-- Glue a capped family on a closed interval, keeping its Lipschitz
bound on the quotient and obtaining a smooth squared chord penalty. -/
theorem exists_circle_stripCap (hr : 0 < R) (hl : 0 ≤ L) (hc : 0 ≤ C)
    (bound : ∀ x r s, |r| ≤ R → |s| ≤ R → |v x r - v x s| ≤ L * |r - s|)
    (seam : ∀ x, stripCap v C K x (-R) = stripCap v C K x R) :
    let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
    ∃ V : X → AddCircle (2 * R) → ℝ,
      (∀ x r, |r| ≤ R → V x ↑r = stripCap v C K x r) ∧
      (∀ x z y, |V x y - V x z| ≤ (L + 4 * C * R) * dist z y) ∧
      ∀ x z y, (V x y - V x z) ^ 2 ≤ ((L + 4 * C * R) * R) ^ 2 *
        sin (π / 2 * (dist z y / R)) ^ 2 := by
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  let V := fun x => AddCircle.liftIco (2 * R) (-R) (stripCap v C K x)
  have edge : -R + 2 * R = R := by ring
  have lip (x : X) (z y : AddCircle (2 * R)) :
      |V x y - V x z| ≤ (L + 4 * C * R) * dist z y := by
    rw [← Real.dist_eq, dist_comm (V x y)]
    apply AddCircle.dist_liftIco_le
    · rw [edge, seam]
    · intro r hr' s hs'
      rw [edge, mem_Icc, ← abs_le] at hr' hs'
      rw [Real.dist_eq]
      exact abs_sub_stripCap_le hc bound x hr' hs'
  refine ⟨V, ?_, lip, ?_⟩
  · intro x r h
    rcases (abs_le.mp h).2.eq_or_lt with e | lt
    · subst r
      have h₀ : -R ∈ Ico (-R) (-R + 2 * R) := left_mem_Ico.mpr (by linarith)
      have he := AddCircle.coe_add_period (2 * R) (-R)
      rw [edge] at he
      unfold V
      rw [he, AddCircle.liftIco_coe_apply h₀, seam]
    · exact AddCircle.liftIco_coe_apply ⟨(abs_le.mp h).1, edge.symm ▸ lt⟩
  intro x z y
  have hd : dist z y ≤ R := by
    rw [dist_eq_norm]
    have h := AddCircle.norm_le_half_period (2 * R) (x := z - y) (by positivity)
    rw [abs_of_pos (by positivity : 0 < 2 * R)] at h
    linarith
  have h := le_sin_mul (div_nonneg dist_nonneg hr.le) ((div_le_one hr).mpr hd)
  have h' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp h)
    (show 0 ≤ L + 4 * C * R by positivity)
  have sq := pow_le_pow_left₀ (abs_nonneg _) ((lip x z y).trans h') 2
  rw [sq_abs] at sq
  exact sq.trans_eq (by ring)

end Real
