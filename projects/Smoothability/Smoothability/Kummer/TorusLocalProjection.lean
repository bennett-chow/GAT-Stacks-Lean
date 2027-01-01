/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusQuotient
public import Smoothability.Kummer.AntipodalNorm

/-! # Small complex quotient charts at the sixteen singular torus orbits -/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.Kummer

private theorem period_coe_injective_of_abs_lt_half {x y : ℝ}
    (hx : |x| < 1 / 2) (hy : |y| < 1 / 2) (h : (x : PeriodCircle) = (y : PeriodCircle)) :
    x = y := by
  have hx' : x ∈ Ico (-(1 / 2)) (-(1 / 2) + 1) := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hx
    exact ⟨hl.le, by linarith⟩
  have hy' : y ∈ Ico (-(1 / 2)) (-(1 / 2) + 1) := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hy
    exact ⟨hl.le, by linarith⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx' hy').mp h

/-- The original lattice projection is injective on the complex half-unit ball. -/
theorem torusProjection_injOn_ball :
    InjOn torusProjection (ball (0 : ℂ × ℂ) (1 / 2)) := by
  intro z hz w hw h
  have hz' : ‖z‖ < 1 / 2 := by simpa only [mem_ball, dist_zero_right] using hz
  have hw' : ‖w‖ < 1 / 2 := by simpa only [mem_ball, dist_zero_right] using hw
  have h1 := congrArg (fun x : Torus => x.1.1) h
  have h2 := congrArg (fun x : Torus => x.1.2) h
  have h3 := congrArg (fun x : Torus => x.2.1) h
  have h4 := congrArg (fun x : Torus => x.2.2) h
  apply Prod.ext <;> apply Complex.ext
  · exact period_coe_injective_of_abs_lt_half
      ((Complex.abs_re_le_norm z.1).trans_lt ((norm_fst_le z).trans_lt hz'))
      ((Complex.abs_re_le_norm w.1).trans_lt ((norm_fst_le w).trans_lt hw')) h1
  · exact period_coe_injective_of_abs_lt_half
      ((Complex.abs_im_le_norm z.1).trans_lt ((norm_fst_le z).trans_lt hz'))
      ((Complex.abs_im_le_norm w.1).trans_lt ((norm_fst_le w).trans_lt hw')) h2
  · exact period_coe_injective_of_abs_lt_half
      ((Complex.abs_re_le_norm z.2).trans_lt ((norm_snd_le z).trans_lt hz'))
      ((Complex.abs_re_le_norm w.2).trans_lt ((norm_snd_le w).trans_lt hw')) h3
  · exact period_coe_injective_of_abs_lt_half
      ((Complex.abs_im_le_norm z.2).trans_lt ((norm_snd_le z).trans_lt hz'))
      ((Complex.abs_im_le_norm w.2).trans_lt ((norm_snd_le w).trans_lt hw')) h4

/-- The actual local orbit map centered at the `i`th half-period point. -/
@[expose] def localTorusQuotientMap (i : TorusFixedIndex) :
    C(AntipodalQuotient, TorusQuotient) where
  toFun := Quotient.lift (fun z : ℂ × ℂ =>
    torusQuotientMk (torusFixedPoint i + torusProjection z)) (by
      intro z w h
      rcases (antipodal_orbitRel_iff z w).mp h with rfl | rfl
      · rfl
      · apply (torusQuotientMk_eq_iff _ _).mpr
        right
        simp only [map_neg, neg_add, torusFixedPoint_fixed])
  continuous_toFun :=
    (torusQuotientMk.continuous.comp
      (continuous_const.add continuous_torusProjection)).quotient_lift _

@[simp]
theorem localTorusQuotientMap_mk (i : TorusFixedIndex) (z : ℂ × ℂ) :
    localTorusQuotientMap i (Quotient.mk _ z) =
      torusQuotientMk (torusFixedPoint i + torusProjection z) := rfl

@[simp]
theorem localTorusQuotientMap_vertex (i : TorusFixedIndex) :
    localTorusQuotientMap i antipodalVertex = torusSingularPoint i := by
  change torusQuotientMk (torusFixedPoint i + torusProjection 0) = _
  simp only [map_zero, add_zero, torusSingularPoint]

theorem isOpenMap_localTorusQuotientMap (i : TorusFixedIndex) :
    IsOpenMap (localTorusQuotientMap i) := by
  apply isOpenMap_of_continuous_surjective_comp
    (p := Quotient.mk (MulAction.orbitRel ℤˣ (ℂ × ℂ)))
    continuous_quotient_mk' Quotient.mk_surjective
  exact (MulAction.isOpenQuotientMap_quotientMk (Γ := ℤˣ) (T := Torus)).isOpenMap.comp
    ((Homeomorph.addLeft (torusFixedPoint i)).isOpenMap.comp
      isLocalHomeomorph_torusProjection.isOpenMap)

end Smoothability.Kummer
