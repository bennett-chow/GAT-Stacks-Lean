/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Connected
public import TauCeti.Topology.Covering.Degree

/-! # The actual two-sheet covering of each attachment overlap -/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.Kummer

/-- The sign action preserves the actual radius bound and the removed origin. -/
@[expose] def smallPuncturedVectorSubMulAction : SubMulAction ℤˣ (ℂ × ℂ) where
  carrier := ball 0 (1 / 4) \ {0}
  smul_mem' g z hz := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simpa only [one_smul] using hz
    · simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul,
        mem_sdiff, mem_ball, dist_zero_right, norm_neg, mem_singleton_iff, neg_eq_zero] using hz

instance smallPuncturedVector_mulAction : MulAction ℤˣ SmallPuncturedVectorBall :=
  smallPuncturedVectorSubMulAction.mulAction

@[simp]
theorem smallPuncturedVector_smul_val (g : ℤˣ) (z : SmallPuncturedVectorBall) :
    (g • z).1 = g • z.1 := rfl

instance smallPuncturedVector_continuousConstSMul :
    ContinuousConstSMul ℤˣ SmallPuncturedVectorBall where
  continuous_const_smul g := (continuous_const_smul g).comp continuous_subtype_val |>.subtype_mk _

instance smallPuncturedVector_isCancelSMul : IsCancelSMul ℤˣ SmallPuncturedVectorBall := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro g z h
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · have hz : -z.1 = z.1 := by
      simpa only [smallPuncturedVector_smul_val, Units.smul_def, Units.val_neg,
        Units.val_one, neg_one_smul] using congrArg Subtype.val h
    have hz0 : z.1 = 0 := Prod.ext
      (CharZero.neg_eq_self_iff.mp (congrArg Prod.fst hz))
      (CharZero.neg_eq_self_iff.mp (congrArg Prod.snd hz))
    exact (z.property.2 hz0).elim

instance smallPuncturedVector_locallyCompactSpace : LocallyCompactSpace SmallPuncturedVectorBall :=
  (isOpen_ball.sdiff isClosed_singleton).locallyCompactSpace

/-- Openness is inherited from the actual finite-group orbit map. -/
theorem isOpenMap_smallPuncturedQuotientMap : IsOpenMap smallPuncturedQuotientMap := by
  have h : IsOpenMap (fun z : SmallPuncturedVectorBall =>
      (Quotient.mk (MulAction.orbitRel ℤˣ (ℂ × ℂ)) z.1)) :=
    (MulAction.isOpenQuotientMap_quotientMk (Γ := ℤˣ) (T := ℂ × ℂ)).isOpenMap.comp
    (isOpen_ball.sdiff isClosed_singleton).isOpenMap_subtype_val
  exact (h.subtype_mk (fun z => (smallPuncturedQuotientMap z).1.property)).subtype_mk
    (fun z => (smallPuncturedQuotientMap z).property)

/-- The fibers are precisely the actual sign orbits in the punctured vector ball. -/
theorem smallPuncturedQuotientMap_eq_iff_orbit (x y : SmallPuncturedVectorBall) :
    smallPuncturedQuotientMap x = smallPuncturedQuotientMap y ↔ x ∈ MulAction.orbit ℤˣ y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact (congrArg (fun q : singularModelRegular => q.1.1) h)
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Quotient.sound ⟨g, rfl⟩

/-- This original punctured chart map is a covering with deck group the two integer units. -/
theorem isQuotientCoveringMap_smallPuncturedQuotientMap :
    IsQuotientCoveringMap smallPuncturedQuotientMap ℤˣ :=
  (isOpenMap_smallPuncturedQuotientMap.isQuotientMap smallPuncturedQuotientMap.continuous
    smallPuncturedQuotientMap_surjective).isQuotientCoveringMap_of_properlyDiscontinuousSMul
      (fun {x y} => smallPuncturedQuotientMap_eq_iff_orbit x y)

/-- Each actual overlap point has exactly two lifts. -/
theorem smallPuncturedQuotientMap_degree (q : singularModelRegular) :
    Nat.card (smallPuncturedQuotientMap ⁻¹' {q}) = 2 := by
  obtain ⟨x, rfl⟩ := smallPuncturedQuotientMap_surjective q
  rw [Nat.card_congr
    (isQuotientCoveringMap_smallPuncturedQuotientMap.fiberEquivGroup ⟨x, rfl⟩)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_units_int]

end Smoothability.Kummer
