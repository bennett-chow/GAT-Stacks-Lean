/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionFibres

/-! # The resolution identifies the complements of the exceptional fibre and vertex -/

public section
noncomputable section

open Set Topology Filter

namespace Smoothability.Kummer

/-- Off the cone vertex, at least one of the two base-square coordinates is nonzero. -/
theorem cone_nonzero_coordinate (z : QuadricCone) (hz : z ≠ coneVertex) :
    z.1.1 ≠ 0 ∨ z.1.2.2 ≠ 0 := by
  by_cases hx : z.1.1 = 0
  · right
    intro hw
    have hy : z.1.2.1 = 0 := by
      apply eq_zero_of_pow_eq_zero
      simpa only [hx, zero_mul] using z.property.symm
    apply hz
    apply Subtype.ext
    exact Prod.ext hx (Prod.ext hy hw)
  · exact Or.inl hx

/-- The actual punctured quadratic cone. -/
abbrev RegularCone := {z : QuadricCone // z ≠ coneVertex}

/-- The complement of the actual exceptional fibre of the resolution map. -/
abbrev ResolutionOffExceptional := {x : Resolution // resolutionMap x ≠ coneVertex}

/-- Restriction of the original resolution map to the two complements. -/
@[expose] def resolutionRegularMap : C(ResolutionOffExceptional, RegularCone) where
  toFun x := ⟨resolutionMap x.1, x.property⟩
  continuous_toFun := by fun_prop

theorem resolutionRegularMap_bijective : Function.Bijective resolutionRegularMap := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact resolutionMap_injective_away_vertex x.property (congrArg Subtype.val h)
  · intro z
    obtain ⟨x, hx⟩ := resolutionMap_surjective z.1
    exact ⟨⟨x, hx ▸ z.property⟩, Subtype.ext hx⟩

/-- The actual resolution map is a homeomorphism away from its exceptional fibre.
Continuity of the inverse is proved from the rational coordinates on the two
open loci `X ≠ 0` and `Z ≠ 0`; bijectivity alone is not used as a substitute. -/
@[expose] def resolutionRegularHomeomorph : ResolutionOffExceptional ≃ₜ RegularCone := by
  let e := Equiv.ofBijective resolutionRegularMap resolutionRegularMap_bijective
  refine
    { toEquiv := e
      continuous_toFun := resolutionRegularMap.continuous
      continuous_invFun := ?_ }
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro q
  have hc : Continuous (fun z : RegularCone => z.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have he (z : RegularCone) : resolutionMap (e.symm z).1 = z.1 :=
    congrArg Subtype.val (e.apply_symm_apply z)
  rcases cone_nonzero_coordinate q.1 q.property with hx | hz
  · have hne : ∀ᶠ z : RegularCone in 𝓝 q, z.1.1.1 ≠ 0 :=
      (isOpen_ne.preimage hc.fst).mem_nhds hx
    have hp : ContinuousAt (fun z : RegularCone =>
        (z.1.1.1, z.1.1.2.1 / z.1.1.1)) q :=
      hc.fst.continuousAt.prodMk (hc.snd.fst.continuousAt.div hc.fst.continuousAt hx)
    have hl := (OpenGluing.left resolutionTransition).continuous.continuousAt.comp hp
    apply hl.congr_of_eventuallyEq
    filter_upwards [hne] with z hz
    apply resolutionMap_injective_away_vertex (e.symm z).property
    exact (he z).trans ((resolutionMap_left _).trans (resolutionMapLeft_reconstruct z.1 hz)).symm
  · have hne : ∀ᶠ z : RegularCone in 𝓝 q, z.1.1.2.2 ≠ 0 :=
      (isOpen_ne.preimage hc.snd.snd).mem_nhds hz
    have hp : ContinuousAt (fun z : RegularCone =>
        (z.1.1.2.2, z.1.1.2.1 / z.1.1.2.2)) q :=
      hc.snd.snd.continuousAt.prodMk
        (hc.snd.fst.continuousAt.div hc.snd.snd.continuousAt hz)
    have hr := (OpenGluing.right resolutionTransition).continuous.continuousAt.comp hp
    apply hr.congr_of_eventuallyEq
    filter_upwards [hne] with z hz
    apply resolutionMap_injective_away_vertex (e.symm z).property
    exact (he z).trans ((resolutionMap_right _).trans (resolutionMapRight_reconstruct z.1 hz)).symm

@[simp]
theorem resolutionRegularHomeomorph_apply (x : ResolutionOffExceptional) :
    resolutionRegularHomeomorph x = resolutionRegularMap x := rfl

end Smoothability.Kummer
