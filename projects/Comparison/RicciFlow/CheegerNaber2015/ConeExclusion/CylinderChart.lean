/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LevelStability

/-! Transfer of a perturbed coordinate level from a cylinder chart to the ambient space. -/

noncomputable section

open Set Metric Function
open scoped NNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A cylinder covering the original level, with small transverse C¹ error, exhibits
the original level as a copy of the link. The parametrization needs to be injective
and continuous only on the compact cylinder. -/
def levelHomeomorphOfCylinder {f : M → E} {ψ : E × Z → M} {c t : E} {r η : ℝ} {K : ℝ≥0}
    (hr : 0 ≤ r) (hroom : dist t c + η ≤ r) (hK : K < 1)
    (hψ : ContinuousOn ψ (closedBall c r ×ˢ univ)) (hi : InjOn ψ (closedBall c r ×ˢ univ))
    (hc : f ⁻¹' {t} ⊆ ψ '' (closedBall c r ×ˢ univ)) (hf : Continuous f)
    (hsmall : ∀ z x, x ∈ closedBall c r → ‖f (ψ (x, z)) - x‖ ≤ η)
    (hd : ∀ z x, x ∈ closedBall c r → DifferentiableAt ℝ (fun a => f (ψ (a, z))) x)
    (hder : ∀ z x, x ∈ closedBall c r →
      ‖fderiv ℝ (fun a => f (ψ (a, z))) x - ContinuousLinearMap.id ℝ E‖₊ ≤ K) :
    (f ⁻¹' {t}) ≃ₜ Z := by
  let D := closedBall c r ×ˢ (univ : Set Z)
  let A := cylinderLevel (f ∘ ψ) c r t
  let e : A ≃ₜ Z :=
    cylinderLevelHomeomorphOfFDeriv hr hroom hK (hf.comp_continuousOn hψ) hsmall hd hder
  letI : CompactSpace A := e.symm.surjective.compactSpace e.symm.continuous
  let push : A → (f ⁻¹' {t}) := fun a => ⟨ψ a.val, a.property.2⟩
  have inj : Injective push := fun a b h =>
    Subtype.ext (hi a.property.1 b.property.1 (congrArg Subtype.val h))
  have surj : Surjective push := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, he⟩ := hc hx
    refine ⟨⟨a, ha, ?_⟩, Subtype.ext he⟩
    change f (ψ a) = t
    rwa [he]
  have hsub : A ⊆ D := inter_subset_left
  have hp : Continuous push :=
    (continuousOn_iff_continuous_domRestrict.mp (hψ.mono hsub)).subtype_mk _
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective push ⟨inj, surj⟩)
    hp).symm.trans e

end DifferentialGeometry
