/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.FiniteThomCup
public import Smoothability.Topology.ModTwoThomClass
public import Smoothability.Topology.SphereCohomologyDetection
public import Smoothability.Topology.RelativeModTwoSquareFour

/-! # Actual sphere detection of original rank-four Thom squares

This only transports the original projection cup and canonical Thom class along
the original pullback pair map. The finite degree-two cup theorem and actual
sphere cohomology detection then give a nonzero sphere representative. No Spin
comparison or universal characteristic-class theory is assumed here.
-/

public section
noncomputable section
open Bundle CategoryTheory TauCeti
open scoped Bundle

namespace Smoothability

local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private theorem pairCohomologyMap_cast {P Q : TopPair.{0}} (f : P ⟶ Q)
    (n m : ℕ) (h : n = m) (u : Q.singularCohomology R₂ (ZMod 2) R₂ n) :
    TopPair.singularCohomologyMap (R := R₂) (k := ZMod 2) (M := R₂) f m (h ▸ u) =
      h ▸ TopPair.singularCohomologyMap f n u := by
  subst m
  rfl

section Projection

variable {B : Type} [TopologicalSpace B] (F : Type) [TopologicalSpace F]
  (E : B → Type) [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {B' : Type} [TopologicalSpace B']

/-- The original pullback Thom pair map retains the actual bundle projection. -/
theorem pullbackThomPairMap_comp_projection (f : C(B', B)) :
    TopPair.Hom.fst (pullbackThomPairMap F E f) ≫
        TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩ =
      TopCat.ofHom ⟨π F ((⇑f) *ᵖ E),
        FiberBundle.continuous_proj F ((⇑f) *ᵖ E)⟩ ≫ TopCat.ofHom f := by
  apply TopCat.ext
  intro p
  exact (congrArg (π F E) (pullbackThomPairMap_fst_apply F E f p)).trans rfl

end Projection

variable {B : Type} [TopologicalSpace B]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {B' : Type} [TopologicalSpace B']

variable [CompactSpace B] [CompactSpace B']

/-- Canonical Thom classes retain their explicit rank-four degree under pullback. -/
theorem modTwoThomClass_pullback_four (hF : Module.finrank ℝ F = 4) (f : C(B', B)) :
    TopPair.singularCohomologyMap (pullbackThomPairMap F E f) 4
      (hF ▸ modTwoThomClass F E) = hF ▸ modTwoThomClass F ((⇑f) *ᵖ E) :=
  (pairCohomologyMap_cast (pullbackThomPairMap F E f) _ _ hF _).trans
    (congrArg (fun c => hF ▸ c) (modTwoThomClass_pullback F E f))

/-- Pulling back original canonical projection cup is original projection cup
with the actual base pullback class. -/
theorem relativeSingularCup_modTwoThomClass_pullback_four
    (hF : Module.finrank ℝ F = 4) (f : C(B', B)) (q : ℕ)
    (a : singularModuleCohomology (ZMod 2) q B) :
    TopPair.singularCohomologyMap (pullbackThomPairMap F E f) (4 + q)
      (relativeSingularCup (ZMod 2) (thomPair F E) 4 q (4 + q) rfl
        (hF ▸ modTwoThomClass F E)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) q a)) =
      relativeSingularCup (ZMod 2) (thomPair F ((⇑f) *ᵖ E)) 4 q (4 + q) rfl
        (hF ▸ modTwoThomClass F ((⇑f) *ᵖ E))
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨π F ((⇑f) *ᵖ E),
            FiberBundle.continuous_proj F ((⇑f) *ᵖ E)⟩) q
          (singularModuleCohomologyMap (ZMod 2) q f a)) := by
  have hm := (TopCat.singularCohomologyMap_comp (R := R₂) (k := ZMod 2) (M := R₂)
    (TopPair.Hom.fst (pullbackThomPairMap F E f))
    (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) q).symm.trans
      ((congrArg
        (fun p : TopCat.of (TotalSpace F ((⇑f) *ᵖ E)) ⟶ TopCat.of B =>
          TopCat.singularCohomologyMap (R := R₂) (k := ZMod 2) (M := R₂) p q)
        (pullbackThomPairMap_comp_projection F E f)).trans
          (TopCat.singularCohomologyMap_comp (R := R₂) (k := ZMod 2) (M := R₂)
            (TopCat.ofHom ⟨π F ((⇑f) *ᵖ E),
              FiberBundle.continuous_proj F ((⇑f) *ᵖ E)⟩) (TopCat.ofHom f) q))
  have hb := ConcreteCategory.congr_hom hm a
  have hc := relativeSingularCup_naturality (ZMod 2) (thomPair F ((⇑f) *ᵖ E))
    (pullbackThomPairMap F E f) 4 q (4 + q) rfl (hF ▸ modTwoThomClass F E)
    (TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) q a)
  exact hc.symm.trans (congrArg₂
    (fun c b => relativeSingularCup (ZMod 2) (thomPair F ((⇑f) *ᵖ E))
      4 q (4 + q) rfl c b)
    (modTwoThomClass_pullback_four F E hF f) hb)

/-- The original degree-six square of the canonical Thom class is natural under
the original pullback bundle map. -/
theorem relativeSqTwoFour_modTwoThomClass_pullback
    (hF : Module.finrank ℝ F = 4) (f : C(B', B)) :
    TopPair.singularCohomologyMap (pullbackThomPairMap F E f) 6
      (relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E)) =
      relativeSqTwoFour (thomPair F ((⇑f) *ᵖ E))
        (hF ▸ modTwoThomClass F ((⇑f) *ᵖ E)) :=
  (relativeSqTwoFour_natural (thomPair F ((⇑f) *ᵖ E)) (pullbackThomPairMap F E f)
    (hF ▸ modTwoThomClass F E)).symm.trans
      (congrArg (relativeSqTwoFour (thomPair F ((⇑f) *ᵖ E)))
        (modTwoThomClass_pullback_four F E hF f))

/-- A nonzero canonical Thom square over a simply-connected compact base is
nonzero on an actual sphere pullback of the original rank-four bundle. -/
theorem exists_sphere_pullback_thom_square_ne_zero [SimplyConnectedSpace B]
    (hF : Module.finrank ℝ F = 4)
    (hSq : relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) ≠ 0) :
    ∃ f : C(SphereTwo, B),
      relativeSqTwoFour (thomPair F ((⇑f) *ᵖ E))
        (hF ▸ modTwoThomClass F ((⇑f) *ᵖ E)) ≠ 0 := by
  let Φ : singularModuleCohomology (ZMod 2) 2 B →
      (thomPair F E).singularCohomology R₂ (ZMod 2) R₂ 6 := fun a =>
    relativeSingularCup (ZMod 2) (thomPair F E) 4 2 6 rfl
      (hF ▸ modTwoThomClass F E)
      (TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) 2 a)
  have hΦ := relativeSingularCup_isThomClass_rankFour_bijective_of_compactSpace F E hF
    (modTwoThomClass F E) (isThomClass_modTwoThomClass F E) 2 (by decide)
  obtain ⟨a, ha⟩ := hΦ.surjective
    (relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E))
  have hzero : Φ 0 = 0 := by
    dsimp only [Φ]
    rw [map_zero]
    exact (relativeSingularCup (ZMod 2) (thomPair F E) 4 2 6 rfl
      (hF ▸ modTwoThomClass F E)).map_zero
  have ha0 : a ≠ 0 := fun h => hSq (ha.symm.trans ((congrArg Φ h).trans hzero))
  obtain ⟨f, hf⟩ := exists_sphere_pullback_ne_zero a ha0
  refine ⟨f, fun h => ?_⟩
  have hinj := (relativeSingularCup_isThomClass_rankFour_bijective_of_compactSpace
    F ((⇑f) *ᵖ E) hF (modTwoThomClass F ((⇑f) *ᵖ E))
    (isThomClass_modTwoThomClass F ((⇑f) *ᵖ E)) 2 (by decide)).injective
  have hz : relativeSingularCup (ZMod 2) (thomPair F ((⇑f) *ᵖ E)) 4 2 6 rfl
      (hF ▸ modTwoThomClass F ((⇑f) *ᵖ E))
      (TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨π F ((⇑f) *ᵖ E),
          FiberBundle.continuous_proj F ((⇑f) *ᵖ E)⟩) 2 0) = 0 := by
    rw [map_zero]
    exact (relativeSingularCup (ZMod 2) (thomPair F ((⇑f) *ᵖ E)) 4 2 6 rfl
      (hF ▸ modTwoThomClass F ((⇑f) *ᵖ E))).map_zero
  have he := (relativeSingularCup_modTwoThomClass_pullback_four F E hF f 2 a).symm.trans
    ((congrArg
      (TopPair.singularCohomologyMap (R := R₂) (k := ZMod 2) (M := R₂)
        (pullbackThomPairMap F E f) 6) ha).trans
      (relativeSqTwoFour_modTwoThomClass_pullback F E hF f))
  exact hf (hinj (he.trans (h.trans hz.symm)))

/-- Actual sphere restrictions detect vanishing of the original canonical Thom square. -/
theorem relativeSqTwoFour_modTwoThomClass_eq_zero_iff_sphere_pullback
    [SimplyConnectedSpace B] (hF : Module.finrank ℝ F = 4) :
    relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) = 0 ↔
      ∀ f : C(SphereTwo, B), relativeSqTwoFour (thomPair F ((⇑f) *ᵖ E))
        (hF ▸ modTwoThomClass F ((⇑f) *ᵖ E)) = 0 := by
  constructor
  · intro h f
    have hn := relativeSqTwoFour_modTwoThomClass_pullback F E hF f
    have hz : TopPair.singularCohomologyMap (pullbackThomPairMap F E f) 6
        (relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E)) = 0 := by
      rw [h, map_zero]
    exact hn.symm.trans hz
  · intro h
    by_contra hn
    obtain ⟨f, hf⟩ := exists_sphere_pullback_thom_square_ne_zero F E hF hn
    exact hf (h f)

end Smoothability
