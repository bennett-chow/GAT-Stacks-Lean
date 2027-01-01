/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SphereCohomologyUniqueness
public import Smoothability.Topology.GlobalSpinThomNormalization

/-! # The original Spin obstruction is the coefficient of the original Thom square

The finite-cover Thom cup theorem supplies an actual degree-two coefficient.
On every original sphere pullback, cup injectivity and the sphere normalization
identify its vanishing with that of the pulled-back Spin obstruction. Original
degree-two sphere cohomology has a unique nonzero element, so the pulled-back
classes agree. Actual sphere detection then identifies the original classes.
The proof never infers equality of global classes from a global vanishing criterion.
-/

public section
noncomputable section

open Bundle CategoryTheory Set TauCeti TopologicalSpace
open scoped Bundle

namespace Smoothability

/-- The pullback retains each original additive group. -/
local instance coefficientPullbackAddCommGroupFamily {B X : Type} (E : B → Type)
    [∀ x, AddCommGroup (E x)] (f : X → B) :
    ∀ x, AddCommGroup ((f *ᵖ E) x) := fun x => inferInstanceAs (AddCommGroup (E (f x)))

/-- The pullback retains each original real module. -/
local instance coefficientPullbackModuleFamily {B X : Type} (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] (f : X → B) :
    ∀ x, Module ℝ ((f *ᵖ E) x) := fun x => inferInstanceAs (Module ℝ (E (f x)))

namespace OrientedMetricBundleChart

variable (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace A B] [T2Space B] [CompactSpace B]
  [SimplyConnectedSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}
  {ι : Type} (U : ι → Opens B) (hU : ⋃ i, (U i : Set B) = univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)

local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- The actual transition Spin obstruction is the original degree-two coefficient
of the canonical rank-four Thom square. All coefficients and sphere pullbacks
are constructed internally; no characteristic-class comparison is assumed. -/
theorem relativeSqTwoFour_modTwoThomClass_eq_cup_manifoldSpinTransitionObstruction
    (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) =
      relativeSingularCup (ZMod 2) (thomPair F E) 4 2 6 rfl
        (hF ▸ modTwoThomClass F E)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) 2
          (manifoldSpinTransitionObstruction A U 4 (transitionCochain U e he)
            (transitionCochain_isCocycle U e he) hU)) := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  dsimp only
  let O : singularModuleCohomology (ZMod 2) 2 B :=
    manifoldSpinTransitionObstruction A U 4 (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) hU
  let Φ : singularModuleCohomology (ZMod 2) 2 B →
      (thomPair F E).singularCohomology R₂ (ZMod 2) R₂ 6 := fun a =>
    relativeSingularCup (ZMod 2) (thomPair F E) 4 2 6 rfl
      (hF ▸ modTwoThomClass F E)
      (TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) 2 a)
  change relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) = Φ O
  have hΦ : Function.Bijective Φ :=
    relativeSingularCup_isThomClass_rankFour_bijective_of_compactSpace F E hF
      (modTwoThomClass F E) (isThomClass_modTwoThomClass F E) 2 (by decide)
  obtain ⟨a, ha⟩ := hΦ.surjective
    (relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E))
  have haO : a = O := by
    apply singularCohomologyTwo_eq_of_sphere_pullback a O
    intro f
    apply (singularCohomologyTwo_sphere_eq_iff_eq_zero_iff
      (singularModuleCohomologyMap (ZMod 2) 2 f a)
      (singularModuleCohomologyMap (ZMod 2) 2 f O)).mpr
    let Φf : singularModuleCohomology (ZMod 2) 2 Sphere2 →
        (thomPair F ((⇑f) *ᵖ E)).singularCohomology R₂ (ZMod 2) R₂ 6 := fun b =>
      relativeSingularCup (ZMod 2) (thomPair F ((⇑f) *ᵖ E)) 4 2 6 rfl
        (hF ▸ modTwoThomClass F ((⇑f) *ᵖ E))
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨π F ((⇑f) *ᵖ E),
            FiberBundle.continuous_proj F ((⇑f) *ᵖ E)⟩) 2 b)
    have hinj : Function.Injective Φf :=
      (relativeSingularCup_isThomClass_rankFour_bijective_of_compactSpace
        F ((⇑f) *ᵖ E) hF (modTwoThomClass F ((⇑f) *ᵖ E))
        (isThomClass_modTwoThomClass F ((⇑f) *ᵖ E)) 2 (by decide)).injective
    have hz : Φf 0 = 0 := by
      dsimp only [Φf]
      rw [map_zero]
      exact (relativeSingularCup (ZMod 2) (thomPair F ((⇑f) *ᵖ E)) 4 2 6 rfl
        (hF ▸ modTwoThomClass F ((⇑f) *ᵖ E))).map_zero
    have hfnat : Φf (singularModuleCohomologyMap (ZMod 2) 2 f a) =
        relativeSqTwoFour (thomPair F ((⇑f) *ᵖ E))
          (hF ▸ modTwoThomClass F ((⇑f) *ᵖ E)) :=
      (relativeSingularCup_modTwoThomClass_pullback_four F E hF f 2 a).symm.trans
        ((congrArg
          (TopPair.singularCohomologyMap (R := R₂) (k := ZMod 2) (M := R₂)
            (pullbackThomPairMap F E f) 6) ha).trans
          (relativeSqTwoFour_modTwoThomClass_pullback F E hF f))
    have hzeroIff : singularModuleCohomologyMap (ZMod 2) 2 f a = 0 ↔
        relativeSqTwoFour (thomPair F ((⇑f) *ᵖ E))
          (hF ▸ modTwoThomClass F ((⇑f) *ᵖ E)) = 0 := by
      constructor
      · intro h
        exact hfnat.symm.trans ((congrArg Φf h).trans hz)
      · intro h
        exact hinj (hfnat.trans (h.trans hz.symm))
    have hsphere :=
      relativeSqTwoFour_modTwoThomClass_eq_zero_iff_sphereSpinObstruction_eq_zero
        (fun i => Opens.comap f (U i)) (opens_preimage_isCover f U hU)
        (fun i => (e i).pullback f) (fun i _ hx => he i hx) hF
    rw [manifoldSpinTransitionObstruction_chartPullback A U hU e he
      (EuclideanSpace ℝ (Fin 2)) f] at hsphere
    exact hzeroIff.trans hsphere
  exact ha.symm.trans (congrArg Φ haO)

end OrientedMetricBundleChart
end Smoothability
