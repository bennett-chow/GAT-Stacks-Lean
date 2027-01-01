/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionCharts
public import Smoothability.Topology.RelativeWinding
public import TauCeti.Topology.Homotopy.HomotopyEquiv

/-! # The exceptional chart transition preserves the integral fibre Thom class

On the overlap `(s,t) ↦ (s t²,t⁻¹)`, the normalized fibre direction gains twice the base winding.
The base winding extends over `s = 0`, so its image under the relative connecting map is zero.
-/

public section
noncomputable section

open CategoryTheory Topology

namespace Smoothability.Kummer

local instance resolutionThomTransitionLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- The resolution chart relative to the complement of its zero fibre coordinate. -/
abbrev resolutionChartThomPair : TopPair :=
  TopPair.ofSubset (X := TopCat.of (ℂ × ℂ)) {z | z.1 ≠ 0}

/-- The original resolution overlap relative to its punctured fibres. -/
abbrev resolutionOverlapThomPair : TopPair :=
  TopPair.ofSubset (X := TopCat.of resolutionOverlap) {z | z.1.1 ≠ 0}

/-- The projection to the actual fibre coordinate in either full resolution chart. -/
@[expose] def resolutionChartFiberPairMap : resolutionChartThomPair ⟶ Pℂ :=
  TopPair.ofSubsetMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(ℂ × ℂ, ℂ))) fun _ h => h

/-- The original overlap inclusion into the first chart. -/
@[expose] def resolutionOverlapLeftPairMap :
    resolutionOverlapThomPair ⟶ resolutionChartThomPair :=
  TopPair.ofSubsetMap (B := {z : resolutionOverlap | z.1.1 ≠ 0})
    (B' := {z : ℂ × ℂ | z.1 ≠ 0})
    (TopCat.ofHom (ContinuousMap.subtypeVal (resolutionOverlap : Set (ℂ × ℂ)))) fun _ h => h

/-- The actual overlap transition into the second chart, including its square factor. -/
@[expose] def resolutionOverlapRightPairMap :
    resolutionOverlapThomPair ⟶ resolutionChartThomPair :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ((ContinuousMap.subtypeVal resolutionOverlap).comp
      (ContinuousMap.ofClass resolutionTransition)))
    fun z hz => mul_ne_zero hz (pow_ne_zero 2 z.property)

/-- The fibre pair projection computes on the original punctured coordinate. -/
@[simp]
theorem resolutionChartFiberPairMap_snd (z : resolutionChartThomPair.snd) :
    TopPair.Hom.snd resolutionChartFiberPairMap z = ⟨z.1.1, z.property⟩ :=
  Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ z)

/-- The first overlap pair map is the original inclusion on punctured coordinates. -/
@[simp]
theorem resolutionOverlapLeftPairMap_snd (z : resolutionOverlapThomPair.snd) :
    TopPair.Hom.snd resolutionOverlapLeftPairMap z = ⟨z.1.1, z.property⟩ :=
  Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ z)

/-- The second overlap pair map retains the actual transition on punctured coordinates. -/
@[simp]
theorem resolutionOverlapRightPairMap_snd (z : resolutionOverlapThomPair.snd) :
    TopPair.Hom.snd resolutionOverlapRightPairMap z =
      ⟨(z.1.1.1 * z.1.1.2 ^ 2, z.1.1.2⁻¹),
        mul_ne_zero z.property (pow_ne_zero 2 z.1.property)⟩ :=
  Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ z)

/-- The punctured overlap is the product of the original punctured fibre and base coordinates. -/
@[expose] def resolutionPuncturedOverlapHomeomorph :
    resolutionOverlapThomPair.snd ≃ₜ ({0}ᶜ : Set ℂ) × ({0}ᶜ : Set ℂ) where
  toFun z := (⟨z.1.1.1, z.property⟩, ⟨z.1.1.2, z.1.property⟩)
  invFun z := ⟨⟨(z.1, z.2), z.2.property⟩, z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

instance resolutionPuncturedOverlap_pathConnected :
    PathConnectedSpace resolutionOverlapThomPair.snd := by
  let : PathConnectedSpace ({0}ᶜ : Set ℂ) :=
    puncturedComplexCircleHomotopyEquiv.symm.pathConnectedSpace
  exact resolutionPuncturedOverlapHomeomorph.symm.toHomotopyEquiv.pathConnectedSpace

/-- The normalized base direction is defined on the whole overlap, including the zero fibre. -/
@[expose] def resolutionOverlapBaseDirection : C(resolutionOverlap, Circle) :=
  puncturedComplexCircleHomotopyEquiv.toFun.comp
    ⟨fun z => ⟨z.1.2, z.property⟩, by fun_prop⟩

/-- The transition multiplies fibre direction by the square of the extendible base direction. -/
theorem resolutionOverlap_fiberDirection :
    puncturedComplexCircleHomotopyEquiv.toFun.comp
        (TopPair.Hom.snd (resolutionOverlapRightPairMap ≫ resolutionChartFiberPairMap)).hom =
      (puncturedComplexCircleHomotopyEquiv.toFun.comp
        (TopPair.Hom.snd (resolutionOverlapLeftPairMap ≫ resolutionChartFiberPairMap)).hom) *
          (resolutionOverlapBaseDirection.comp resolutionOverlapThomPair.map.hom) ^ 2 := by
  ext z
  change (puncturedComplexCircleHomotopyEquiv
    (TopPair.Hom.snd resolutionChartFiberPairMap
      (TopPair.Hom.snd resolutionOverlapRightPairMap z)) : ℂ) =
    (puncturedComplexCircleHomotopyEquiv
      (TopPair.Hom.snd resolutionChartFiberPairMap
        (TopPair.Hom.snd resolutionOverlapLeftPairMap z)) : ℂ) *
      (puncturedComplexCircleHomotopyEquiv ⟨z.1.1.2, z.1.property⟩ : ℂ) ^ 2
  erw [resolutionOverlapRightPairMap_snd, resolutionOverlapLeftPairMap_snd,
    resolutionChartFiberPairMap_snd, resolutionChartFiberPairMap_snd]
  change (puncturedComplexCircleHomotopyEquiv
    ⟨z.1.1.1 * z.1.1.2 ^ 2, _⟩ : ℂ) =
      (puncturedComplexCircleHomotopyEquiv ⟨z.1.1.1, _⟩ : ℂ) *
        (puncturedComplexCircleHomotopyEquiv ⟨z.1.1.2, _⟩ : ℂ) ^ 2
  simp only [puncturedComplexCircleHomotopyEquiv_apply, norm_mul, norm_pow,
    mul_inv_rev, ← inv_pow, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- The actual integral local Thom classes agree across the original exceptional transition. -/
theorem resolutionChartThomClass_transition :
    TopPair.singularCohomologyMap resolutionOverlapLeftPairMap 2
        (TopPair.singularCohomologyMap resolutionChartFiberPairMap 2 complexLocalThomClass) =
      TopPair.singularCohomologyMap resolutionOverlapRightPairMap 2
        (TopPair.singularCohomologyMap resolutionChartFiberPairMap 2 complexLocalThomClass) := by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    ← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
  exact (complexLocalThomClass_pullback_eq_of_square resolutionOverlapThomPair _ _
    resolutionOverlapBaseDirection resolutionOverlap_fiberDirection).symm

end Smoothability.Kummer
