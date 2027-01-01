/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionThomClass

/-! # The integral Thom class restricts to a generator on every original fibre -/

public section
noncomputable section

open CategoryTheory

namespace Smoothability.Kummer

local instance resolutionThomFibersLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)

/-- The original fibre inclusion at a specified affine base coordinate. -/
@[expose] def resolutionChartFiberInclusion (t : ℂ) : Pℂ ⟶ resolutionChartThomPair :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨fun s => (s, t), by fun_prop⟩) fun _ h => h

/-- The original chart fibre projection is the identity on the specified fibre. -/
theorem resolutionChartFiberInclusion_comp (t : ℂ) :
    resolutionChartFiberInclusion t ≫ resolutionChartFiberPairMap = 𝟙 Pℂ := by
  apply TopPair.hom_ext_of_fst
  ext s
  change TopPair.Hom.fst resolutionChartFiberPairMap
    (TopPair.Hom.fst (resolutionChartFiberInclusion t) s) = s
  erw [resolutionChartFiberPairMap, TopPair.ofSubsetMap_fst_apply,
    resolutionChartFiberInclusion, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The original fibre in the first resolution chart, as a map of local pairs. -/
@[expose] def resolutionLeftFiberPairMap (t : ℂ) : Pℂ ⟶ resolutionThomPair :=
  resolutionChartFiberInclusion t ≫ resolutionLeftThomPairMap

/-- The original fibre in the second resolution chart, as a map of local pairs. -/
@[expose] def resolutionRightFiberPairMap (t : ℂ) : Pℂ ⟶ resolutionThomPair :=
  resolutionChartFiberInclusion t ≫ resolutionRightThomPairMap

/-- The fibre map in the first chart is literally the original inclusion `s ↦ [s,t]`. -/
theorem resolutionLeftFiberPairMap_fst (t s : ℂ) :
    TopPair.Hom.fst (resolutionLeftFiberPairMap t) s =
      OpenGluing.left resolutionTransition (s, t) := by
  change TopPair.Hom.fst resolutionLeftThomPairMap
    (TopPair.Hom.fst (resolutionChartFiberInclusion t) s) = _
  erw [resolutionLeftThomPairMap, TopPair.ofSubsetMap_fst_apply,
    resolutionChartFiberInclusion, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The fibre map in the second chart is literally the original inclusion `s ↦ [s,t]`. -/
theorem resolutionRightFiberPairMap_fst (t s : ℂ) :
    TopPair.Hom.fst (resolutionRightFiberPairMap t) s =
      OpenGluing.right resolutionTransition (s, t) := by
  change TopPair.Hom.fst resolutionRightThomPairMap
    (TopPair.Hom.fst (resolutionChartFiberInclusion t) s) = _
  erw [resolutionRightThomPairMap, TopPair.ofSubsetMap_fst_apply,
    resolutionChartFiberInclusion, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The global integral Thom class restricts to positive winding on every first-chart fibre. -/
theorem resolutionThomClass_left_fiber (t : ℂ) :
    TopPair.singularCohomologyMap (resolutionLeftFiberPairMap t) 2 resolutionThomClass =
      complexLocalThomClass := by
  erw [resolutionLeftFiberPairMap, TopPair.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply, resolutionThomClass_left,
    ← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    resolutionChartFiberInclusion_comp, TopPair.singularCohomologyMap_id,
    ConcreteCategory.id_apply]

/-- The global integral Thom class restricts to positive winding on every second-chart fibre. -/
theorem resolutionThomClass_right_fiber (t : ℂ) :
    TopPair.singularCohomologyMap (resolutionRightFiberPairMap t) 2 resolutionThomClass =
      complexLocalThomClass := by
  erw [resolutionRightFiberPairMap, TopPair.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply, resolutionThomClass_right,
    ← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    resolutionChartFiberInclusion_comp, TopPair.singularCohomologyMap_id,
    ConcreteCategory.id_apply]

/-- On every first-chart fibre, the global Thom class generates the actual local cohomology. -/
theorem span_resolutionThomClass_left_fiber (t : ℂ) :
    Submodule.span ℤ {(TopPair.singularCohomologyMap
      (resolutionLeftFiberPairMap t) 2 resolutionThomClass)} = ⊤ := by
  rw [resolutionThomClass_left_fiber]
  exact span_complexLocalThomClass

/-- On every second-chart fibre, the global Thom class generates the actual local cohomology. -/
theorem span_resolutionThomClass_right_fiber (t : ℂ) :
    Submodule.span ℤ {(TopPair.singularCohomologyMap
      (resolutionRightFiberPairMap t) 2 resolutionThomClass)} = ⊤ := by
  rw [resolutionThomClass_right_fiber]
  exact span_complexLocalThomClass

end Smoothability.Kummer
