/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionThomNormalization
public import Smoothability.Kummer.ResolutionBallThomClass
public import Smoothability.Kummer.ExceptionalOrientation
public import Smoothability.Topology.RelativeOrientationTransport

/-! # Integral Thom normalization for the original sixteen inherited classes -/

public section
noncomputable section

open CategoryTheory Topology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

local instance exceptionalThomNormalizationLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- The bounded-pair map is the original open inclusion on ambient spaces. -/
theorem resolutionBallThomPairInclusion_fst :
    TopPair.Hom.fst resolutionBallThomPairInclusion =
      TopCat.ofHom (ContinuousMap.subtypeVal (resolutionBall : Set Resolution)) :=
  TopPair.ofSubsetMap_fst _ _

/-- Push the original bounded relative class to the full exceptional support. -/
@[expose] def resolutionBallFullRelativeClass
    (c : relativeModuleHomology ℤ resolutionLocalPair 4) :
    integralRelativeHomology 4 (resolutionExceptionalSupport : Set Resolution)ᶜ :=
  (integralRelativeHomologyModuleEquiv 4 (resolutionExceptionalSupport : Set Resolution)ᶜ).symm
    (TopPair.singularHomologyMap resolutionBallThomPairInclusion Rℤ 4 c)

/-- The coefficient image is exactly the actual inclusion-induced relative homology class. -/
theorem resolutionBallFullRelativeClass_image
    (c : relativeModuleHomology ℤ resolutionLocalPair 4) :
    integralRelativeHomologyModuleEquiv 4 (resolutionExceptionalSupport : Set Resolution)ᶜ
      (resolutionBallFullRelativeClass c) =
        TopPair.singularHomologyMap resolutionBallThomPairInclusion Rℤ 4 c :=
  LinearEquiv.apply_symm_apply _ _

/-- Pushing the bounded class preserves every original local-generator condition. -/
theorem resolutionBallFullRelativeClass_local_generator
    (c : relativeModuleHomology ℤ resolutionLocalPair 4)
    (hc : ∀ (x : resolutionBall) (hx : x ∉ resolutionBallRegular),
      Function.Bijective (fun z : ℤ => z • TopPair.singularHomologyMap
        (relativeLocalPairMap resolutionLocalPair x
          (by rintro ⟨a, ha⟩; exact hx (ha ▸ a.property))) Rℤ 4 c))
    (x : Resolution) (hx : x ∈ resolutionExceptionalSupport) :
    Function.Bijective (fun z : ℤ => z • TopOrientation.pointRestriction 4
      resolutionExceptionalSupport x hx (resolutionBallFullRelativeClass c)) := by
  apply integralRelative_localGenerator_of_module 4 resolutionExceptionalSupport x hx
  rw [resolutionBallFullRelativeClass_image]
  let y := exceptionalBallInclusion ⟨x, hx⟩
  have hy : y ∉ resolutionBallRegular := fun h => h hx
  have hy' : y ∉ Set.range resolutionLocalPair.map := by
    rintro ⟨a, ha⟩
    exact hy (ha ▸ a.property)
  have hf : IsOpenEmbedding (TopPair.Hom.fst resolutionBallThomPairInclusion) := by
    rw [resolutionBallThomPairInclusion_fst]
    exact resolutionBall.isOpen.isOpenEmbedding_subtypeVal
  have he : TopPair.Hom.fst resolutionBallThomPairInclusion y = x := by
    rw [resolutionBallThomPairInclusion_fst]
    rfl
  have hx' : x ∉ Set.range resolutionThomPair.map :=
    point_not_mem_range_complement resolutionExceptionalSupport x hx
  let : T1Space resolutionThomPair.fst := inferInstanceAs (T1Space Resolution)
  exact relativeIntegerLocalGenerator_pushforward_at resolutionBallThomPairInclusion
    hf y x he hy' hx' 4 c (hc y hy)

/-- Pulling back the original full base class gives the original bounded base class. -/
theorem resolutionBallCohomologyGenerator_pullback :
    TopCat.singularCohomologyMap
      (R := Rℤ) (k := ℤ) (M := Rℤ) (TopPair.Hom.fst resolutionBallThomPairInclusion) 2
      (resolutionBaseCohomologyEquiv projectiveLineCohomologyGenerator) =
        resolutionBallCohomologyGenerator := by
  rw [resolutionBallThomPairInclusion_fst, resolutionBaseCohomologyEquiv_apply]
  change singularModuleCohomologyMap ℤ 2
    (ContinuousMap.subtypeVal (resolutionBall : Set Resolution))
    (singularModuleCohomologyMap ℤ 2 resolutionBase projectiveLineCohomologyGenerator) = _
  rw [← LinearMap.comp_apply, ← singularModuleCohomologyMap_comp]
  exact (resolutionBallBaseCohomologyEquiv_apply projectiveLineCohomologyGenerator).symm

/-- The integral Thom/base evaluation on the original bounded pair. -/
@[expose] def resolutionBallThomEvaluation
    (c : relativeModuleHomology ℤ resolutionLocalPair 4) : ℤ :=
  relativeModuleEvaluation ℤ resolutionLocalPair 4
    (relativeSingularCup ℤ resolutionLocalPair 2 2 4 rfl
      resolutionBallThomClass resolutionBallCohomologyGenerator) c

/-- The numerical evaluation is unchanged under the original inclusion of the bounded pair. -/
theorem resolutionBallThomEvaluation_full
    (c : relativeModuleHomology ℤ resolutionLocalPair 4) :
    resolutionBallThomEvaluation c =
      resolutionThomEvaluation (resolutionBallFullRelativeClass c) := by
  unfold resolutionBallThomEvaluation resolutionThomEvaluation
  erw [resolutionBallFullRelativeClass_image, ← relativeModuleEvaluation_natural
    ℤ resolutionLocalPair resolutionBallThomPairInclusion 4,
    ← relativeSingularCup_naturality ℤ resolutionLocalPair resolutionBallThomPairInclusion,
    resolutionBallCohomologyGenerator_pullback]
  rfl

/-- Each actual inherited component class has integral Thom/base evaluation one or minus one. -/
theorem exceptionalThomEvaluation_unit
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u)
    (i : TorusFixedIndex) :
    resolutionBallThomEvaluation
      (exceptionalRelativeClass ℤ (integralSingularHomologyModuleEquiv 4 Surface u) i) = 1 ∨
    resolutionBallThomEvaluation
      (exceptionalRelativeClass ℤ (integralSingularHomologyModuleEquiv 4 Surface u) i) = -1 := by
  rw [resolutionBallThomEvaluation_full]
  apply resolutionThomEvaluation_unit
  apply resolutionBallFullRelativeClass_local_generator
  exact exceptionalRelativeClass_integer_local_generator u hu i

end Smoothability.Kummer
