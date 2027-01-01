import Continuation.KirbySiebenmannE8Intersection.Supported

/-! Diagonal restriction of the native supported class on the whole plumbed topological space. -/
noncomputable section
open CategoryTheory Set
namespace Smoothability.EightPlumbing
open Kummer

local instance diagonalModuleCatLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

private theorem π_natural {P Q : TopPair} (f : P ⟶ Q) (a : Q.singularCohomology Rℤ ℤ Rℤ 2) :
    TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 (Q.singularCohomologyπ Rℤ ℤ Rℤ 2 a) =
      P.singularCohomologyπ Rℤ ℤ Rℤ 2 (TopPair.singularCohomologyMap f 2 a) :=
  ConcreteCategory.congr_hom (P.singularCohomologyπ_naturality
    (R := Rℤ) (k := ℤ) (M := Rℤ) f 2) a

theorem coreClass_restrict_tube (i : Fin 8) :
    singularModuleCohomologyMap ℤ 2 (tube i) (coreClass i) =
      singularModuleCohomologyMap ℤ 2 (ContinuousMap.subtypeVal (openDiskBundle : Set Resolution))
        resolutionThomAbsoluteClass := by
  have h := π_natural (tubePair i) (coreThomClass i)
  rw [coreThomClass_restrict] at h
  refine h.trans ?_
  exact (π_natural (TopPair.excisionMap (openDiskBundle : Set Resolution) resolutionThomComplement)
    resolutionThomClass).symm

private theorem zeroInOpenDisk (p : ProjectiveLine) : resolutionZeroSection p ∈ openDiskBundle := by
  have he : resolutionMap (resolutionZeroSection p) = coneVertex :=
    (exceptionalProjectiveLineHomeomorph.symm p).property
  change ‖(resolutionMap (resolutionZeroSection p)).val‖ < 1
  rw [he]
  change ‖(0 : ℂ × ℂ × ℂ)‖ < 1
  simp

private def zeroInTube : C(ProjectiveLine, openDiskBundle) :=
  ⟨fun p => ⟨resolutionZeroSection p, zeroInOpenDisk p⟩,
    resolutionZeroSection.continuous.subtype_mk zeroInOpenDisk⟩

/-- Pullback along the actual embedded i-th sphere in the full quotient, including sign. -/
theorem coreClass_pullback_self (i : Fin 8) :
    singularModuleCohomologyMap ℤ 2 (core i) (coreClass i) =
      (-2 : ℤ) • projectiveLineCohomologyGenerator := by
  let inc := ContinuousMap.subtypeVal (openDiskBundle : Set Resolution)
  have hc : (tube i).comp zeroInTube = core i := by ext p; rfl
  have hz : inc.comp zeroInTube = resolutionZeroSection := by ext p; rfl
  have h := congrArg (singularModuleCohomologyMap ℤ 2 zeroInTube) (coreClass_restrict_tube i)
  change ((singularModuleCohomologyMap ℤ 2 zeroInTube).comp
    (singularModuleCohomologyMap ℤ 2 (tube i))) (coreClass i) =
      ((singularModuleCohomologyMap ℤ 2 zeroInTube).comp
        (singularModuleCohomologyMap ℤ 2 inc)) resolutionThomAbsoluteClass at h
  rw [← singularModuleCohomologyMap_comp, ← singularModuleCohomologyMap_comp, hc, hz] at h
  exact h.trans resolutionEulerClass_eq

end Smoothability.EightPlumbing
