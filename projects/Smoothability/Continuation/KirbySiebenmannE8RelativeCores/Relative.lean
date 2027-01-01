import Continuation.KirbySiebenmannE8RelativeCores.Cohomology
import Continuation.KirbySiebenmannE8PlumbingBoundary.Faces

/-! Supported lifts of middle cohomology relative to the actual compact exposed boundary. -/
noncomputable section
open Set TopologicalSpace CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson
namespace Smoothability.EightPlumbing
open Kummer TauCeti

local instance : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

abbrev plumbingBoundaryPair := TopPair.ofSubset (X := TopCat.of Plumbing) exposedFaces

/-- The identity map from the original boundary pair to the complement-supported core pair. -/
def boundaryToCore (i : Fin 8) : plumbingBoundaryPair ⟶ corePair i :=
  TopPair.ofSubsetMap (𝟙 _) fun x hx hc => by
    have h : x ∈ openTubeUnion := Opens.mem_iSup.mpr ⟨i, range_core_subset_tube i hc⟩
    exact hx h

/-- The lift of the i-th actual Thom image to integral cohomology relative to the whole boundary. -/
def relativeCoreClass (i : Fin 8) : plumbingBoundaryPair.singularCohomology Rℤ ℤ Rℤ 2 :=
  TopPair.singularCohomologyMap (boundaryToCore i) 2 (coreThomClass i)

theorem absolute_relativeCoreClass (i : Fin 8) :
    plumbingBoundaryPair.singularCohomologyπ Rℤ ℤ Rℤ 2 (relativeCoreClass i) = coreClass i := by
  have h := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
    (R := Rℤ) (k := ℤ) (M := Rℤ) (boundaryToCore i) 2) (coreThomClass i)
  change TopCat.singularCohomologyMap (𝟙 (TopCat.of Plumbing)) 2 (coreClass i) = _ at h
  rw [TopCat.singularCohomologyMap_id] at h
  exact h.symm

private def absoluteBasis : Module.Basis (Fin 8) ℤ (singularModuleCohomology ℤ 2 Plumbing) :=
  coreCohomologyBasis.map (integralSingularCohomologyModuleEquiv Plumbing 2)

private theorem absoluteBasis_apply (i : Fin 8) : absoluteBasis i = coreClass i := by
  change (integralSingularCohomologyModuleEquiv Plumbing 2) (coreCohomologyBasis i) = _
  rw [coreCohomologyBasis_apply, integralCoreClass, LinearEquiv.apply_symm_apply]

/-- All middle cohomology classes lift relative to the actual exposed boundary by taking
the same coefficients in the original supported core classes. -/
def liftRelativeCore : singularModuleCohomology ℤ 2 Plumbing →ₗ[ℤ]
    plumbingBoundaryPair.singularCohomology Rℤ ℤ Rℤ 2 :=
  (Finsupp.linearCombination ℤ relativeCoreClass).comp absoluteBasis.repr.toLinearMap

private theorem linearCombination_one {A T : Type*} [AddCommMonoid T] [Module ℤ T]
    (f : A → T) (i : A) : Finsupp.linearCombination ℤ f (Finsupp.single i 1) = f i :=
  (Finsupp.linearCombination_single ℤ (v := f) (1 : ℤ) i).trans (one_smul ℤ _)

theorem absolute_comp_liftRelativeCore :
    (plumbingBoundaryPair.singularCohomologyπ Rℤ ℤ Rℤ 2).hom.comp liftRelativeCore =
      LinearMap.id := by
  apply absoluteBasis.ext
  intro i
  change plumbingBoundaryPair.singularCohomologyπ Rℤ ℤ Rℤ 2
    ((Finsupp.linearCombination ℤ relativeCoreClass) (absoluteBasis.repr (absoluteBasis i))) =
      absoluteBasis i
  rw [Module.Basis.repr_self, linearCombination_one]
  exact (absolute_relativeCoreClass i).trans (absoluteBasis_apply i).symm

theorem boundary_middle_restriction_zero (a : singularModuleCohomology ℤ 2 Plumbing) :
    singularModuleCohomologyMap ℤ 2 (ContinuousMap.subtypeVal exposedFaces) a = 0 := by
  have ha := LinearMap.congr_fun absolute_comp_liftRelativeCore a
  change plumbingBoundaryPair.singularCohomologyπ Rℤ ℤ Rℤ 2 (liftRelativeCore a) = a at ha
  rw [← ha]
  exact relativeCohomology_absolute_restrict_zero ℤ plumbingBoundaryPair 2 (liftRelativeCore a)

end Smoothability.EightPlumbing
