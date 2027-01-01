import Continuation.KirbySiebenmannE8Plumbing.Crossing
import Smoothability.Kummer.ResolutionThomFibers
import Smoothability.Topology.RelativeCohomologyExcision

/-! The positive original integral Thom evaluation on an adjacent geometric core. -/
noncomputable section
open Set Metric CategoryTheory
namespace Smoothability.EightPlumbing
open Kummer TauCeti

local instance localIndexModuleCatLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ
local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)

abbrev transverseSource := TopPair.interPair (X := TopCat.of ℂ)
  (ball 0 1) ({0}ᶜ : Set ℂ)

private abbrev diskExcision : transverseSource ⟶ Pℂ :=
  TopPair.excisionMap _ _

private instance : IsIso (TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ)
    diskExcision 2) :=
  isIso_relativeCohomologyMap_excision Rℤ Rℤ (X := TopCat.of ℂ) (U := ball 0 1) (K := {0})
    isOpen_ball isClosed_singleton
    (singleton_subset_iff.mpr (mem_ball_self zero_lt_one)) 2

/-- The positive integer coordinate on the open transverse disk at its origin.
Its excision map is the standard inclusion into the complex plane with its positive winding. -/
def transverseCoordinate : transverseSource.singularCohomology Rℤ ℤ Rℤ 2 ≃ₗ[ℤ] ℤ :=
  (asIso (TopPair.singularCohomologyMap diskExcision 2)).toLinearEquiv.symm.trans
    complexLocalCohomologyEquiv

/-- The actual transverse disk in the original normal bundle of a core at port j. -/
def transversePair (j : Fin 8) : transverseSource ⟶ resolutionThomPair :=
  diskExcision ≫ resolutionLeftFiberPairMap (baseCoord j 0)

/-- The origin of the open complex coordinate disk. -/
def openOrigin : OpenDisk := ⟨0, mem_ball_self zero_lt_one⟩

/-- The transverse disk is literally the other core in the quotient, with the
chosen complex parametrization and both sides using the same port centers. -/
theorem transversePair_on_adjacent_core {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j)
    (v : OpenDisk) :
    (openWindow j (openOrigin, v)).val = TopPair.Hom.fst (transversePair j) v ∧
      block i (openWindow j (openOrigin, v)) =
        core j (projectiveLineLeft (baseCoord i v)) := by
  constructor
  · change OpenGluing.left resolutionTransition ((v : ℂ), baseCoord j 0) =
      TopPair.Hom.fst (resolutionLeftFiberPairMap (baseCoord j 0)) (v : ℂ)
    exact (resolutionLeftFiberPairMap_fst _ _).symm
  · change crossing i j (openOrigin, v) = _
    rw [crossing_swap ha]
    apply congrArg (block j)
    apply Subtype.ext
    exact (resolutionZeroSection_left _).symm

private theorem transversePair_pullback (j : Fin 8) :
    TopPair.singularCohomologyMap (transversePair j) 2 resolutionThomClass =
      TopPair.singularCohomologyMap diskExcision 2 complexLocalThomClass := by
  calc
    _ = (TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ) diskExcision 2)
        (TopPair.singularCohomologyMap (resolutionLeftFiberPairMap (baseCoord j 0)) 2
          resolutionThomClass) := by
      simp only [transversePair, TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    _ = _ := congrArg (TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ) diskExcision 2)
      (resolutionThomClass_left_fiber (baseCoord j 0))

/-- The original integral normal Thom class has coordinate +1 on the actual transverse
disk at each edge. Its identification with the adjacent oriented core is pointwise above. -/
theorem transversePair_thom_coordinate (j : Fin 8) :
    transverseCoordinate (TopPair.singularCohomologyMap (transversePair j) 2
      resolutionThomClass) = 1 := by
  refine (congrArg transverseCoordinate (transversePair_pullback j)).trans ?_
  let e := (asIso (TopPair.singularCohomologyMap
    (R := Rℤ) (k := ℤ) (M := Rℤ) diskExcision 2)).toLinearEquiv
  change complexLocalCohomologyEquiv (e.symm (e complexLocalThomClass)) = 1
  rw [e.symm_apply_apply, complexLocalCohomologyEquiv_thom]

end Smoothability.EightPlumbing
