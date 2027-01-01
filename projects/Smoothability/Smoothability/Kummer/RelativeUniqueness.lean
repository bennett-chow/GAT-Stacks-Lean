/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.RelativeOrientation
public import Smoothability.Topology.RelativeLocalUniqueness
public import Smoothability.Topology.ModuleHomologySigma

/-! # A single core local value determines the actual regular-piece top class -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- The original bounded resolution has no singular homology above dimension two. -/
theorem resolutionBall_moduleHomology_subsingleton_of_two_lt (k : Type) [CommRing k]
    {n : ℕ} (hn : 2 < n) : Subsingleton (singularModuleHomology k n resolutionBall) := by
  let : Subsingleton (singularModuleHomology k n ProjectiveLine) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_lt
        (A := ModuleCat.{0} k) (ModuleCat.of k k) (n := 1) hn)
  exact (resolutionBallProjectiveHomotopyEquiv.singularHomologyIso
    (ModuleCat.of k k) n).toLinearEquiv.injective.subsingleton

/-- Finite additivity retains the actual higher homology vanishing on all sixteen pieces. -/
theorem resolutionPieces_moduleHomology_subsingleton_of_two_lt (k : Type) [CommRing k]
    {n : ℕ} (hn : 2 < n) : Subsingleton (singularModuleHomology k n ResolutionPieces) := by
  let := resolutionBall_moduleHomology_subsingleton_of_two_lt k hn
  exact singularModuleHomologySigma_subsingleton k n (fun _ : TorusFixedIndex => resolutionBall)

/-- Every regular relative four-class comes from an actual global four-class. -/
theorem regularRelative_global_surjective (k : Type) [CommRing k] :
    Function.Surjective
      ((OpenGluing.relativeToRight kummerGluing).singularHomologyπ (ModuleCat.of k k) 4) := by
  let : Subsingleton (singularModuleHomology k 3
      (OpenGluing.relativeToRight kummerGluing).snd) :=
    resolutionPieces_moduleHomology_subsingleton_of_two_lt k (by omega)
  exact singularHomologyπ_surjective_of_subsingleton k _ 4 3 rfl

/-- A core local value detects every actual integer relative top class on the regular piece.
This proves the uniqueness needed to calibrate the sign of a relative orientation. -/
theorem regularRelative_local_injective (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) (x : FreeTorusQuotient) (hx : x ∉ freeAttachmentOpen) :
    Function.Injective (TopPair.singularHomologyMap
      (OpenGluing.leftRelativeLocalMap x hx) (ModuleCat.of ℤ ℤ) 4) := by
  let := OpenGluing.leftExcisionMap_isIso kummerGluing ℤ 4
  exact relativeLocalPairMap_homology_injective ℤ (OpenGluing.leftExcisionMap kummerGluing)
    (OpenGluing.isOpenEmbedding_left kummerGluing) x
    (by rintro ⟨a, ha⟩; exact hx (ha ▸ a.property))
    (OpenGluing.left_not_mem_range_right kummerGluing x hx) 4
    (regularRelative_global_surjective ℤ)
    (singularModuleHomology_local_bijective u hu (OpenGluing.left kummerGluing x)).injective

end Smoothability.Kummer
