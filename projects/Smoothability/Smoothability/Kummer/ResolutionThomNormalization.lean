/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionCompactGenerator
public import Smoothability.Topology.IntegralRelativeIntersectionCup
public import Smoothability.Topology.IntegralRankOneEvaluation
public import Smoothability.Topology.CompactRelativeOrientation

/-! # Integral normalization of the relative Thom/base pairing

The actual compact Thom generator, original cap-product duality, and integral
Kronecker duality give a unit evaluation on an actual compact fundamental class.
This statement retains the orientation ambiguity explicitly.
-/

public section
noncomputable section

open CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson
open Set TopologicalSpace

namespace Smoothability.Kummer

local instance resolutionThomNormalizationLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

/-- The original integral base generator in the producer cohomology model. -/
@[expose] def resolutionIntegralBaseClass : integralSingularCohomology 2 Resolution :=
  (integralSingularCohomologyModuleEquiv Resolution 2).symm
    (resolutionBaseCohomologyEquiv projectiveLineCohomologyGenerator)

/-- Integral cohomology coordinates given by the original base projection. -/
@[expose] def resolutionIntegralBaseCoordinate :
    integralSingularCohomology 2 Resolution ≃ₗ[ℤ] ℤ :=
  (integralSingularCohomologyModuleEquiv Resolution 2).trans
    (resolutionBaseCohomologyEquiv.symm.trans projectiveLineCohomologyEquiv)

/-- The original base class is the normalized integral generator. -/
theorem resolutionIntegralBaseCoordinate_generator :
    resolutionIntegralBaseCoordinate resolutionIntegralBaseClass = 1 := by
  change projectiveLineCohomologyEquiv (resolutionBaseCohomologyEquiv.symm
    ((integralSingularCohomologyModuleEquiv Resolution 2)
      ((integralSingularCohomologyModuleEquiv Resolution 2).symm _))) = 1
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
    projectiveLineCohomologyEquiv_generator]

/-- The actual relative cup evaluation of the actual Thom and base classes. -/
@[expose] def resolutionThomEvaluation
    (c : integralRelativeHomology 4 (resolutionExceptionalSupport : Set Resolution)ᶜ) : ℤ :=
  relativeModuleEvaluation ℤ resolutionThomPair 4
    (relativeSingularCup ℤ resolutionThomPair 2 2 4 rfl resolutionThomClass
      (resolutionBaseCohomologyEquiv projectiveLineCohomologyGenerator))
    (integralRelativeHomologyModuleEquiv 4 (resolutionExceptionalSupport : Set Resolution)ᶜ c)

/-- The evaluation uses exactly the original cap-to-absolute operation. -/
theorem resolutionThomEvaluation_eq_cap
    (c : integralRelativeHomology 4 (resolutionExceptionalSupport : Set Resolution)ᶜ) :
    resolutionThomEvaluation c = capEvaluation 2 resolutionIntegralBaseClass
      (integralRelativeCohomologyCapToAbsolute
        (resolutionExceptionalSupport : Set Resolution)ᶜ 2 2 resolutionIntegralThomClass c) := by
  have h := integralRelativeCohomologyComparison_cup_cap
    (resolutionExceptionalSupport : Set Resolution)ᶜ 2 2
    resolutionIntegralThomClass resolutionIntegralBaseClass c
  erw [resolutionIntegralThomClass, LinearEquiv.apply_symm_apply,
    resolutionIntegralBaseClass, LinearEquiv.apply_symm_apply] at h
  exact h

/-- Compact-support duality normalizes the Thom/base evaluation to an integral unit,
while preserving actual local generators on every point of the exceptional support. -/
theorem exists_resolutionThomEvaluation_unit :
    ∃ c : integralRelativeHomology 4 (resolutionExceptionalSupport : Set Resolution)ᶜ,
      (∀ (x : Resolution) (hx : x ∈ resolutionExceptionalSupport),
        Function.Bijective (fun z : ℤ => z • TopOrientation.pointRestriction 4
          resolutionExceptionalSupport x hx c)) ∧
      (resolutionThomEvaluation c = 1 ∨ resolutionThomEvaluation c = -1) := by
  have hex := TopOrientation.exists_compact_fundamental_family (E := Model4) (X := Resolution)
  have hdim : Module.finrank ℝ Model4 = 4 := by simp [Model4]
  rw [hdim] at hex
  obtain ⟨c, hc, hp⟩ := hex
  obtain ⟨D, ⟨hD, hbij⟩, _⟩ :=
    exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_chartedSpace
      (E := Model4) 2 2 (by simp [Model4]) c hc hp
  let e := LinearEquiv.ofBijective D hbij
  let f := e.symm.trans resolutionCompactCohomologyEquiv
  have hf : f (D resolutionCompactThomClass) = 1 := by
    change resolutionCompactCohomologyEquiv (e.symm (e resolutionCompactThomClass)) = 1
    rw [e.symm_apply_apply, resolutionCompactCohomologyEquiv_thom]
  have heval := integralEvaluation_generators Resolution resolutionIntegralBaseCoordinate f
    resolutionIntegralBaseClass (D resolutionCompactThomClass)
    resolutionIntegralBaseCoordinate_generator hf
  refine ⟨c resolutionExceptionalSupport, ?_, ?_⟩
  · intro x hx
    have hr := hc ({x} : Compacts Resolution) resolutionExceptionalSupport
      (show ({x} : Compacts Resolution) ≤ resolutionExceptionalSupport from
        singleton_subset_iff.mpr hx)
    change TopOrientation.pointRestriction 4 resolutionExceptionalSupport x hx
      (c resolutionExceptionalSupport) = c {x} at hr
    rw [hr]
    exact hp x
  · rw [resolutionThomEvaluation_eq_cap]
    rw [← hD resolutionExceptionalSupport resolutionIntegralThomClass]
    exact heval

/-- Reversing the actual relative orientation reverses the numerical Thom evaluation. -/
theorem resolutionThomEvaluation_neg
    (c : integralRelativeHomology 4 (resolutionExceptionalSupport : Set Resolution)ᶜ) :
    resolutionThomEvaluation (-c) = -resolutionThomEvaluation c := by
  unfold resolutionThomEvaluation
  erw [map_neg, map_neg]

/-- The actual exceptional support is connected through its original projective-line retraction. -/
instance resolutionExceptionalSupport_simplyConnected :
    SimplyConnectedSpace (resolutionExceptionalSupport : Set Resolution) := by
  let : SimplyConnectedSpace ExceptionalFibre :=
    resolutionExceptionalHomotopyEquiv.symm.simplyConnectedSpace
  exact inferInstanceAs (SimplyConnectedSpace ExceptionalFibre)

/-- Actual relative fundamental classes on this support differ by sign. -/
theorem resolutionRelativeFundamentalClass_eq_or_neg
    (a b : integralRelativeHomology 4 (resolutionExceptionalSupport : Set Resolution)ᶜ)
    (ha : ∀ (x : Resolution) (hx : x ∈ resolutionExceptionalSupport),
      Function.Bijective (fun z : ℤ => z • TopOrientation.pointRestriction 4
        resolutionExceptionalSupport x hx a))
    (hb : ∀ (x : Resolution) (hx : x ∈ resolutionExceptionalSupport),
      Function.Bijective (fun z : ℤ => z • TopOrientation.pointRestriction 4
        resolutionExceptionalSupport x hx b)) : b = a ∨ b = -a := by
  let : LocallyCompactSpace Resolution := ChartedSpace.locallyCompactSpace Model4 Resolution
  apply TopOrientation.compactRelativeClass_eq_or_neg (E := Model4) (X := Resolution) 4
    (by simp [Model4]) resolutionExceptionalSupport resolutionExceptionalSupport.isCompact a b
  · intro x hx
    exact ha x hx
  · intro x hx
    exact hb x hx

/-- Every actual relative fundamental class on the exceptional support gives a unit evaluation.
The statement applies to inherited classes, without choosing their orientation in advance. -/
theorem resolutionThomEvaluation_unit
    (c : integralRelativeHomology 4 (resolutionExceptionalSupport : Set Resolution)ᶜ)
    (hc : ∀ (x : Resolution) (hx : x ∈ resolutionExceptionalSupport),
      Function.Bijective (fun z : ℤ => z • TopOrientation.pointRestriction 4
        resolutionExceptionalSupport x hx c)) :
    resolutionThomEvaluation c = 1 ∨ resolutionThomEvaluation c = -1 := by
  obtain ⟨a, ha, heval⟩ := exists_resolutionThomEvaluation_unit
  rcases resolutionRelativeFundamentalClass_eq_or_neg a c ha hc with h | h
  · rw [h]
    exact heval
  · rw [h, resolutionThomEvaluation_neg]
    rcases heval with he | he
    · exact Or.inr (by rw [he])
    · exact Or.inl (by rw [he]; norm_num)

/-- There is an actual relative fundamental class with Thom/base evaluation exactly one. -/
theorem exists_resolutionThomEvaluation_one :
    ∃ c : integralRelativeHomology 4 (resolutionExceptionalSupport : Set Resolution)ᶜ,
      (∀ (x : Resolution) (hx : x ∈ resolutionExceptionalSupport),
        Function.Bijective (fun z : ℤ => z • TopOrientation.pointRestriction 4
          resolutionExceptionalSupport x hx c)) ∧ resolutionThomEvaluation c = 1 := by
  obtain ⟨c, hc, h | h⟩ := exists_resolutionThomEvaluation_unit
  · exact ⟨c, hc, h⟩
  · refine ⟨-c, ?_, ?_⟩
    · intro x hx
      simpa only [Function.comp_def, map_neg, zsmul_neg] using neg_bijective.comp (hc x hx)
    · rw [resolutionThomEvaluation_neg, h]
      norm_num

end Smoothability.Kummer
