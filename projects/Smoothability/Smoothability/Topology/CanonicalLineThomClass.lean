/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexCanonicalLine
public import Smoothability.Topology.ComplexAlternatingLine
public import Smoothability.Topology.ComplexLineSectionThom

/-! # The actual canonical Thom and Euler classes of a complex surface with volume form

A nowhere-zero holomorphic two-form trivializes the original alternating cotangent line.
The Thom class is constructed by pulling back positive complex winding. Its Euler image
vanishes. No identification with the tangent Wu or Stiefel--Whitney class is assumed here.
-/

public section
noncomputable section

open Bundle CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace Smoothability

variable (M : Type) [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) 1 M]
variable (η : ComplexTwoForm M) (hη : η.IsHolomorphic) (hη0 : ∀ x, η x ≠ 0)

local instance canonicalThomLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- The actual total space of the canonical line is globally trivialized by its volume form. -/
@[expose] def canonicalLineTotalHomeomorph :
    TotalSpace CanonicalLineModel (CanonicalLine M) ≃ₜ M × ℂ :=
  lineSectionTotalHomeomorph complexAlternatingLineEquiv η hη0 hη.continuous

/-- The trivialization keeps the original projection to the surface. -/
theorem canonicalLineTotalHomeomorph_fst
    (v : TotalSpace CanonicalLineModel (CanonicalLine M)) :
    (canonicalLineTotalHomeomorph M η hη hη0 v).1 = v.proj := rfl

/-- Its inverse is scalar multiplication of the original volume form. -/
theorem canonicalLineTotalHomeomorph_symm (x : M) (z : ℂ) :
    (canonicalLineTotalHomeomorph M η hη hη0).symm (x, z) =
      TotalSpace.mk' CanonicalLineModel x (z • η x) := rfl

/-- The underlying real canonical line has genuinely finite, two-dimensional model fibre. -/
instance canonicalLineModel_finiteDimensional : FiniteDimensional ℝ CanonicalLineModel :=
  (complexAlternatingLineEquiv.toLinearEquiv.restrictScalars ℝ).symm.finiteDimensional

/-- The canonical Thom class is the pullback of positive complex winding under the actual
volume-normalized coefficient map. Its degree is the rank of the original real bundle. -/
@[expose] def canonicalLineThomClass :
    (thomPair CanonicalLineModel (CanonicalLine M)).singularCohomology Rℤ ℤ Rℤ
      (Module.finrank ℝ CanonicalLineModel) := by
  simpa only [CanonicalLineModel, complexAlternatingLine_finrank_real] using
    complexLineSectionThomClass complexAlternatingLineEquiv η hη0 hη.continuous

/-- The constructed class is a genuine Thom class: it generates every original fibre pair. -/
theorem canonicalLineThomClass_isThom :
    IsThomClass CanonicalLineModel (CanonicalLine M) (canonicalLineThomClass M η hη hη0) := by
  apply isThomClass_iff.mpr
  constructor
  · infer_instance
  · intro x
    unfold canonicalLineThomClass
    generalize_proofs h
    have hdim : Module.finrank ℝ CanonicalLineModel = 2 :=
      complexAlternatingLine_finrank_real
    revert h
    rw [hdim]
    intro h hcast
    exact span_complexLineSectionThomClass_fiber
      complexAlternatingLineEquiv η hη0 hη.continuous x

/-- The Euler class of this actual integral Thom class vanishes. -/
theorem canonicalLineThomClass_euler_zero :
    eulerClass Rℤ ℤ Rℤ CanonicalLineModel (CanonicalLine M)
      (Module.finrank ℝ CanonicalLineModel) (canonicalLineThomClass M η hη hη0) = 0 := by
  erw [canonicalLine_eulerMap_eq_zero M η hη hη0]
  rfl

end Smoothability
