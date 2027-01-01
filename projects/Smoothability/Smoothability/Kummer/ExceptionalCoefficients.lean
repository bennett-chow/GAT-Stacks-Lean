/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalPairing
public import Smoothability.Topology.RelativeSigmaCoefficients

/-! # The exceptional rational classes are images of the original integer classes -/

public section
noncomputable section

open DifferentialGeometry.Topology

namespace Smoothability.Kummer

/-- The actual disjoint-union relative class commutes with integer coefficient change. -/
theorem resolutionSigmaRelativeClass_integerCast (k : Type) [CommRing k]
    (u : singularModuleHomology ℤ 4 Surface) :
    relativeHomologyIntegerCast k
        (TopPair.sigma (fun _ : TorusFixedIndex => resolutionLocalPair)) 4
        (resolutionSigmaRelativeClass ℤ u) =
      resolutionSigmaRelativeClass k (singularHomologyIntegerCast k Surface 4 u) := by
  unfold resolutionSigmaRelativeClass
  rw [relativeHomologyIntegerCast_naturality,
    OpenGluing.rightRelativeClass_integerCast]

/-- Each actual exceptional component retains the same class under coefficient change. -/
theorem exceptionalRelativeClass_integerCast (k : Type) [CommRing k]
    (u : singularModuleHomology ℤ 4 Surface) (i : TorusFixedIndex) :
    relativeHomologyIntegerCast k resolutionLocalPair 4 (exceptionalRelativeClass ℤ u i) =
      exceptionalRelativeClass k (singularHomologyIntegerCast k Surface 4 u) i := by
  unfold exceptionalRelativeClass
  rw [← relativeModuleHomologySigmaProjection_integerCast k 4
    (fun _ : TorusFixedIndex => resolutionLocalPair) (resolutionSigmaRelativeClass ℤ u) i,
    resolutionSigmaRelativeClass_integerCast]

/-- The exact rational class in each exceptional pairing is the image of the original
integer class whose local generators were established separately. -/
theorem exceptionalRelativeClass_rational (u : integralSingularHomology 4 Surface)
    (i : TorusFixedIndex) :
    relativeHomologyIntegerCast ℚ resolutionLocalPair 4
        (exceptionalRelativeClass ℤ (integralSingularHomologyModuleEquiv 4 Surface u) i) =
      exceptionalRelativeClass ℚ (integralHomologyRationalMap Surface 4 u) i :=
  exceptionalRelativeClass_integerCast ℚ (integralSingularHomologyModuleEquiv 4 Surface u) i

end Smoothability.Kummer
