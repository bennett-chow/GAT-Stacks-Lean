/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.RelativePairing
public import Smoothability.Topology.OpenGluingIntegerCoefficients

/-! # The actual Kummer relative classes inherit the original integral orientation -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- The original integral fundamental class restricted to the actual regular piece. -/
@[expose] def regularIntegralRelativeClass (u : integralSingularHomology 4 Surface) :
    relativeModuleHomology ℤ (OpenGluing.leftRelativePair freeAttachmentOpen) 4 :=
  OpenGluing.leftRelativeClass kummerGluing ℤ 4 (integralSingularHomologyModuleEquiv 4 Surface u)

/-- The original integral fundamental class restricted to the original resolution pieces. -/
@[expose] def resolutionIntegralRelativeClass (u : integralSingularHomology 4 Surface) :
    relativeModuleHomology ℤ (OpenGluing.rightRelativePair piecesAttachmentOpen) 4 :=
  OpenGluing.rightRelativeClass kummerGluing ℤ 4 (integralSingularHomologyModuleEquiv 4 Surface u)

/-- The rational class used in the regular pairing is the original integral class's image. -/
theorem regularIntegralRelativeClass_rational (u : integralSingularHomology 4 Surface) :
    relativeHomologyIntegerCast ℚ (OpenGluing.leftRelativePair freeAttachmentOpen) 4
      (regularIntegralRelativeClass u) =
      OpenGluing.leftRelativeClass kummerGluing ℚ 4 (integralHomologyRationalMap Surface 4 u) :=
  OpenGluing.leftRelativeClass_integerCast kummerGluing ℚ 4
    (integralSingularHomologyModuleEquiv 4 Surface u)

/-- The rational resolution pairing uses the same restricted integral orientation class. -/
theorem resolutionIntegralRelativeClass_rational (u : integralSingularHomology 4 Surface) :
    relativeHomologyIntegerCast ℚ (OpenGluing.rightRelativePair piecesAttachmentOpen) 4
      (resolutionIntegralRelativeClass u) =
      OpenGluing.rightRelativeClass kummerGluing ℚ 4 (integralHomologyRationalMap Surface 4 u) :=
  OpenGluing.rightRelativeClass_integerCast kummerGluing ℚ 4
    (integralSingularHomologyModuleEquiv 4 Surface u)

/-- At each core point, the actual regular relative class is an integral local generator. -/
theorem regularIntegralRelativeClass_local_generator
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u)
    (x : FreeTorusQuotient) (hx : x ∉ freeAttachmentOpen) :
    Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap (OpenGluing.leftRelativeLocalMap x hx) (ModuleCat.of ℤ ℤ) 4
        (regularIntegralRelativeClass u)) :=
  OpenGluing.leftRelativeClass_local_generator kummerGluing u hu x hx

/-- At each resolution core point, the relative class is the original integral local generator. -/
theorem resolutionIntegralRelativeClass_local_generator
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u)
    (y : ResolutionPieces) (hy : y ∉ piecesAttachmentOpen) :
    Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap (OpenGluing.rightRelativeLocalMap y hy) (ModuleCat.of ℤ ℤ) 4
        (resolutionIntegralRelativeClass u)) :=
  OpenGluing.rightRelativeClass_local_generator kummerGluing u hu y hy

end Smoothability.Kummer
