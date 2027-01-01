/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Signature
public import Smoothability.Topology.SignatureOrientation

/-! # Orientation-independent signature and topological chirality of the actual Kummer surface -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- Every actual orientation has signature minus sixteen or plus sixteen. -/
theorem surface_signature_eq_negSixteen_or_posSixteen
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u) :
    intersectionSignature u hu = -16 ∨ intersectionSignature u hu = 16 := by
  rcases fundamentalClass4_eq_or_eq_neg negativeExceptionalFundamentalClass u
    negativeExceptionalFundamentalClass_isFundamental hu with rfl | rfl
  · exact Or.inl surface_negativeExceptional_signature
  · right
    rw [intersectionSignature_neg negativeExceptionalFundamentalClass
      negativeExceptionalFundamentalClass_isFundamental, surface_negativeExceptional_signature]
    norm_num

/-- Absolute signature sixteen holds for every actual fundamental class. -/
theorem surface_abs_signature (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) : |intersectionSignature u hu| = 16 := by
  rcases surface_signature_eq_negSixteen_or_posSixteen u hu with h | h <;>
    rw [h] <;> norm_num

/-- The orientation-free invariant of the actual surface is sixteen. -/
theorem surface_absoluteIntersectionSignature : absoluteIntersectionSignature Surface = 16 := by
  rw [absoluteIntersectionSignature_eq negativeExceptionalFundamentalClass
    negativeExceptionalFundamentalClass_isFundamental, surface_negativeExceptional_signature]
  rfl

/-- The chosen negative-signature fundamental class is the unique one with that signature. -/
theorem surface_negativeFundamentalClass_unique (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) (hs : intersectionSignature u hu = -16) :
    u = negativeExceptionalFundamentalClass := by
  apply fundamentalClass_eq_of_signature_eq negativeExceptionalFundamentalClass u
    negativeExceptionalFundamentalClass_isFundamental hu
  · rw [surface_negativeExceptional_signature]
    norm_num
  · rw [hs, surface_negativeExceptional_signature]

/-- Every self-homeomorphism of the constructed Kummer surface preserves orientation.
This conclusion is independent of whole-lattice evenness and of the complex-orientation choice. -/
theorem surface_homeomorph_preserves_fundamentalClass (e : Surface ≃ₜ Surface)
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u) :
    integralSingularHomologyMap 4 (ContinuousMap.ofClass e) u = u := by
  apply homeomorph_preserves_fundamentalClass_of_signature_ne_zero e u hu
  rcases surface_signature_eq_negSixteen_or_posSixteen u hu with h | h <;>
    rw [h] <;> norm_num

end Smoothability.Kummer
