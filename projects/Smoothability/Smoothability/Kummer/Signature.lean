/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalSignCoherence
public import Smoothability.Kummer.SignatureReduction

/-! # The actual Kummer surface has an integral intersection form of signature minus sixteen -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- Choose the actual global orientation whose original exceptional squares are negative. -/
@[expose] def negativeExceptionalFundamentalClass : integralSingularHomology 4 Surface :=
  Classical.choose exists_fundamentalClass_exceptional_squares_negative

theorem negativeExceptionalFundamentalClass_isFundamental :
    IsFundamentalClass4 negativeExceptionalFundamentalClass :=
  (Classical.choose_spec exists_fundamentalClass_exceptional_squares_negative).1

theorem negativeExceptionalFundamentalClass_square (i : TorusFixedIndex) :
    singularModuleIntersection ℤ
      (integralSingularHomologyModuleEquiv 4 Surface negativeExceptionalFundamentalClass)
      (exceptionalIntegralClass i) (exceptionalIntegralClass i) = -2 :=
  (Classical.choose_spec exists_fundamentalClass_exceptional_squares_negative).2 i

/-- Each original local pairing has the geometrically normalized negative value. -/
theorem exceptionalRelativePairing_generator_square_negative (i : TorusFixedIndex) :
    relativeIntersectionForm ℚ resolutionLocalPair
      (exceptionalRelativeClass ℚ
        (integralHomologyRationalMap Surface 4 negativeExceptionalFundamentalClass) i)
      resolutionBallRationalGenerator resolutionBallRationalGenerator = -(1 / 2 : ℚ) := by
  have h := exceptionalRationalClass_self_localization
    (integralHomologyRationalMap Surface 4 negativeExceptionalFundamentalClass) i
  rw [exceptionalRationalClass_intersection, negativeExceptionalFundamentalClass_square] at h
  norm_num at h
  linarith

/-- The normalized rational base class is a nonzero generator
of the actual local rank-one space. -/
theorem resolutionBallRationalGenerator_ne_zero : resolutionBallRationalGenerator ≠ 0 := by
  have h := exceptionalRelativePairing_generator_square_negative ((0, 0), (0, 0))
  intro hz
  rw [hz] at h
  have h0 : relativeIntersectionForm ℚ resolutionLocalPair
      (exceptionalRelativeClass ℚ
        (integralHomologyRationalMap Surface 4 negativeExceptionalFundamentalClass)
          ((0, 0), (0, 0))) 0 0 = 0 := map_zero _
  have he : (0 : ℚ) = -(1 / 2 : ℚ) := h0.symm.trans h
  norm_num at he

theorem resolutionBallRationalGenerator_spans
    (x : singularModuleCohomology ℚ 2 resolutionBall) :
    ∃ c : ℚ, c • resolutionBallRationalGenerator = x :=
  (finrank_eq_one_iff_of_nonzero' resolutionBallRationalGenerator
    resolutionBallRationalGenerator_ne_zero).mp resolutionBall_rationalCohomologyTwo_finrank x

/-- Every actual local exceptional direction is nonpositive for this single global orientation. -/
theorem exceptionalRelativePairing_nonpos (i : TorusFixedIndex)
    (x : singularModuleCohomology ℚ 2 resolutionBall) :
    relativeIntersectionForm ℚ resolutionLocalPair
      (exceptionalRelativeClass ℚ
        (integralHomologyRationalMap Surface 4 negativeExceptionalFundamentalClass) i) x x ≤ 0 := by
  obtain ⟨c, rfl⟩ := resolutionBallRationalGenerator_spans x
  have he {V : Type} [AddCommGroup V] [Module ℚ V]
      (B : LinearMap.BilinForm ℚ V) (v : V) : B (c • v) (c • v) = c * c * B v v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  erw [he, exceptionalRelativePairing_generator_square_negative]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) (by norm_num)

/-- The original resolution block is nonpositive, using its actual component restriction maps. -/
theorem resolutionRelativePairing_nonpos
    (x : singularModuleCohomology ℚ 2 ResolutionPieces) :
    resolutionRelativePairing
      (integralHomologyRationalMap Surface 4 negativeExceptionalFundamentalClass) x x ≤ 0 := by
  rw [resolutionRelativePairing_components]
  exact Finset.sum_nonpos fun i _ => exceptionalRelativePairing_nonpos i _

theorem resolutionRelativePairing_sigPos_zero :
    sigPos (resolutionRelativePairing
      (integralHomologyRationalMap Surface 4
        negativeExceptionalFundamentalClass)).toQuadraticMap = 0 :=
  (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mp resolutionRelativePairing_nonpos

/-- The actual integral intersection lattice has three positive and nineteen negative directions. -/
theorem surface_negativeExceptional_inertia :
    (intersectionLattice negativeExceptionalFundamentalClass
      negativeExceptionalFundamentalClass_isFundamental).sigPos = 3 ∧
    (intersectionLattice negativeExceptionalFundamentalClass
      negativeExceptionalFundamentalClass_isFundamental).sigNeg = 19 := by
  have hp := (surface_inertia_eq_resolution_inertia negativeExceptionalFundamentalClass
    negativeExceptionalFundamentalClass_isFundamental).1
  rw [resolutionRelativePairing_sigPos_zero, add_zero] at hp
  have hr := integralH2_finrank_eq_inertia_sum negativeExceptionalFundamentalClass
    negativeExceptionalFundamentalClass_isFundamental
  rw [surface_integralH2_finrank_twentyTwo, hp] at hr
  exact ⟨hp, by omega⟩

/-- Signature minus sixteen is proved for the actual integral intersection form on the
constructed compact simply connected smooth Kummer surface. Whole-lattice evenness is separate. -/
theorem surface_negativeExceptional_signature :
    intersectionSignature negativeExceptionalFundamentalClass
      negativeExceptionalFundamentalClass_isFundamental = -16 := by
  change ((intersectionLattice negativeExceptionalFundamentalClass
    negativeExceptionalFundamentalClass_isFundamental).sigPos : ℤ) -
      (intersectionLattice negativeExceptionalFundamentalClass
        negativeExceptionalFundamentalClass_isFundamental).sigNeg = -16
  rw [surface_negativeExceptional_inertia.1, surface_negativeExceptional_inertia.2]
  norm_num

end Smoothability.Kummer
