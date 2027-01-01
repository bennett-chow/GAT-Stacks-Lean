/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalRationalClasses

/-! # Numerical evaluation of the original sixteen exceptional pairings -/

public section
noncomputable section

open CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- The resolution block uses the original component restriction maps. -/
theorem resolutionRelativePairing_components (u : singularModuleHomology ℚ 4 Surface)
    (a b : singularModuleCohomology ℚ 2 ResolutionPieces) :
    resolutionRelativePairing u a b =
      ∑ i, relativeIntersectionForm ℚ resolutionLocalPair (exceptionalRelativeClass ℚ u i)
        (singularModuleCohomologyMap ℚ 2
          (ContinuousMap.sigmaMk (X := fun _ : TorusFixedIndex => resolutionBall) i) a)
        (singularModuleCohomologyMap ℚ 2
          (ContinuousMap.sigmaMk (X := fun _ : TorusFixedIndex => resolutionBall) i) b) := by
  rw [resolutionRelativePairing_sigma]
  exact relativeIntersectionForm_sigma ℚ (fun _ : TorusFixedIndex => resolutionLocalPair)
    (resolutionSigmaRelativeClass ℚ u) a b

/-- The actual global form splits through the original regular and component restrictions. -/
theorem surfaceIntersection_components (u : singularModuleHomology ℚ 4 Surface)
    (a b : singularModuleCohomology ℚ 2 Surface) :
    singularModuleIntersection ℚ u a b =
      regularRelativePairing u
        (singularModuleCohomologyMap ℚ 2 (OpenGluing.left kummerGluing) a)
        (singularModuleCohomologyMap ℚ 2 (OpenGluing.left kummerGluing) b) +
      ∑ i, relativeIntersectionForm ℚ resolutionLocalPair (exceptionalRelativeClass ℚ u i)
        (singularModuleCohomologyMap ℚ 2 (resolutionPieceInclusion i) a)
        (singularModuleCohomologyMap ℚ 2 (resolutionPieceInclusion i) b) := by
  rw [surfaceIntersection_split, surfaceCohomologyTwoGluingEquiv_apply,
    surfaceCohomologyTwoGluingEquiv_apply, ← regularRelativePairing_eq,
    ← resolutionRelativePairing_eq, resolutionRelativePairing_components]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← LinearMap.comp_apply, ← singularModuleCohomologyMap_comp,
    ← LinearMap.comp_apply, ← singularModuleCohomologyMap_comp]
  rfl

/-- On an actual exceptional class all summands except its own vanish. -/
theorem exceptionalRationalClass_self_localization
    (u : singularModuleHomology ℚ 4 Surface) (i : TorusFixedIndex) :
    singularModuleIntersection ℚ u (exceptionalRationalClass i) (exceptionalRationalClass i) =
      4 * relativeIntersectionForm ℚ resolutionLocalPair (exceptionalRelativeClass ℚ u i)
        resolutionBallRationalGenerator resolutionBallRationalGenerator := by
  classical
  rw [surfaceIntersection_components]
  simp only [exceptionalRationalClass_restrict_regular, map_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [exceptionalRationalClass_restrict]
    have hs {V : Type} [AddCommGroup V] [Module ℚ V]
        (B : LinearMap.BilinForm ℚ V) (x : V) :
        B ((-2 : ℚ) • x) ((-2 : ℚ) • x) = 4 * B x x := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    exact hs _ _
  · intro j _ hji
    rw [exceptionalRationalClass_restrict_other i j hji.symm]
    exact map_zero ((relativeIntersectionForm ℚ resolutionLocalPair
      (exceptionalRelativeClass ℚ u j)) 0)
  · intro h
    exact (h (Finset.mem_univ i)).elim

/-- The original integral normalization fixes the magnitude of every rational local pairing.
Coherence of the sixteen orientation signs remains a separate geometric assertion. -/
theorem exceptionalRelativePairing_generator_square
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u)
    (i : TorusFixedIndex) :
    relativeIntersectionForm ℚ resolutionLocalPair
      (exceptionalRelativeClass ℚ (integralHomologyRationalMap Surface 4 u) i)
      resolutionBallRationalGenerator resolutionBallRationalGenerator = -(1 / 2 : ℚ) ∨
    relativeIntersectionForm ℚ resolutionLocalPair
      (exceptionalRelativeClass ℚ (integralHomologyRationalMap Surface 4 u) i)
      resolutionBallRationalGenerator resolutionBallRationalGenerator = (1 / 2 : ℚ) := by
  have h := exceptionalRationalClass_self_intersection_unit u hu i
  rw [exceptionalRationalClass_self_localization] at h
  rcases h with h | h
  · left
    linarith
  · right
    linarith

end Smoothability.Kummer
