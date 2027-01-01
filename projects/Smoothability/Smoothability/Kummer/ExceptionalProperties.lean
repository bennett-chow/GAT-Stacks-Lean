/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalPairing
public import Smoothability.LinearAlgebra.BilinearForm.FiniteNondegenerate
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-! # The sixteen actual exceptional blocks are nondegenerate rank-one forms -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- Symmetry of the actual resolution block follows from the original integral comparison. -/
theorem resolutionRelativePairing_isSymm (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) :
    (resolutionRelativePairing (integralHomologyRationalMap Surface 4 u)).IsSymm := by
  have hs : ((intersectionForm u).baseChange ℚ).IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr (LinearMap.BilinForm.IsSymm.baseChange ℚ
      (LinearMap.BilinForm.isSymm_iff.mp (intersectionForm_isSymm u)))
  have hp := (surfaceIntegralIntersectionRelativeIsometry u hu).isSymm_iff.mp hs
  constructor
  intro a b
  simpa only [LinearMap.BilinForm.prod_apply, map_zero, LinearMap.zero_apply, zero_add]
    using hp.eq (0, a) (0, b)

/-- The actual resolution block is nondegenerate for the original fundamental class. -/
theorem resolutionRelativePairing_nondegenerate (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) :
    (resolutionRelativePairing (integralHomologyRationalMap Surface 4 u)).Nondegenerate := by
  rw [resolutionRelativePairing_eq]
  exact (surface_geometricBlocks_nondegenerate u hu).2

/-- Every actual exceptional component is nondegenerate, with its induced orientation. -/
theorem exceptionalRelativePairing_nondegenerate (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) (i : TorusFixedIndex) :
    (relativeIntersectionForm ℚ resolutionLocalPair
      (exceptionalRelativeClass ℚ (integralHomologyRationalMap Surface 4 u) i)).Nondegenerate := by
  have h := (resolutionRelativePairingComponentsIsometry
    (integralHomologyRationalMap Surface 4 u)).nondegenerate_iff.mp
      (resolutionRelativePairing_nondegenerate u hu)
  exact (LinearMap.BilinForm.nondegenerate_pi_iff _).mp h i

/-- Every actual exceptional component is symmetric, with no local pairing value assumed. -/
theorem exceptionalRelativePairing_isSymm (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) (i : TorusFixedIndex) :
    (relativeIntersectionForm ℚ resolutionLocalPair
      (exceptionalRelativeClass ℚ (integralHomologyRationalMap Surface 4 u) i)).IsSymm := by
  classical
  have h := (resolutionRelativePairingComponentsIsometry
    (integralHomologyRationalMap Surface 4 u)).isSymm_iff.mp
      (resolutionRelativePairing_isSymm u hu)
  constructor
  intro a b
  have he := h.eq (Pi.single i a) (Pi.single i b)
  erw [LinearMap.BilinForm.pi_single_left, Pi.single_eq_same,
    LinearMap.BilinForm.pi_single_left, Pi.single_eq_same] at he
  exact he

/-- The component rank is computed from the original projective-line deformation retraction. -/
theorem resolutionBall_rationalCohomologyTwo_finrank :
    Module.finrank ℚ (singularModuleCohomology ℚ 2 resolutionBall) = 1 := by
  rw [singularModuleCohomology_finrank, resolutionBall_homologyTwo_finrank]

/-- Each actual exceptional pairing contributes exactly one positive or negative direction.
The choice of sign is deliberately left for the geometric local calculation. -/
theorem exceptionalRelativePairing_inertia_sum_one (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) (i : TorusFixedIndex) :
    let B := relativeIntersectionForm ℚ resolutionLocalPair
      (exceptionalRelativeClass ℚ (integralHomologyRationalMap Surface 4 u) i)
    sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = 1 := by
  let B := relativeIntersectionForm ℚ resolutionLocalPair
    (exceptionalRelativeClass ℚ (integralHomologyRationalMap Surface 4 u) i)
  let : FiniteDimensional ℚ (singularModuleCohomology ℚ 2 resolutionLocalPair.fst) :=
    inferInstanceAs (FiniteDimensional ℚ (singularModuleCohomology ℚ 2 resolutionBall))
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hf : LinearMap.flip B = B := by
    ext a b
    exact (exceptionalRelativePairing_isSymm u hu i).eq b a
  have hn := (exceptionalRelativePairing_nondegenerate u hu i).toQuadraticMap hf
  have h := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap hn
  exact h.trans resolutionBall_rationalCohomologyTwo_finrank

end Smoothability.Kummer
