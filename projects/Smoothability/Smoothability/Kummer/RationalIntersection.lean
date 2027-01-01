/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.CohomologyPairing
public import Smoothability.Kummer.Intersection
public import Smoothability.Topology.RationalIntersection

/-! # The actual integral Kummer pairing splits over its original rational open cover -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

variable (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u)

/-- The actual integral intersection form, after rationalization, is isometric to the two
geometric blocks defined by the original regular-part and resolution-piece inclusions. -/
@[expose] def surfaceIntegralIntersectionGluingIsometry :
    ((intersectionForm u).baseChange ℚ).IsometryEquiv
      ((surfaceRegularPairing (integralHomologyRationalMap Surface 4 u)).prod
        (surfaceResolutionPairing (integralHomologyRationalMap Surface 4 u))) :=
  (rationalIntersectionCupIsometry Surface u hu).trans
    (surfaceIntersectionGluingIsometry (integralHomologyRationalMap Surface 4 u))

include hu in
/-- The rational geometric blocks inherit nondegeneracy from the actual integral duality. -/
theorem surface_geometricBlocks_nondegenerate :
    (surfaceRegularPairing (integralHomologyRationalMap Surface 4 u)).Nondegenerate ∧
      (surfaceResolutionPairing (integralHomologyRationalMap Surface 4 u)).Nondegenerate := by
  let e := surfaceIntegralIntersectionGluingIsometry u hu
  have hP := intersectionForm_isPerfPair u hu
  have hN : (intersectionForm u).Nondegenerate :=
    ⟨LinearMap.IsPerfPair.separatingLeft hP, LinearMap.IsPerfPair.separatingRight hP⟩
  have hQ := hN.baseChange_of_isLocalization ℚ (nonZeroDivisors ℤ)
  apply LinearMap.BilinForm.nondegenerate_prod_iff.mp
  have he : (surfaceRegularPairing (integralHomologyRationalMap Surface 4 u)).prod
      (surfaceResolutionPairing (integralHomologyRationalMap Surface 4 u)) =
      LinearMap.BilinForm.congr e.toLinearEquiv ((intersectionForm u).baseChange ℚ) := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective a
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective b
    rw [LinearMap.BilinForm.congr_apply]
    change _ = (intersectionForm u).baseChange ℚ
      (e.toLinearEquiv.symm (e.toLinearEquiv x)) (e.toLinearEquiv.symm (e.toLinearEquiv y))
    rw [e.toLinearEquiv.symm_apply_apply, e.toLinearEquiv.symm_apply_apply]
    exact e.map_app' x y
  rw [he, LinearMap.BilinForm.nondegenerate_congr_iff]
  exact hQ

end Smoothability.Kummer
