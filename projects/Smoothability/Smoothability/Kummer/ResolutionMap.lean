/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionCharts
public import Smoothability.Kummer.QuadricCone

/-! # The actual resolution map to the quadratic cone `XZ = Y²` -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- The first resolution chart maps `(s,t)` to `(s,st,st²)`. -/
@[expose] def resolutionMapLeft : C(ℂ × ℂ, QuadricCone) where
  toFun z := ⟨(z.1, z.1 * z.2, z.1 * z.2 ^ 2), by ring⟩
  continuous_toFun := by fun_prop

/-- The second resolution chart maps `(s,t)` to `(st²,st,s)`. -/
@[expose] def resolutionMapRight : C(ℂ × ℂ, QuadricCone) where
  toFun z := ⟨(z.1 * z.2 ^ 2, z.1 * z.2, z.1), by ring⟩
  continuous_toFun := by fun_prop

/-- The two polynomial chart maps agree under the actual overlap identification. -/
theorem resolutionMap_compatible (z : resolutionOverlap) :
    resolutionMapLeft z = resolutionMapRight (resolutionTransition z) := by
  apply Subtype.ext
  apply Prod.ext
  · change z.1.1 = z.1.1 * z.1.2 ^ 2 * (z.1.2⁻¹) ^ 2
    field_simp [show z.1.2 ≠ 0 from z.property]
  · apply Prod.ext
    · change z.1.1 * z.1.2 = z.1.1 * z.1.2 ^ 2 * z.1.2⁻¹
      field_simp [show z.1.2 ≠ 0 from z.property]
    · rfl

/-- The continuous map from the actual glued surface to the quadratic cone. -/
@[expose] def resolutionMap : C(Resolution, QuadricCone) :=
  OpenGluing.desc resolutionTransition resolutionMapLeft resolutionMapRight resolutionMap_compatible

@[simp]
theorem resolutionMap_left (z : ℂ × ℂ) :
    resolutionMap (OpenGluing.left resolutionTransition z) = resolutionMapLeft z :=
  OpenGluing.desc_left _ _ _ _ z

@[simp]
theorem resolutionMap_right (z : ℂ × ℂ) :
    resolutionMap (OpenGluing.right resolutionTransition z) = resolutionMapRight z :=
  OpenGluing.desc_right _ _ _ _ z

/-- On the nonzero-X locus the first chart has these actual rational inverse coordinates. -/
theorem resolutionMapLeft_reconstruct (z : QuadricCone) (hx : z.1.1 ≠ 0) :
    resolutionMapLeft (z.1.1, z.1.2.1 / z.1.1) = z := by
  apply Subtype.ext
  change (z.1.1, z.1.1 * (z.1.2.1 / z.1.1),
    z.1.1 * (z.1.2.1 / z.1.1) ^ 2) = z.1
  refine Prod.ext (by rfl) (Prod.ext ?_ ?_)
  · field_simp
  · field_simp
    exact z.property.symm

/-- On the nonzero-Z locus the second chart has these actual rational inverse coordinates. -/
theorem resolutionMapRight_reconstruct (z : QuadricCone) (hz : z.1.2.2 ≠ 0) :
    resolutionMapRight (z.1.2.2, z.1.2.1 / z.1.2.2) = z := by
  apply Subtype.ext
  change (z.1.2.2 * (z.1.2.1 / z.1.2.2) ^ 2,
    z.1.2.2 * (z.1.2.1 / z.1.2.2), z.1.2.2) = z.1
  refine Prod.ext ?_ (Prod.ext ?_ (by rfl))
  · field_simp
    simpa only [mul_comm] using z.property.symm
  · field_simp

/-- Every point of the actual quadratic cone is reached by the resolution map. -/
theorem resolutionMap_surjective : Function.Surjective resolutionMap := by
  intro z
  by_cases hx : z.1.1 = 0
  · have hy : z.1.2.1 = 0 := by
      have h := z.property
      rw [hx, zero_mul] at h
      exact eq_zero_of_pow_eq_zero h.symm
    refine ⟨OpenGluing.right resolutionTransition (z.1.2.2, 0), ?_⟩
    rw [resolutionMap_right]
    apply Subtype.ext
    change (z.1.2.2 * 0 ^ 2, z.1.2.2 * 0, z.1.2.2) = z.1
    apply Prod.ext
    · simp [hx]
    · exact Prod.ext (by simp [hy]) rfl
  · refine ⟨OpenGluing.left resolutionTransition (z.1.1, z.1.2.1 / z.1.1), ?_⟩
    exact (resolutionMap_left _).trans (resolutionMapLeft_reconstruct z hx)

end Smoothability.Kummer
