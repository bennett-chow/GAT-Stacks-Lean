/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.RegularSignature
public import Smoothability.Kummer.IntegralRank

/-! # Reduction of the actual Kummer signature to its exceptional block -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- Both actual global inertia indices are three plus the corresponding resolution index. -/
theorem surface_inertia_eq_resolution_inertia (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) :
    (intersectionLattice u hu).sigPos =
        3 + sigPos (resolutionRelativePairing
          (integralHomologyRationalMap Surface 4 u)).toQuadraticMap ∧
      (intersectionLattice u hu).sigNeg =
        3 + sigNeg (resolutionRelativePairing
          (integralHomologyRationalMap Surface 4 u)).toQuadraticMap := by
  have he : QuadraticMap.Equivalent _ _ :=
    ⟨(surfaceIntegralIntersectionRelativeIsometry u hu).toQuadraticMap⟩
  have hprod : ((regularRelativePairing (integralHomologyRationalMap Surface 4 u)).prod
      (resolutionRelativePairing (integralHomologyRationalMap Surface 4 u))).toQuadraticMap =
      ((regularRelativePairing (integralHomologyRationalMap Surface 4 u)).toQuadraticMap).prod
        (resolutionRelativePairing (integralHomologyRationalMap Surface 4 u)).toQuadraticMap := by
    ext x
    exact LinearMap.BilinForm.prod_apply _ _ x x
  rw [hprod] at he
  simp only [TauCeti.IntegralLattice.sigPos, TauCeti.IntegralLattice.sigNeg,
    intersectionLattice_form, he.sigPos_eq, he.sigNeg_eq,
    QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod,
    (regularRelativePairing_inertia u hu).1, (regularRelativePairing_inertia u hu).2, and_self]

/-- The signature of the original integral form is exactly that of the resolution block. -/
theorem surface_signature_eq_resolution_signature (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) :
    intersectionSignature u hu =
      (sigPos (resolutionRelativePairing
        (integralHomologyRationalMap Surface 4 u)).toQuadraticMap : ℤ) -
      sigNeg (resolutionRelativePairing
        (integralHomologyRationalMap Surface 4 u)).toQuadraticMap := by
  change ((intersectionLattice u hu).sigPos : ℤ) - (intersectionLattice u hu).sigNeg = _
  rw [(surface_inertia_eq_resolution_inertia u hu).1,
    (surface_inertia_eq_resolution_inertia u hu).2]
  omega

/-- In particular the actual Kummer intersection form is indefinite, before evaluating
any exceptional self-intersection or using an even-lattice classification theorem. -/
theorem surface_intersectionForm_not_isDefinite (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) : ¬IsDefinite (intersectionForm u) := by
  apply (intersectionLattice_isIndefinite_iff u hu).mp
  rw [TauCeti.IntegralLattice.isIndefinite_iff_sigPos_pos_and_sigNeg_pos]
  obtain ⟨hp, hn⟩ := surface_inertia_eq_resolution_inertia u hu
  omega

/-- The six regular directions bound the signature of the original integral pairing. -/
theorem surface_abs_signature_le_sixteen (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) : |intersectionSignature u hu| ≤ 16 := by
  have hr := integralH2_finrank_eq_inertia_sum u hu
  rw [surface_integralH2_finrank_twentyTwo] at hr
  obtain ⟨hp, hn⟩ := surface_inertia_eq_resolution_inertia u hu
  change |((intersectionLattice u hu).sigPos : ℤ) - (intersectionLattice u hu).sigNeg| ≤ 16
  rw [abs_le]
  omega

end Smoothability.Kummer
