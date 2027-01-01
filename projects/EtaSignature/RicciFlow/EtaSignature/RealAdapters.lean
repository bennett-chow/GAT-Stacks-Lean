/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import IndexTheory.Geometry.TwoSidedEtaEven
import IndexTheory.Geometry.EtaEvenReal
import IndexTheory.Geometry.EtaEvenSpaceForms3

/-!
# Real signature eta of oriented spherical space forms

These consumers preserve the original quotient, round metric, orientation and
spectral definition from `IndexTheory`. The finite matrix defect is an independent
object. The unreduced equality follows from the general spectral theorem Q02;
the reduced equality also uses the proved one-dimensional even kernel.

This module uses the pinned `EtaSignatureIntegration` package. It does not
require the compact APS signature theorem.
-/

noncomputable section

open Metric IndexTheory

namespace RicciFlow.EtaSignature

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1

variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

/-- The real, unreduced even signature eta invariant is the oriented matrix defect. -/
theorem etaEvenReal_eq_cotangentDefect :
    etaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation =
      SphericalCotangentDefect.cotangentDefect ρ := by
  have h := congrArg Complex.re
    (TwoSidedEta.etaEven_eq_cotangentDefect_rho ρ hdet hfree)
  simpa only [etaEvenReal, Complex.ofReal_re] using h

/-- The real reduced invariant retains the one-dimensional even kernel correction. -/
theorem reducedEtaEvenReal_eq_cotangentDefect :
    reducedEtaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation =
      (SphericalCotangentDefect.cotangentDefect ρ + 1) / 2 := by
  rw [reducedEtaEvenReal_eq, etaEvenReal_eq_cotangentDefect,
    kernelDimEven_orthogonalSphereQuotient]
  simp

/-- Reversing the actual quotient orientation negates the unreduced real invariant. -/
theorem etaEvenReal_opposite_eq_neg_cotangentDefect :
    etaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation.opposite =
      -SphericalCotangentDefect.cotangentDefect ρ := by
  change (etaEven _ _).re = _
  rw [etaEven_opposite, Complex.neg_re]
  exact congrArg Neg.neg (etaEvenReal_eq_cotangentDefect ρ hdet hfree)

/-- The real reduced invariant of the reversed quotient includes its zero mode. -/
theorem reducedEtaEvenReal_opposite_eq_cotangentDefect :
    reducedEtaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation.opposite =
      (1 - SphericalCotangentDefect.cotangentDefect ρ) / 2 := by
  change (reducedEtaEven _ _).re = _
  rw [reducedEtaEven_opposite, Complex.add_re, Complex.neg_re]
  change -reducedEtaEvenReal _ _ + _ = _
  rw [reducedEtaEvenReal_eq_cotangentDefect, kernelDimEven_orthogonalSphereQuotient]
  norm_num
  ring

end RicciFlow.EtaSignature
