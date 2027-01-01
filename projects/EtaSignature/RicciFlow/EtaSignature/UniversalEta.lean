/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CyclicEvaluation
import RicciFlow.EtaSignature.RealAdapters

/-!
# Spectral consumers of the certified rational evaluator

These conclusions concern Ayush's actual quotient, metric, orientation and
independently defined spectral eta. The rational evaluator is a separate finite
calculation. Certificates are required inputs, not an existence conclusion.
-/

namespace RicciFlow.EtaSignature

open IndexTheory Metric

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : G, ∀ x : S3, ρ a (x : E4) = x → a = 1)
  (q : CyclicWeights G) (c : CyclicCertificates ρ q)

include c

/-- Certified rational evaluation of the actual unreduced spectral invariant. -/
theorem etaEvenReal_eq_rationalEta :
    etaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation =
      (rationalEta q : ℝ) := by
  rw [etaEvenReal_eq_cotangentDefect, rationalEta_eq_cotangentDefect ρ q c]

/-- The reduced spectral consumer retains the proved one-dimensional even kernel. -/
theorem reducedEtaEvenReal_eq_rationalEta :
    reducedEtaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation =
      ((rationalEta q : ℝ) + 1) / 2 := by
  rw [reducedEtaEvenReal_eq_cotangentDefect, rationalEta_eq_cotangentDefect ρ q c]

/-- Reversal of the actual quotient orientation negates the unreduced evaluation. -/
theorem etaEvenReal_opposite_eq_rationalEta :
    etaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation.opposite =
      -(rationalEta q : ℝ) := by
  rw [etaEvenReal_opposite_eq_neg_cotangentDefect, rationalEta_eq_cotangentDefect ρ q c]

/-- The reversed reduced invariant is `(1-E)/2`, with its kernel contribution. -/
theorem reducedEtaEvenReal_opposite_eq_rationalEta :
    reducedEtaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation.opposite =
      (1 - (rationalEta q : ℝ)) / 2 := by
  rw [reducedEtaEvenReal_opposite_eq_cotangentDefect, rationalEta_eq_cotangentDefect ρ q c]

end RicciFlow.EtaSignature
