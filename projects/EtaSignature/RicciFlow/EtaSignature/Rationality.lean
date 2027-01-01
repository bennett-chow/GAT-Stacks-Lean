/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CyclicExistence
import RicciFlow.EtaSignature.UniversalEta

/-! # Rationality of the actual spectral eta invariant of free finite SO(4) quotients -/

namespace RicciFlow.EtaSignature

open IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ g : G, ∀ x : S3, ρ g (x : E4) = x → g = 1)

/-- One rational number controls the actual defect and all four spectral conventions. -/
theorem exists_rational_eta_values :
    ∃ r : ℚ,
      SphericalCotangentDefect.cotangentDefect ρ = (r : ℝ) ∧
      etaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation = (r : ℝ) ∧
      reducedEtaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation = ((r : ℝ) + 1) / 2 ∧
      etaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation.opposite = -(r : ℝ) ∧
      reducedEtaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation.opposite =
          (1 - (r : ℝ)) / 2 := by
  obtain ⟨q, ⟨c⟩⟩ := exists_cyclicCertificates ρ hdet hfree
  exact ⟨rationalEta q, (rationalEta_eq_cotangentDefect ρ q c).symm,
    etaEvenReal_eq_rationalEta ρ hdet hfree q c,
    reducedEtaEvenReal_eq_rationalEta ρ hdet hfree q c,
    etaEvenReal_opposite_eq_rationalEta ρ hdet hfree q c,
    reducedEtaEvenReal_opposite_eq_rationalEta ρ hdet hfree q c⟩

omit [Fintype G] [DecidableEq G] in
/-- The unreduced spectral eta of any actual free finite SO(4) quotient is rational. -/
theorem etaEvenReal_rational [Finite G] :
    ∃ r : ℚ, etaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation = (r : ℝ) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨r, _, h, _⟩ := exists_rational_eta_values ρ hdet hfree
  exact ⟨r, h⟩

omit [Fintype G] [DecidableEq G] in
/-- The reduced spectral invariant is rational, retaining its one-dimensional kernel. -/
theorem reducedEtaEvenReal_rational [Finite G] :
    ∃ r : ℚ, reducedEtaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation = (r : ℝ) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨r, _, _, h, _⟩ := exists_rational_eta_values ρ hdet hfree
  exact ⟨(r + 1) / 2, by simpa using h⟩

omit [Fintype G] [DecidableEq G] in
/-- Rationality also holds for the opposite orientation of the same quotient. -/
theorem etaEvenReal_opposite_rational [Finite G] :
    ∃ r : ℚ, etaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation.opposite = (r : ℝ) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨r, _, _, _, h, _⟩ := exists_rational_eta_values ρ hdet hfree
  exact ⟨-r, by simpa using h⟩

omit [Fintype G] [DecidableEq G] in
/-- Opposite-orientation reduced rationality includes the unchanged kernel contribution. -/
theorem reducedEtaEvenReal_opposite_rational [Finite G] :
    ∃ r : ℚ, reducedEtaEvenReal (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation.opposite = (r : ℝ) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨r, _, _, _, _, h⟩ := exists_rational_eta_values ρ hdet hfree
  exact ⟨(1 - r) / 2, by simpa using h⟩

end RicciFlow.EtaSignature
