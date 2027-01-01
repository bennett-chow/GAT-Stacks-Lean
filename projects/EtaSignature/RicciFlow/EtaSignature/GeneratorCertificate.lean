/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CyclicCertificate

/-! # Producing oriented certificates from explicit subgroup generators -/

namespace RicciFlow.EtaSignature.CyclicRestrictionCertificate

open IndexTheory.SphericalCotangentDefect
open scoped Matrix

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- An explicit generator, its proved subgroup order, and its actual matrix equation
produce a certificate. No finite-sum or spectral conclusion is an input. -/
noncomputable def ofGenerator {G : Type*} [Group G]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)) (H : Subgroup G) {d : ℕ} [NeZero d]
    (q : (ZMod d)ˣ) (g : H) (hg : ∀ x : H, x ∈ Subgroup.zpowers g)
    (hd : Nat.card H = d) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (horth : Pᵀ * P = 1) (hpos : P.det = 1)
    (hmat : standardMatrix (ρ g).toLinearEquiv.toLinearMap =
      P * standardMatrix (lensAction d q (Multiplicative.ofAdd 1)).toLinearEquiv.toLinearMap *
        Pᵀ) : CyclicRestrictionCertificate ρ H d q where
  equiv := zmodMulEquivOfGenerator hg hd
  frame := P
  orthogonal := horth
  positive := hpos
  generator_eq := by simpa only [zmodMulEquivOfGenerator_apply_ofAdd_one] using hmat

end RicciFlow.EtaSignature.CyclicRestrictionCertificate
