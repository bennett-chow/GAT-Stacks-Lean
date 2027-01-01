/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CyclicPrimitive

/-!
# The certificate-input rational evaluator

The evaluator reads only the finite group and residue units assigned to its
distinct cyclic carriers. Its correctness theorem takes a separate family of
oriented certificates for the given representation. No normal-form existence
claim is made for arbitrary real actions.
-/

namespace RicciFlow.EtaSignature

open FiniteCyclicSubgroups IndexTheory.SphericalCotangentDefect

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- Computable unit weights indexed by the distinct nontrivial cyclic carriers. -/
abbrev CyclicWeights (G : Type*) [Group G] [Fintype G] [DecidableEq G] :=
  (s : Finset G) → s ∈ cyclicCarriers G → (ZMod s.card)ˣ

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Verified oriented certificates; the modulus is the computed carrier cardinality. -/
def CyclicCertificates (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)) (q : CyclicWeights G) :=
  (s : Finset G) → (hs : s ∈ cyclicCarriers G) →
    letI : NeZero s.card := ⟨(card_pos s hs).ne'⟩
    CyclicRestrictionCertificate ρ (carrierSubgroup s hs) s.card (q s hs)

/-- Exact rational eta evaluation from finite-group and residue data alone. -/
def rationalEta (q : CyclicWeights G) : ℚ :=
  -4 / Fintype.card G * ∑ s ∈ (cyclicCarriers G).attach,
    DedekindSum.primitiveSumRat ((q s.val s.property).val.val : ℤ) s.val.card

/-- The executable evaluator equals the independently defined intrinsic matrix defect. -/
theorem rationalEta_eq_cotangentDefect (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (q : CyclicWeights G) (c : CyclicCertificates ρ q) :
    (rationalEta q : ℝ) = cotangentDefect ρ := by
  classical
  let f : G → ℝ := fun g =>
    rotationCotProduct (standardMatrix (ρ g).toLinearEquiv.toLinearMap)
  have hsum : (∑ g ∈ Finset.univ.erase 1, f g) =
      4 * ∑ s ∈ (cyclicCarriers G).attach,
        (DedekindSum.primitiveSumRat ((q s.val s.property).val.val : ℤ) s.val.card : ℝ) := by
    rw [← sum_generator_fibers f, Finset.mul_sum]
    conv_lhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro s _
    have : NeZero s.val.card := ⟨(card_pos s.val s.property).ne'⟩
    rw [← orderSum_carrierSubgroup s.val s.property f]
    exact (c s.val s.property).primitive_defect_sum_eq
  unfold rationalEta cotangentDefect
  change ((-4 / Fintype.card G * ∑ s ∈ (cyclicCarriers G).attach,
    DedekindSum.primitiveSumRat ((q s.val s.property).val.val : ℤ) s.val.card : ℚ) : ℝ) =
      -((Fintype.card G : ℝ)⁻¹ * ∑ g ∈ Finset.univ.erase 1, f g)
  rw [hsum]
  push_cast
  ring

/-- Any two verified certificate families for the same actual representation give the same value. -/
theorem rationalEta_choice_independent (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (q r : CyclicWeights G) (cq : CyclicCertificates ρ q) (cr : CyclicCertificates ρ r) :
    rationalEta q = rationalEta r := by
  apply Rat.cast_injective (α := ℝ)
  rw [rationalEta_eq_cotangentDefect ρ q cq, rationalEta_eq_cotangentDefect ρ r cr]

end RicciFlow.EtaSignature
