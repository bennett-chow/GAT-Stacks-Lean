/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CyclicEvaluation

/-!
# Canonical certificates for the actual lens actions

Each distinct cyclic carrier receives the reduction of the given unit weight.
Its generator is `p / |H|`, and the positive frame is the identity. This proves
existence for these explicit actions, reusing the accepted lens representation.
-/

namespace RicciFlow.EtaSignature

open FiniteCyclicSubgroups IndexTheory.SphericalCotangentDefect
open scoped Matrix

private theorem lens_carrier_card_dvd (p : ℕ) [NeZero p]
    (s : Finset (Multiplicative (ZMod p))) (hs : s ∈ cyclicCarriers _) : s.card ∣ p := by
  simpa only [Fintype.card_multiplicative, ZMod.card] using card_dvd s hs

/-- The executable residues for all distinct cyclic subgroups of a lens action. -/
def lensCyclicWeights (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) :
    CyclicWeights (Multiplicative (ZMod p)) :=
  fun s hs => ZMod.unitsMap (lens_carrier_card_dvd p s hs) q

/-- Actual generator and matrix certificates for every enumerated lens subgroup. -/
noncomputable def lensCyclicCertificates (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) :
    CyclicCertificates (lensAction p q) (lensCyclicWeights p q) := by
  intro s hs
  have : NeZero s.card := ⟨(card_pos s hs).ne'⟩
  let φ := MulEquiv.refl (Multiplicative (ZMod p))
  have hd := lens_carrier_card_dvd p s hs
  have hK : divisorSubgroup φ s.card = carrierSubgroup s hs :=
    (divisorSubgroup_unique φ hd (carrierSubgroup s hs) (card_carrierSubgroup s hs)).symm
  refine { equiv := (divisorEquiv φ hd).trans (MulEquiv.subgroupCongr hK)
           frame := 1
           orthogonal := by simp
           positive := by simp
           generator_eq := ?_ }
  simp only [MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply, divisorEquiv_generator]
  change standardMatrix (lensAction p q
    (Multiplicative.ofAdd (p / s.card : ℕ))).toLinearEquiv.toLinearMap = _
  rw [lensAction_divisor_generator hd q]
  simp only [lensCyclicWeights, Matrix.transpose_one, one_mul, mul_one]

end RicciFlow.EtaSignature
