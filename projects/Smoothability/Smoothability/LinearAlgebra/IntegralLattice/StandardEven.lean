/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.CoordinatePowerInertia
public import Smoothability.LinearAlgebra.IntegralLattice.SignOperations
public import Smoothability.LinearAlgebra.IntegralLattice.EvenIndefiniteUniqueness
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.EvenUnimodular

/-! # Actual E8 and hyperbolic presentations for even indefinite lattices -/

public section

noncomputable section

namespace TauCeti.IntegralLattice

/-- The signed E8 blocks and hyperbolic blocks, on their actual integral coordinate carriers.
The scalar is a sign in all unimodularity and classification statements. -/
@[expose] def e8HyperbolicLattice (ε : ℤ) (k m : ℕ) :
    IntegralLattice ((Fin (8 * k) → ℚ) × (Fin m → Fin 2 → ℚ)) :=
  (ε • e8PowLattice k).orthogonalSum (hyperbolicPlane.coordinatePower (Fin m))

/-- The rank of the actual standard even presentation. -/
@[simp]
theorem finrank_e8HyperbolicLattice (ε : ℤ) (k m : ℕ) :
    Module.finrank ℤ (e8HyperbolicLattice ε k m) = 8 * k + 2 * m := by
  rw [e8HyperbolicLattice, finrank_orthogonalSum, finrank_smul, finrank_e8PowLattice,
    finrank_coordinatePower, finrank_carrier]
  simp [Nat.mul_comm]

/-- E8 blocks have the positive signature specified by their Cartan matrix. -/
@[simp]
theorem signatureNumber_e8PowLattice (k : ℕ) : (e8PowLattice k).signatureNumber = 8 * k := by
  have h := congrArg (fun s : ℕ × ℕ × ℕ => (s.1 : ℤ) - s.2.2)
    (isPosDef_e8PowLattice k).signature_eq
  simpa only [signature, signatureNumber, finrank_e8PowLattice, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_zero, sub_zero] using h

/-- A hyperbolic plane has zero signed signature. -/
@[simp]
theorem signatureNumber_hyperbolicPlane : hyperbolicPlane.signatureNumber = 0 := by
  have h := congrArg (fun s : ℕ × ℕ × ℕ => (s.1 : ℤ) - s.2.2) hyperbolicPlane_signature
  simpa only [signature, signatureNumber, Nat.cast_one, sub_self] using h

/-- The actual E8/H sum is even for either sign. -/
theorem isEven_e8HyperbolicLattice {ε : ℤ} (hε : IsUnit ε) (k m : ℕ) :
    (e8HyperbolicLattice ε k m).IsEven := by
  rw [e8HyperbolicLattice, isEven_orthogonalSum_iff]
  refine ⟨?_, isEven_hyperbolicPlane.coordinatePower (Fin m)⟩
  rcases Int.isUnit_iff.mp hε with rfl | rfl
  · simpa only [one_smul] using isEven_e8PowLattice k
  · exact (isEven_neg_iff _).mpr (isEven_e8PowLattice k)

/-- The actual E8/H sum is unimodular for either sign, including rank zero. -/
theorem isUnimodular_e8HyperbolicLattice {ε : ℤ} (hε : IsUnit ε) (k m : ℕ) :
    (e8HyperbolicLattice ε k m).IsUnimodular := by
  rw [e8HyperbolicLattice, isUnimodular_orthogonalSum_iff]
  refine ⟨?_, isUnimodular_hyperbolicPlane.coordinatePower (Fin m)⟩
  rcases Int.isUnit_iff.mp hε with rfl | rfl
  · simpa only [one_smul] using isUnimodular_e8PowLattice k
  · exact (isUnimodular_neg_iff _).mpr (isUnimodular_e8PowLattice k)

/-- The signature is the signed number of E8 blocks times eight. -/
@[simp]
theorem signatureNumber_e8HyperbolicLattice {ε : ℤ} (hε : IsUnit ε) (k m : ℕ) :
    (e8HyperbolicLattice ε k m).signatureNumber = ε * (8 * k) := by
  rcases Int.isUnit_iff.mp hε with rfl | rfl
  · simp [e8HyperbolicLattice]
  · change ((-e8PowLattice k).orthogonalSum
      (hyperbolicPlane.coordinatePower (Fin m))).signatureNumber = _
    simp

/-- At least one hyperbolic block makes the standard presentation indefinite. -/
theorem isIndefinite_e8HyperbolicLattice (ε : ℤ) (k m : ℕ) (hm : 0 < m) :
    (e8HyperbolicLattice ε k m).IsIndefinite := by
  have hp : hyperbolicPlane.sigPos = 1 := congrArg Prod.fst hyperbolicPlane_signature
  have hn : hyperbolicPlane.sigNeg = 1 :=
    congrArg (fun s : ℕ × ℕ × ℕ => s.2.2) hyperbolicPlane_signature
  rw [isIndefinite_iff_sigPos_pos_and_sigNeg_pos]
  simp only [e8HyperbolicLattice, sigPos_orthogonalSum, sigNeg_orthogonalSum,
    sigPos_coordinatePower_fin, sigNeg_coordinatePower_fin, hp, hn, mul_one]
  constructor <;> omega

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The presentation theorem supplies an actual integral isometry to signed E8/H blocks.
It is an application of even indefinite uniqueness, without hyperbolic cancellation. -/
theorem nonempty_isometry_e8Hyperbolic_of_rank_signatureNumber
    (L : IntegralLattice V) (hU : L.IsUnimodular) (hI : L.IsIndefinite) (hE : L.IsEven)
    {ε : ℤ} (hε : IsUnit ε) (k m : ℕ) (hm : 0 < m)
    (hr : Module.finrank ℤ L = 8 * k + 2 * m)
    (hs : L.signatureNumber = ε * (8 * k)) :
    Nonempty (Isometry L (e8HyperbolicLattice ε k m)) := by
  apply L.nonempty_isometry_of_even_indefinite_rank_signatureNumber _ hU hI hE
    (isUnimodular_e8HyperbolicLattice hε k m) (isIndefinite_e8HyperbolicLattice ε k m hm)
    (isEven_e8HyperbolicLattice hε k m)
  · simpa only [finrank_e8HyperbolicLattice] using hr
  · simpa only [signatureNumber_e8HyperbolicLattice hε] using hs

/-- Rank 22, signature -16 and even unimodularity force the K3 lattice presentation.
The hypotheses are properties of an actual lattice; no geometric realization is asserted. -/
theorem nonempty_isometry_e8Hyperbolic_of_rank_twentyTwo_signature_negSixteen
    (L : IntegralLattice V) (hU : L.IsUnimodular) (hE : L.IsEven)
    (hr : Module.finrank ℤ L = 22) (hs : L.signatureNumber = -16) :
    Nonempty (Isometry L (e8HyperbolicLattice (-1) 2 3)) := by
  let : L.IsNondegenerate := ⟨hU.nondegenerate⟩
  have hI : L.IsIndefinite := by
    rw [isIndefinite_iff_sigPos_pos_and_sigNeg_pos]
    have h := L.finrank_eq_sigPos_add_sigNeg
    rw [signatureNumber] at hs
    omega
  exact L.nonempty_isometry_e8Hyperbolic_of_rank_signatureNumber hU hI hE
    isUnit_neg_one 2 3 (by omega) (by omega) (by simpa using hs)

end TauCeti.IntegralLattice
