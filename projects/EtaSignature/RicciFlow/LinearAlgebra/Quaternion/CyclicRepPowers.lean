/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import IndexTheory.Topology.SphericalCotangentDefect
import RicciFlow.NumberTheory.ZMod.EvenCircle

/-! # Periods and central signs in the pinned quaternion realizations -/

namespace IndexTheory.SphericalCotangentDefect

open scoped Quaternion

/-- A divisor-index power of the actual cyclic representation projects its character. -/
theorem cyclicRep_pow_divisor {d e : ℕ} [NeZero d] [NeZero e]
    (he : e ∣ d) (a : Multiplicative (ZMod d)) :
    (cyclicRep d a : ℍ) ^ (d / e) =
      Quaternion.coeComplex (ZMod.toCircle (ZMod.castHom he (ZMod e) a.toAdd) : ℂ) := by
  change Quaternion.ofComplex (ZMod.toCircle a.toAdd : ℂ) ^ (d / e) = _
  rw [← map_pow, ← Circle.coe_pow, ZMod.toCircle_pow_divisor he]
  rfl

/-- The order-two residue has exactly the shared central quaternion sign. -/
theorem cyclicRep_half (m : ℕ) [NeZero m] :
    (cyclicRep (2 * m) (Multiplicative.ofAdd (m : ZMod (2 * m))) : ℍ) = -1 := by
  change Quaternion.ofComplex (ZMod.toCircle (m : ZMod (2 * m)) : ℂ) = -1
  rw [ZMod.toCircle_half]
  change Quaternion.ofComplex (-1) = -1
  rw [map_neg, map_one]

/-- The central rotation in the pinned binary-dihedral realization is `-1`. -/
theorem binaryDihedralRep_half (n : ℕ) [NeZero n] :
    (binaryDihedralRep n (QuaternionGroup.a n) : ℍ) = -1 := by
  exact cyclicRep_half n

/-- The cyclic rotation fiber has its actual period `2n`. -/
theorem binaryDihedralRep_a_period (n : ℕ) [NeZero n] (k : ZMod (2 * n)) :
    binaryDihedralRep n (QuaternionGroup.a k) ^ (2 * n) = 1 := by
  change cyclicRep (2 * n) (Multiplicative.ofAdd k) ^ (2 * n) = 1
  rw [← map_pow]
  have hk : (Multiplicative.ofAdd k) ^ (2 * n) = 1 := by
    rw [← ofAdd_nsmul]
    simp
  rw [hk, map_one]

/-- Every off-circle element squares to the shared central quaternion sign. -/
theorem binaryDihedralRep_xa_sq (n : ℕ) [NeZero n] (k : ZMod (2 * n)) :
    (binaryDihedralRep n (QuaternionGroup.xa k) : ℍ) ^ 2 = -1 := by
  have h := congrArg (fun u : unitary ℍ => (u : ℍ))
    ((binaryDihedralRep n).map_pow (QuaternionGroup.xa k) 2)
  rw [QuaternionGroup.xa_sq] at h
  change (binaryDihedralRep n (QuaternionGroup.a n) : ℍ) =
    (binaryDihedralRep n (QuaternionGroup.xa k) : ℍ) ^ 2 at h
  rw [← h]
  exact binaryDihedralRep_half n

end IndexTheory.SphericalCotangentDefect
