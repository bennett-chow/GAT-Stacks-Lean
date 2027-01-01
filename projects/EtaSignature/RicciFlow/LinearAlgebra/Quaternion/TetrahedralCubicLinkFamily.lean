/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.CubicLinkFamily
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCubicLinkAction
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralLinkFamilyAction

/-! # Actual representation transport to the accepted positive odd family -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryTetrahedral.CubicLink
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

private theorem cyclicRep_congr {a b : ℕ} [NeZero a] [NeZero b]
    (h : a = b) (x : ZMod a) :
    cyclicRep b (Multiplicative.ofAdd (ZMod.ringEquivCongr h x)) =
      cyclicRep a (Multiplicative.ofAdd x) := by
  subst b
  simp only [ZMod.ringEquivCongr_refl_apply]

/-- The parameter equivalence preserves the actual raw representation, not only its order. -/
theorem tetrahedralCubicLinkRawAction_family (n : ℕ) [NeZero n] (g : subgroup (3 * n)) :
    tetrahedralLinkFamilyRawAction n (rawFamilyEquiv n g) =
      tetrahedralCubicLinkRawAction (3 * n) g := by
  change quaternionTwoSidedAction
    (cyclicRep (18 * n) (Multiplicative.ofAdd
      (ZMod.ringEquivCongr (by omega : 6 * (3 * n) = 18 * n) g.val.1.toAdd)),
      BinaryTetrahedral.representation g.val.2) = _
  rw [cyclicRep_congr]
  rfl

/-- Effective quotient transport commutes with the actual orthogonal representations. -/
theorem tetrahedralCubicLinkAction_family (n : ℕ) [NeZero n] (g : Effective (3 * n)) :
    tetrahedralLinkFamilyAction n (effectiveFamilyEquiv n g) =
      tetrahedralCubicLinkAction (3 * n) g := by
  induction g using QuotientGroup.induction_on with
  | H g => exact tetrahedralCubicLinkRawAction_family n g

/-- The broader action is free on every positive odd parameter divisible by three. -/
theorem tetrahedralCubicLinkAction_free (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : 3 ∣ m) (g : Effective m) (x : S3)
    (hfix : tetrahedralCubicLinkAction m g (x : E4) = x) : g = 1 := by
  obtain ⟨n, rfl⟩ := h3
  have hn0 : n ≠ 0 := by
    intro hn
    exact NeZero.ne (3 * n) (by rw [hn, Nat.mul_zero])
  let : NeZero n := ⟨hn0⟩
  have hn : Odd n := (Nat.odd_mul.mp hm).2
  apply (effectiveFamilyEquiv n).injective
  rw [map_one]
  apply tetrahedralLinkFamilyAction_free n hn _ x
  rw [tetrahedralCubicLinkAction_family]
  exact hfix

end IndexTheory.SphericalCotangentDefect
