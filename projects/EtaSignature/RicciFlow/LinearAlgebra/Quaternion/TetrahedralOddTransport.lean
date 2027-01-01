/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.TetrahedralCyclicSubdirect
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicAction

/-! # Matrix-preserving effective transport of odd tetrahedral presentations -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryTetrahedral.CyclicSubdirect
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

variable (n : ℕ) [NeZero n] (hn : Odd n)
  (H : Subgroup (Multiplicative (ZMod n) × BinaryTetrahedral.Group))

/-- The odd central pullback preserves the original raw matrices exactly. -/
theorem tetrahedralCyclicRawAction_oddPullback :
    tetrahedralCyclicRawAction (2 * n) (oddPullback n hn H) =
      (tetrahedralCyclicRawAction n H).comp (oddPullbackMap n hn H) := by
  apply MonoidHom.ext
  intro g
  exact DFunLike.congr_fun (circleProductAction_centralMap n hn
    BinaryTetrahedral.centralSign BinaryTetrahedral.centralSign_sq
    BinaryTetrahedral.centralSign_commute BinaryTetrahedral.representation
    BinaryTetrahedral.representation_centralSign) g.val

/-- The actual effective quotients are identified by the restricted central map. -/
noncomputable def tetrahedralOddEffectiveEquiv :
    TetrahedralCyclicEffective (2 * n) (oddPullback n hn H) ≃*
      TetrahedralCyclicEffective n H :=
  (QuotientGroup.quotientMulEquivOfEq
    (congrArg MonoidHom.ker (tetrahedralCyclicRawAction_oddPullback n hn H))).trans
    (QuotientGroup.quotientKerEquivOfComp (oddPullbackMap n hn H)
      (oddPullbackMap_surjective n hn H) (tetrahedralCyclicRawAction n H))

/-- The effective transport acts by the given central map on representatives. -/
@[simp] theorem tetrahedralOddEffectiveEquiv_mk (g : oddPullback n hn H) :
    tetrahedralOddEffectiveEquiv n hn H (QuotientGroup.mk g) =
      QuotientGroup.mk (oddPullbackMap n hn H g) := rfl

/-- Forward transport preserves each actual effective linear isometry. -/
theorem tetrahedralCyclicAction_oddEffectiveEquiv
    (g : TetrahedralCyclicEffective (2 * n) (oddPullback n hn H)) :
    tetrahedralCyclicAction n H (tetrahedralOddEffectiveEquiv n hn H g) =
      tetrahedralCyclicAction (2 * n) (oddPullback n hn H) g := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    exact (DFunLike.congr_fun (tetrahedralCyclicRawAction_oddPullback n hn H) g).symm

/-- Reverse transport preserves the same actual effective linear isometries. -/
theorem tetrahedralCyclicAction_oddEffectiveEquiv_symm
    (g : TetrahedralCyclicEffective n H) :
    tetrahedralCyclicAction (2 * n) (oddPullback n hn H)
        ((tetrahedralOddEffectiveEquiv n hn H).symm g) = tetrahedralCyclicAction n H g := by
  simpa only [MulEquiv.apply_symm_apply] using
    (tetrahedralCyclicAction_oddEffectiveEquiv n hn H
      ((tetrahedralOddEffectiveEquiv n hn H).symm g)).symm

/-- Odd doubling preserves sphere freeness of the actual effective action in both directions. -/
theorem tetrahedralCyclicAction_odd_free_iff :
    (∀ g : TetrahedralCyclicEffective n H, ∀ x : S3,
      tetrahedralCyclicAction n H g (x : E4) = x → g = 1) ↔
    (∀ g : TetrahedralCyclicEffective (2 * n) (oddPullback n hn H), ∀ x : S3,
      tetrahedralCyclicAction (2 * n) (oddPullback n hn H) g (x : E4) = x → g = 1) := by
  apply RicciFlow.OrthogonalAction.free_iff_of_intertwining _ _
    (tetrahedralOddEffectiveEquiv n hn H).symm 1
  intro g
  simpa only [mul_one, one_mul] using tetrahedralCyclicAction_oddEffectiveEquiv_symm n hn H g

end IndexTheory.SphericalCotangentDefect
