/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.ExponentialRadius
import Mathlib.Algebra.Lie.Abelian

/-!
# Continuous adjoint operators and their small exponentials

The finite-dimensional Lie algebra is supplied with an actual positive inner
product core. Its induced norm and topology are used throughout, preserving the
given Lie-ring addition and Lie-algebra scalar multiplication. This avoids
incompatible additive or scalar instances from independently supplied normed
and Lie structures.

The ordinary adjoint representation becomes a continuous linear operator-valued
map. Jacobi identifies its commutator, and the dimensional exponential radius
reflects commutation into centrality of the Lie bracket. No integrating Lie group
or logarithm is assumed.
-/

noncomputable section

namespace LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [c : InnerProductSpace.Core ℝ L]

attribute [local instance] InnerProductSpace.Core.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
attribute [local instance] LieRing.ofAssociativeRing

/-- The actual adjoint representation, continuously bundled in the inner-product
topology on a finite-dimensional real Lie algebra. -/
def continuousAdjoint : L →L[ℝ] (L →L[ℝ] L) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (ad ℝ L).toLinearMap)

@[simp] theorem continuousAdjoint_apply (x y : L) : continuousAdjoint x y = ⁅x, y⁆ := rfl

/-- Jacobi gives the actual operator commutator of two continuous adjoints. -/
theorem continuousAdjoint_lie (x y : L) :
    continuousAdjoint ⁅x, y⁆ = continuousAdjoint x * continuousAdjoint y -
      continuousAdjoint y * continuousAdjoint x := by
  ext z
  exact lie_lie x y z

/-- The kernel of the continuous adjoint is exactly the ordinary Lie center. -/
theorem continuousAdjoint_eq_zero_iff (x : L) :
    continuousAdjoint x = 0 ↔ x ∈ center ℝ L := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx y
    have h : ⁅x, y⁆ = 0 := congrArg (fun f : L →L[ℝ] L => f y) hx
    rw [← lie_skew y x, h, neg_zero]
  · intro hx
    ext y
    change ⁅x, y⁆ = 0
    rw [← lie_skew x y, hx y, neg_zero]

/-- Adjoints commute precisely when the bracket lies in the Lie center. -/
theorem commute_continuousAdjoint_iff (x y : L) :
    Commute (continuousAdjoint x) (continuousAdjoint y) ↔ ⁅x, y⁆ ∈ center ℝ L := by
  change continuousAdjoint x * continuousAdjoint y =
    continuousAdjoint y * continuousAdjoint x ↔ _
  rw [← sub_eq_zero, ← continuousAdjoint_lie, continuousAdjoint_eq_zero_iff]

/-- A bilinear bracket estimate bounds the genuine operator norm of the adjoint. -/
theorem norm_continuousAdjoint_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hbracket : ∀ x y : L, ‖⁅x, y⁆‖ ≤ κ * ‖x‖ * ‖y‖) (x : L) :
    ‖continuousAdjoint x‖ ≤ κ * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hκ (norm_nonneg x)) (hbracket x)

/-- Commuting exponentials of sufficiently small adjoints force the bracket into
the center. The radius is fixed by the dimension bound before the Lie algebra. -/
theorem lie_mem_center_of_exp_continuousAdjoint_commute {n : ℕ}
    (hdim : Module.finrank ℝ L ≤ n) {κ : ℝ} (hκ : 0 ≤ κ)
    (hbracket : ∀ x y : L, ‖⁅x, y⁆‖ ≤ κ * ‖x‖ * ‖y‖)
    {x y : L} (hx : κ * ‖x‖ < InnerProductSpace.operatorExpRadius n)
    (hy : κ * ‖y‖ < InnerProductSpace.operatorExpRadius n)
    (h : Commute (NormedSpace.exp (continuousAdjoint x))
      (NormedSpace.exp (continuousAdjoint y))) : ⁅x, y⁆ ∈ center ℝ L :=
  (commute_continuousAdjoint_iff x y).mp
    ((InnerProductSpace.exp_commute_iff_of_norm_lt_operatorExpRadius hdim
      ((norm_continuousAdjoint_le hκ hbracket x).trans_lt hx)
      ((norm_continuousAdjoint_le hκ hbracket y).trans_lt hy)).mp h)

/-- A sufficiently small adjoint has identity exponential only for a central
element of the Lie algebra. -/
theorem mem_center_of_exp_continuousAdjoint_eq_one {n : ℕ}
    (hdim : Module.finrank ℝ L ≤ n) {κ : ℝ} (hκ : 0 ≤ κ)
    (hbracket : ∀ x y : L, ‖⁅x, y⁆‖ ≤ κ * ‖x‖ * ‖y‖)
    {x : L} (hx : κ * ‖x‖ < InnerProductSpace.operatorExpRadius n)
    (h : NormedSpace.exp (continuousAdjoint x) = 1) : x ∈ center ℝ L :=
  (continuousAdjoint_eq_zero_iff x).mp
    ((InnerProductSpace.exp_eq_one_iff_of_norm_lt_operatorExpRadius hdim
      ((norm_continuousAdjoint_le hκ hbracket x).trans_lt hx)).mp h)

end LieAlgebra
