/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorCalculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The coercive square-energy inequality for an actual scalar equation -/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- For the actual equation `L u = c₀ * u`, ellipticity and an upper bound on
the potential give the coercive square-energy inequality. Signed solutions and
the zero solution are included; no division by the solution is used. -/
theorem cylinderOperator_sq_le_of_equation
    (a b : ℝ) (e : OrthonormalBasis ι ℝ E)
    (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E → ℝ) (t : ℝ) (x : E) (ell c₀ K : ℝ)
    (hut : DifferentiableWithinAt ℝ (fun s => u s x) (Icc a b) t)
    (hu : ContDiffAt ℝ 2 (u t) x)
    (hell : ∀ z : ι → ℝ, ell * (∑ i, z i ^ 2) ≤
      ∑ i, ∑ j, A t x i j * z i * z j)
    (heq : cylinderOperator a b e A drift u t x = c₀ * u t x)
    (hpotential : c₀ ≤ K) :
    cylinderOperator a b e A drift (fun s y => u s y ^ 2) t x ≤
      -2 * ell * ‖fderiv ℝ (u t) x‖ ^ 2 + 2 * K * u t x ^ 2 := by
  rw [cylinderOperator_sq a b e A drift u t x hut hu, heq, e.norm_dual]
  have h := hell (fun i => fderiv ℝ (u t) x (e i))
  have hp := mul_le_mul_of_nonneg_right hpotential (sq_nonneg (u t x))
  nlinarith

end RicciFlow.Analysis.Parabolic.LocalCylinder
