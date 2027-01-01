/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the projective point maps.
-/
import IncomingEndpointClasses

/-! # Uniqueness of the projective point map

A linear polynomial vanishing on one representative vanishes on the
other. Use the linear equations of the first line to recover every
coordinate of the second representative up to a common scalar.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M : Scheme.{0}} {n : ℕ}

/-- Two maps satisfying the degree-one tests for the same scheme morphism
agree on every complex point, independently of the chosen representatives. -/
theorem atlas_lines_unique (s : M ⟶ Sℂ) (i : M ⟶ Proj (grading n))
    (f g : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        eval (f y).rep P = 0))
    (hg : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        eval (g y).rep P = 0)) :
    f = g := by
  funext y
  let v := (g y).rep
  obtain ⟨b, hb₀⟩ := Function.ne_iff.mp (g y).rep_nonzero
  have hb : v b ≠ 0 := hb₀
  refine (f y).mk_rep.symm.trans (Eq.trans ?_ (g y).mk_rep)
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(v b)⁻¹ * (f y).rep b, ?_⟩
  funext a
  let c := (v b)⁻¹ * v a
  let P := X a - C c * X b
  have hp : P.IsHomogeneous 1 :=
    (isHomogeneous_X ℂ a).sub ((isHomogeneous_X ℂ b).C_mul c)
  have hv : eval v P = 0 := by
    unfold P
    rw [map_sub, map_mul, eval_X, eval_C, eval_X]
    unfold c
    rw [mul_right_comm, inv_mul_cancel₀ hb, one_mul, sub_self]
  have hu := (hf y P hp).mp ((hg y P hp).mpr hv)
  unfold P at hu
  rw [map_sub, map_mul, eval_X, eval_C, eval_X, sub_eq_zero] at hu
  rw [Pi.smul_apply, smul_eq_mul, mul_right_comm]
  exact hu.symm

end MMPCheck.Projective
