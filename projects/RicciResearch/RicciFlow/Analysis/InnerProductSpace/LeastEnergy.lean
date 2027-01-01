/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Variational potentials and least energy

The gradient operator may take values in a larger Hilbert space of velocities.
Coercivity constructs the potential; the weak equation makes its gradient the
unique velocity of least norm. This is an analytic dependency of the weighted
Poisson and transport arguments, not a substitute for their manifold realization.
-/

noncomputable section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace RicciFlow.Analysis

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The Dirichlet form associated with a continuous linear gradient operator. -/
def gradientEnergyForm (D : V →L[ℝ] W) : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp D D

@[simp] theorem gradientEnergyForm_apply (D : V →L[ℝ] W) (u v : V) :
    gradientEnergyForm D u v = ⟪D u, D v⟫_ℝ := rfl

variable [CompleteSpace V]

/-- The actual potential obtained by the Lax--Milgram inverse. -/
def variationalPotential (D : V →L[ℝ] W) (hD : IsCoercive (gradientEnergyForm D)) :
    StrongDual ℝ V →L[ℝ] V :=
  hD.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The constructed potential satisfies the weak equation for every test vector. -/
theorem variationalPotential_weak (D : V →L[ℝ] W)
    (hD : IsCoercive (gradientEnergyForm D)) (ℓ : StrongDual ℝ V) (u : V) :
    ⟪D (variationalPotential D hD ℓ), D u⟫_ℝ = ℓ u := by
  change gradientEnergyForm D (variationalPotential D hD ℓ) u = ℓ u
  rw [← hD.continuousLinearEquivOfBilin_apply]
  change ⟪hD.continuousLinearEquivOfBilin
    (hD.continuousLinearEquivOfBilin.symm ((toDual ℝ V).symm ℓ)), u⟫_ℝ = ℓ u
  rw [hD.continuousLinearEquivOfBilin.apply_symm_apply, toDual_symm_apply]

/-- Every velocity satisfying the same weak equation has this orthogonal energy split. -/
theorem variationalPotential_pythagoras (D : V →L[ℝ] W)
    (hD : IsCoercive (gradientEnergyForm D)) (ℓ : StrongDual ℝ V) (Z : W)
    (hZ : ∀ u : V, ⟪Z, D u⟫_ℝ = ℓ u) :
    ‖Z‖ ^ 2 = ‖D (variationalPotential D hD ℓ)‖ ^ 2 +
      ‖Z - D (variationalPotential D hD ℓ)‖ ^ 2 := by
  have horth : ⟪Z - D (variationalPotential D hD ℓ),
      D (variationalPotential D hD ℓ)⟫_ℝ = 0 := by
    rw [inner_sub_left, hZ, variationalPotential_weak, sub_self]
  have hnorm := norm_add_sq_real (Z - D (variationalPotential D hD ℓ))
    (D (variationalPotential D hD ℓ))
  rw [sub_add_cancel, horth, mul_zero, add_zero] at hnorm
  linarith

/-- Equality with the minimum energy occurs exactly at the constructed gradient. -/
theorem variationalPotential_minimizer (D : V →L[ℝ] W)
    (hD : IsCoercive (gradientEnergyForm D)) (ℓ : StrongDual ℝ V) (Z : W)
    (hZ : ∀ u : V, ⟪Z, D u⟫_ℝ = ℓ u) :
    ‖D (variationalPotential D hD ℓ)‖ ^ 2 ≤ ‖Z‖ ^ 2 ∧
      (‖Z‖ ^ 2 = ‖D (variationalPotential D hD ℓ)‖ ^ 2 ↔
        Z = D (variationalPotential D hD ℓ)) := by
  have he := variationalPotential_pythagoras D hD ℓ Z hZ
  constructor
  · nlinarith [sq_nonneg ‖Z - D (variationalPotential D hD ℓ)‖]
  · constructor
    · intro h
      have hz : ‖Z - D (variationalPotential D hD ℓ)‖ ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    · rintro rfl
      rfl

/-- Uniqueness of the potential follows from coercivity, with no uniqueness assumption. -/
theorem variationalPotential_unique (D : V →L[ℝ] W)
    (hD : IsCoercive (gradientEnergyForm D)) (ℓ : StrongDual ℝ V) (v : V)
    (hv : ∀ u : V, ⟪D v, D u⟫_ℝ = ℓ u) :
    v = variationalPotential D hD ℓ := by
  apply hD.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro u
  rw [hD.continuousLinearEquivOfBilin_apply,
    hD.continuousLinearEquivOfBilin_apply]
  exact (hv u).trans (variationalPotential_weak D hD ℓ u).symm

end RicciFlow.Analysis
