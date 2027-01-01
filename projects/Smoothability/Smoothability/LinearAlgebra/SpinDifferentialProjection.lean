/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.SpinDifferentialChirality
public import Smoothability.LinearAlgebra.PositiveSpinChiralSplitting

/-! # The original Spin differential commutes with the original chiral projections

Both original chirality summands are preserved by the existing differential.
Their canonical complementary projections therefore commute with it. No new
restricted differential, representation, or connection is introduced.
-/

public section
noncomputable section

open scoped Matrix Matrix.Norms.Operator Manifold
open TauCeti TauCeti.CliffordAlgebra

namespace Smoothability.PositiveCliffordQuaternionic

attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "Q₄" => realCliffordForm 4 0
local notation "S" => Fin 4 → ℂ
local notation "SpinRange" => MonoidHom.range (spinGroup.toUnits (Q := Q₄))
local notation "SpinModel" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "SpinI" => 𝓘(ℝ, SpinModel)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

/-- The actual Spin differential commutes with the canonical positive projection
inside the original full spinor space. -/
theorem spinLinearRepresentationDifferential_positiveChiralProjection
    (A : TangentSpace SpinI (1 : SpinRange)) (ψ : S) :
    spinLinearRepresentationDifferential A (positiveChiralProjection ψ : S) =
      (positiveChiralProjection (spinLinearRepresentationDifferential A ψ) : S) := by
  let D := spinLinearRepresentationDifferential A
  let p : E(1) := ⟨D (positiveChiralProjection ψ : S),
    spinLinearRepresentationDifferential_mem_chirality_eigenspace A 1
      (positiveChiralProjection ψ : S) (positiveChiralProjection ψ).property⟩
  let n : E(-1) := ⟨D (negativeChiralProjection ψ : S),
    spinLinearRepresentationDifferential_mem_chirality_eigenspace A (-1)
      (negativeChiralProjection ψ : S) (negativeChiralProjection ψ).property⟩
  have h := congrArg (fun z : S => positiveChiralProjection (D z))
    (chiralProjections_add ψ)
  simp only [map_add] at h
  change positiveChiralProjection (p : S) + positiveChiralProjection (n : S) =
    positiveChiralProjection (D ψ) at h
  rw [positiveChiralProjection_self, positiveChiralProjection_negative, add_zero] at h
  exact congrArg (fun z : E(1) => (z : S)) h

/-- The actual Spin differential commutes with the canonical negative projection
inside the original full spinor space. -/
theorem spinLinearRepresentationDifferential_negativeChiralProjection
    (A : TangentSpace SpinI (1 : SpinRange)) (ψ : S) :
    spinLinearRepresentationDifferential A (negativeChiralProjection ψ : S) =
      (negativeChiralProjection (spinLinearRepresentationDifferential A ψ) : S) := by
  let D := spinLinearRepresentationDifferential A
  let p : E(1) := ⟨D (positiveChiralProjection ψ : S),
    spinLinearRepresentationDifferential_mem_chirality_eigenspace A 1
      (positiveChiralProjection ψ : S) (positiveChiralProjection ψ).property⟩
  let n : E(-1) := ⟨D (negativeChiralProjection ψ : S),
    spinLinearRepresentationDifferential_mem_chirality_eigenspace A (-1)
      (negativeChiralProjection ψ : S) (negativeChiralProjection ψ).property⟩
  have h := congrArg (fun z : S => negativeChiralProjection (D z))
    (chiralProjections_add ψ)
  simp only [map_add] at h
  change negativeChiralProjection (p : S) + negativeChiralProjection (n : S) =
    negativeChiralProjection (D ψ) at h
  rw [negativeChiralProjection_positive, negativeChiralProjection_self, zero_add] at h
  exact congrArg (fun z : E(-1) => (z : S)) h

end Smoothability.PositiveCliffordQuaternionic
