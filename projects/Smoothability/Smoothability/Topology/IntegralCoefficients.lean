/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! # Tensor multiplication for the actual integral singular coefficient object -/

public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory DifferentialGeometry.Topology
open scoped TensorProduct
namespace Smoothability

/-- Multiplication identifies the tensor square of integral coefficients
with integral coefficients. -/
def integralCoefficientTensorIso :
    (integralSingularCoefficients ⊗ integralSingularCoefficients) ≅
      (integralSingularCoefficients : ModuleCat.{0} ℤ) :=
  ((TensorProduct.congr (ULift.moduleEquiv : integralSingularCoefficients ≃ₗ[ℤ] ℤ)
    (ULift.moduleEquiv : integralSingularCoefficients ≃ₗ[ℤ] ℤ)).trans
      ((TensorProduct.lid ℤ ℤ).trans ULift.moduleEquiv.symm)).toModuleIso

end Smoothability
