/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveCliffordQuaternionic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Actual positive Spin covariance and continuity

Apply the direct representation to the original Clifford conjugation equation.
Cancellation uses the genuine Spin identity `star(s) * s = 1`; no identification
of Clifford star with matrix adjoint is made. The projected vector action is
exactly the double-cover projection appearing in `TangentSpinLift.projects`.

Continuity uses the original real module topology on the Clifford algebra and
the inherited Spin subtype topology. Both actual spinor-action directions are
jointly continuous. No smoothness or metric-isometry conclusion is asserted.
-/

public section
noncomputable section

open scoped Matrix

namespace Smoothability.PositiveCliffordQuaternionic

local notation "Vector" => Fin 4 → ℝ
local notation "Spinor" => Fin 4 → ℂ
local notation "SpinMatrix" => Matrix (Fin 4) (Fin 4) ℂ

local notation "Q" => TauCeti.realCliffordForm 4 0

/-- Covariance is derived from conjugation in the original positive Clifford algebra. -/
theorem spinRepresentation_covariance (s : spinGroup Q) (v : Vector) :
    spinRepresentation s * symbol v = symbol (s • v) * spinRepresentation s := by
  have hconj : symbol (s • v) =
      representation (s : CliffordAlgebra Q) * symbol v *
        representation (star (s : CliffordAlgebra Q)) := by
    rw [CliffordAlgebra.spinGroup_smul_apply]
    simpa only [map_mul, representation_ι] using
      congrArg representation (CliffordAlgebra.ι_spinVectorAction_apply Q s v)
  have hinv : representation (star (s : CliffordAlgebra Q)) *
      representation (s : CliffordAlgebra Q) = 1 := by
    rw [← map_mul, spinGroup.star_mul_self_of_mem s.property, map_one]
  change representation (s : CliffordAlgebra Q) * symbol v =
    symbol (s • v) * representation (s : CliffordAlgebra Q)
  simp only [hconj, mul_assoc, hinv, mul_one]

/-- The exact projection used by original tangent Spin transitions acts by `s • v`. -/
theorem spinProjection_apply (s : spinGroup Q) (v : Vector) :
    (((CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom s :
      Vector ≃ₗ[ℝ] Vector) v) = s • v := by
  rw [CliffordAlgebra.realCliffordSpinDoubleCoverZero_rightHom,
    CliffordAlgebra.coe_spinToSpecialOrthogonal_apply, CliffordAlgebra.spinGroup_smul_apply]

/-- Covariance with the literal positive double-cover projection, with its original direction. -/
theorem spinRepresentation_projection_covariance (s : spinGroup Q) (v : Vector) :
    spinRepresentation s * symbol v =
      symbol (((CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom s :
        Vector ≃ₗ[ℝ] Vector) v) * spinRepresentation s := by
  rw [spinProjection_apply]
  exact spinRepresentation_covariance s v

/-- The actual group inverse supplies a right inverse matrix, without an adjoint claim. -/
theorem spinRepresentation_mul_inverse (s : spinGroup Q) :
    spinRepresentation s * spinRepresentation s⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- The same original inverse supplies the left inverse matrix. -/
theorem spinRepresentation_inverse_mul (s : spinGroup Q) :
    spinRepresentation s⁻¹ * spinRepresentation s = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

/-- The original quaternionic symmetry is continuous on the original complex spinor space. -/
theorem continuous_quaternionic : Continuous quaternionic := by
  let J : Spinor →ₗ[ℝ] Spinor :=
    { toFun := quaternionic
      map_add' := quaternionic.map_add
      map_smul' := quaternionic_real_smul }
  exact J.continuous_of_finiteDimensional

/-- The real-linear Clifford representation is continuous in its original module topology. -/
theorem continuous_representation : Continuous representation :=
  representation.toLinearMap.continuous_of_finiteDimensional

/-- Restriction uses the actual Spin subtype topology, without replacing its carrier. -/
theorem continuous_spinRepresentation : Continuous spinRepresentation :=
  continuous_representation.comp continuous_subtype_val

/-- The actual matrix representation bundled with its proved continuity. -/
@[expose] def spinContinuousRepresentation : spinGroup Q →ₜ* SpinMatrix :=
  ⟨spinRepresentation, continuous_spinRepresentation⟩

/-- The bundled continuous map is precisely the original algebraic restriction. -/
theorem spinContinuousRepresentation_apply (s : spinGroup Q) :
    spinContinuousRepresentation s = spinRepresentation s := rfl

/-- Actual matrix evaluation is jointly continuous in the Spin element and original spinor. -/
theorem continuous_spinorAction :
    Continuous (fun p : spinGroup Q × Spinor => spinRepresentation p.1 *ᵥ p.2) :=
  (continuous_spinRepresentation.comp continuous_fst).matrix_mulVec continuous_snd

/-- Inverse evaluation is jointly continuous for the genuine original group inverse. -/
theorem continuous_inverseSpinorAction :
    Continuous (fun p : spinGroup Q × Spinor => spinRepresentation p.1⁻¹ *ᵥ p.2) :=
  (continuous_spinRepresentation.comp (continuous_inv.comp continuous_fst)).matrix_mulVec
    continuous_snd

end Smoothability.PositiveCliffordQuaternionic
