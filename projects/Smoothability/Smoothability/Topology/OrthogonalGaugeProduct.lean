/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.Topology.Algebra.QuadraticForm.SpecialOrthogonal
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Product coordinates changed by an actual positive Clifford SO(4) gauge

Continuity uses the existing faithful coordinate inclusion of the original
special orthogonal group. Its matrix action equals its underlying linear action.
-/

public section
noncomputable section

open TauCeti

namespace Smoothability

local notation "V" => Fin 4 → ℝ
local notation "SO" => TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)

/-- The actual positive Clifford special orthogonal group acts jointly
continuously on its original real coordinate space. -/
theorem continuous_specialOrthogonalFour_vectorAction :
    Continuous (fun p : SO × V => (p.1 : V ≃ₗ[ℝ] V) p.2) := by
  let : DecidableEq (Fin 4) := Classical.decEq _
  have hm : Continuous (fun q : SO =>
      ((_root_.QuadraticMap.specialOrthogonalToGeneralLinear
        (realCliffordForm 4 0) q : Matrix.GeneralLinearGroup (Fin 4) ℝ) :
          Matrix (Fin 4) (Fin 4) ℝ)) :=
    Units.continuous_val.comp
      (TauCeti.QuadraticMap.isEmbedding_specialOrthogonalToGeneralLinear
        (realCliffordForm 4 0)).continuous
  apply ((hm.comp continuous_fst).matrix_mulVec continuous_snd).congr
  intro p
  exact _root_.QuadraticMap.specialOrthogonalToGeneralLinear_mulVec
    (realCliffordForm 4 0) p.1 p.2

variable {X : Type*} [TopologicalSpace X]
  (b : C(X, TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)))

/-- A continuous actual SO(4) gauge changes product vector coordinates over
the identity of the base, with the original inverse group element. -/
@[expose] def specialOrthogonalFourGaugeProductHomeomorph : X × V ≃ₜ X × V where
  toFun p := (p.1, (b p.1 : V ≃ₗ[ℝ] V) p.2)
  invFun p := (p.1, ((b p.1)⁻¹ : V ≃ₗ[ℝ] V) p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change (b p.1 : V ≃ₗ[ℝ] V).symm ((b p.1 : V ≃ₗ[ℝ] V) p.2) = p.2
      exact (b p.1 : V ≃ₗ[ℝ] V).symm_apply_apply p.2
  right_inv p := by
    apply Prod.ext
    · rfl
    · change (b p.1 : V ≃ₗ[ℝ] V) ((b p.1 : V ≃ₗ[ℝ] V).symm p.2) = p.2
      exact (b p.1 : V ≃ₗ[ℝ] V).apply_symm_apply p.2
  continuous_toFun := continuous_fst.prodMk
    (continuous_specialOrthogonalFour_vectorAction.comp
      ((b.continuous.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (continuous_specialOrthogonalFour_vectorAction.comp
      ((b.continuous.comp continuous_fst).inv.prodMk continuous_snd))

/-- The forward map uses the original underlying linear equivalence. -/
@[simp]
theorem specialOrthogonalFourGaugeProductHomeomorph_apply (p : X × V) :
    specialOrthogonalFourGaugeProductHomeomorph b p =
      (p.1, (b p.1 : V ≃ₗ[ℝ] V) p.2) := rfl

/-- The inverse uses the original inverse special orthogonal element. -/
@[simp]
theorem specialOrthogonalFourGaugeProductHomeomorph_symm_apply (p : X × V) :
    (specialOrthogonalFourGaugeProductHomeomorph b).symm p =
      (p.1, ((b p.1)⁻¹ : V ≃ₗ[ℝ] V) p.2) := rfl

/-- The gauge homeomorphism lies over the identity of the original base. -/
@[simp]
theorem specialOrthogonalFourGaugeProductHomeomorph_fst (p : X × V) :
    (specialOrthogonalFourGaugeProductHomeomorph b p).1 = p.1 := rfl

/-- The restriction to each fibre preserves vector addition. -/
theorem specialOrthogonalFourGaugeProductHomeomorph_map_add (x : X) (v w : V) :
    (specialOrthogonalFourGaugeProductHomeomorph b (x, v + w)).2 =
      (specialOrthogonalFourGaugeProductHomeomorph b (x, v)).2 +
        (specialOrthogonalFourGaugeProductHomeomorph b (x, w)).2 :=
  (b x : V ≃ₗ[ℝ] V).map_add v w

/-- The restriction to each fibre preserves real scalar multiplication. -/
theorem specialOrthogonalFourGaugeProductHomeomorph_map_smul (x : X) (a : ℝ) (v : V) :
    (specialOrthogonalFourGaugeProductHomeomorph b (x, a • v)).2 =
      a • (specialOrthogonalFourGaugeProductHomeomorph b (x, v)).2 :=
  (b x : V ≃ₗ[ℝ] V).map_smul a v

/-- The gauge homeomorphism preserves and reflects the original nonzero vectors. -/
theorem specialOrthogonalFourGaugeProductHomeomorph_nonzero (p : X × V) :
    (specialOrthogonalFourGaugeProductHomeomorph b p).2 ≠ 0 ↔ p.2 ≠ 0 :=
  (b p.1 : V ≃ₗ[ℝ] V).map_ne_zero_iff

end Smoothability
