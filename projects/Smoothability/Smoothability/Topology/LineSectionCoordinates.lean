/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Topology.VectorBundle.Smul

/-! # Fibre coordinates normalized by a nonzero section of a line bundle -/

public section
noncomputable section

open Bundle

namespace Smoothability

variable {K B F : Type*} [NontriviallyNormedField K] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace K F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module K (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle K F E]
variable (e₀ : F ≃L[K] K) (s : ∀ x, E x) (hs : ∀ x, s x ≠ 0)

/-- The actual fibre chart followed by the specified one-dimensional model coordinate. -/
@[expose] def lineFiberCoordinate (x : B) : E x ≃L[K] K :=
  (VectorBundle.continuousLinearEquivAt K F E x).trans e₀

include hs

/-- The chosen section has nonzero coordinate in every original fibre chart. -/
theorem lineFiberCoordinate_section_ne_zero (x : B) : lineFiberCoordinate e₀ x (s x) ≠ 0 :=
  (lineFiberCoordinate e₀ x).map_ne_zero_iff.mpr (hs x)

/-- The unique fibre coordinate in which the actual nonzero section has value one. -/
@[expose] def lineSectionFiberEquiv (x : B) : E x ≃L[K] K where
  toFun v := lineFiberCoordinate e₀ x v / lineFiberCoordinate e₀ x (s x)
  invFun a := a • s x
  left_inv v := by
    apply (lineFiberCoordinate e₀ x).injective
    rw [map_smul]
    exact div_mul_cancel₀ _ (lineFiberCoordinate_section_ne_zero e₀ s hs x)
  right_inv a := by
    change lineFiberCoordinate e₀ x (a • s x) / lineFiberCoordinate e₀ x (s x) = a
    rw [map_smul]
    exact mul_div_cancel_right₀ a (lineFiberCoordinate_section_ne_zero e₀ s hs x)
  map_add' v w := by rw [map_add, add_div]
  map_smul' a v := by
    rw [map_smul]
    exact mul_div_assoc a _ _
  continuous_toFun := (lineFiberCoordinate e₀ x).continuous.div_const _
  continuous_invFun := by
    have h : (fun a : K => a • s x) =
        (fun a : K => (lineFiberCoordinate e₀ x).symm
          (a * lineFiberCoordinate e₀ x (s x))) := by
      funext a
      apply (lineFiberCoordinate e₀ x).injective
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [h]
    exact (lineFiberCoordinate e₀ x).symm.continuous.comp
      (continuous_id.mul continuous_const)

/-- The inverse normalized fibre coordinate is scalar multiplication of the original section. -/
theorem lineSectionFiberEquiv_symm_apply (x : B) (a : K) :
    (lineSectionFiberEquiv e₀ s hs x).symm a = a • s x := rfl

/-- Normalized fibre coordinates reconstruct every original vector. -/
theorem lineSectionFiberEquiv_smul_section (x : B) (v : E x) :
    lineSectionFiberEquiv e₀ s hs x v • s x = v :=
  (lineSectionFiberEquiv e₀ s hs x).symm_apply_apply v

/-- On any valid original linear bundle chart, the normalized coefficient is the ratio of
that vector's coordinate to the section's coordinate. -/
theorem lineSectionFiberEquiv_chart (e : Trivialization F (π F E)) [e.IsLinear K]
    (x : B) (hx : x ∈ e.baseSet) (v : E x) :
    lineSectionFiberEquiv e₀ s hs x v = e₀ (e ⟨x, v⟩).2 / e₀ (e ⟨x, s x⟩).2 := by
  let L := (e.continuousLinearEquivAt K x hx).trans e₀
  have hn : L (s x) ≠ 0 := L.map_ne_zero_iff.mpr (hs x)
  apply (eq_div_iff hn).mpr
  have h := congrArg L (lineSectionFiberEquiv_smul_section e₀ s hs x v)
  rw [map_smul] at h
  exact h

end Smoothability
