/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

/-!
# Splitting a unimodular summand from an overlattice

If `C` is unimodular, every integral overlattice of `C ⊥ L` with the same
ambient rational form is literally `C ⊥ R` for an overlattice `R` of `L`.
The right factor is the intersection with the second rational summand; no
cancellation theorem and no signature hypothesis is used.
-/

public section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- An orthogonal sum is unimodular exactly when both summands are unimodular. -/
theorem isUnimodular_orthogonalSum_iff (C : IntegralLattice V) (L : IntegralLattice W) :
    (C.orthogonalSum L).IsUnimodular ↔ C.IsUnimodular ∧ L.IsUnimodular := by
  simp only [isUnimodular_def, orthogonalSum_carrier, dualCarrier_orthogonalSum]
  constructor
  · intro h
    constructor
    · ext x
      have hm := congrArg (fun P : Submodule ℤ (V × W) => (x, 0) ∈ P) h
      simpa only [Submodule.mem_prod, Submodule.zero_mem, and_true] using Iff.of_eq hm
    · ext y
      have hm := congrArg (fun P : Submodule ℤ (V × W) => (0, y) ∈ P) h
      simpa only [Submodule.mem_prod, Submodule.zero_mem, true_and] using Iff.of_eq hm
  · rintro ⟨hC, hL⟩
    rw [hC, hL]

variable (C : IntegralLattice V) (L : IntegralLattice W) (N : IntegralLattice (V × W))
variable (hform : N.form = (C.orthogonalSum L).form)
variable (hle : (C.orthogonalSum L).carrier ≤ N.carrier) (hC : C.IsUnimodular)

include hform hle hC

private theorem fst_mem_carrier_of_overlattice {x : V × W} (hx : x ∈ N.carrier) :
    x.1 ∈ C.carrier := by
  rw [C.isUnimodular_def.mp hC]
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  have hyn : (y, 0) ∈ N.carrier := hle (by
    rw [orthogonalSum_carrier, Submodule.mem_prod]
    exact ⟨hy, L.carrier.zero_mem⟩)
  have h := N.le_dual hx (y, 0) hyn
  simpa only [hform, orthogonalSum_form, orthogonalSumForm_apply,
    LinearMap.map_zero, add_zero] using h

private theorem inr_mem_carrier_of_overlattice {x : V × W} (hx : x ∈ N.carrier) :
    (0, x.2) ∈ N.carrier := by
  have hxn : (x.1, 0) ∈ N.carrier := hle (by
    rw [orthogonalSum_carrier, Submodule.mem_prod]
    exact ⟨fst_mem_carrier_of_overlattice C L N hform hle hC (x := x) hx, L.carrier.zero_mem⟩)
  have heq : x - (x.1, 0) = (0, x.2) := by ext <;> simp
  simpa only [heq] using N.carrier.sub_mem hx hxn

private theorem right_comap_eq_map :
    N.carrier.comap (LinearMap.inr ℤ V W) = N.carrier.map (LinearMap.snd ℤ V W) := by
  ext y
  constructor
  · intro hy
    exact ⟨(0, y), hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact inr_mem_carrier_of_overlattice C L N hform hle hC hx

/-- The right factor of an overlattice with a unimodular left summand.
Its carrier is the literal intersection with the second rational summand. -/
noncomputable def overlatticeRightFactor : IntegralLattice W := by
  let S := N.carrier.comap (LinearMap.inr ℤ V W)
  have hS : S.IsLattice ℚ := by
    rw [show S = N.carrier.map (LinearMap.snd ℤ V W) from
      right_comap_eq_map C L N hform hle hC]
    exact Submodule.isLattice_map N.carrier (LinearMap.snd ℚ V W) LinearMap.snd_surjective
  letI := hS
  apply IntegralLattice.ofSubmodule S L.form L.isSymm
  intro x hx
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  change (0, x) ∈ N.carrier at hx
  change (0, y) ∈ N.carrier at hy
  have h := N.le_dual hx (0, y) hy
  simpa only [hform, orthogonalSum_form, orthogonalSumForm_apply,
    LinearMap.map_zero, LinearMap.zero_apply, zero_add] using h

@[simp]
theorem overlatticeRightFactor_carrier :
    (overlatticeRightFactor C L N hform hle hC).carrier =
      N.carrier.comap (LinearMap.inr ℤ V W) := by
  rw [overlatticeRightFactor, ofSubmodule_carrier]

@[simp]
theorem overlatticeRightFactor_form :
    (overlatticeRightFactor C L N hform hle hC).form = L.form := by
  rw [overlatticeRightFactor, ofSubmodule_form]

/-- The original right lattice lies in the new right factor. -/
theorem carrier_le_overlatticeRightFactor :
    L.carrier ≤ (overlatticeRightFactor C L N hform hle hC).carrier := by
  rw [overlatticeRightFactor_carrier]
  intro y hy
  exact hle (by
    rw [orthogonalSum_carrier, Submodule.mem_prod]
    exact ⟨C.carrier.zero_mem, hy⟩)

/-- A unimodular summand splits off literally from every integral overlattice
of the orthogonal sum, preserving the ambient carrier and form. -/
theorem orthogonalSum_overlatticeRightFactor :
    C.orthogonalSum (overlatticeRightFactor C L N hform hle hC) = N := by
  apply IntegralLattice.ext
  · rw [orthogonalSum_carrier, overlatticeRightFactor_carrier]
    ext x
    constructor
    · rintro ⟨hx, hy⟩
      have hxn : (x.1, 0) ∈ N.carrier := hle (by
        rw [orthogonalSum_carrier, Submodule.mem_prod]
        exact ⟨hx, L.carrier.zero_mem⟩)
      simpa using N.carrier.add_mem hxn hy
    · intro hx
      exact ⟨fst_mem_carrier_of_overlattice C L N hform hle hC (x := x) hx,
        inr_mem_carrier_of_overlattice C L N hform hle hC hx⟩
  · rw [hform, orthogonalSum_form, orthogonalSum_form]
    apply LinearMap.ext₂
    intro x y
    simp only [orthogonalSumForm_apply, overlatticeRightFactor_form]

/-- The right factor of an even overlattice is even. -/
theorem isEven_overlatticeRightFactor (hN : N.IsEven) :
    (overlatticeRightFactor C L N hform hle hC).IsEven :=
  ((C.isEven_orthogonalSum_iff _).mp
    ((orthogonalSum_overlatticeRightFactor C L N hform hle hC).symm ▸ hN)).2

/-- The right factor of a unimodular overlattice is unimodular. -/
theorem isUnimodular_overlatticeRightFactor (hN : N.IsUnimodular) :
    (overlatticeRightFactor C L N hform hle hC).IsUnimodular :=
  ((isUnimodular_orthogonalSum_iff C _).mp
    ((orthogonalSum_overlatticeRightFactor C L N hform hle hC).symm ▸ hN)).2

end TauCeti.IntegralLattice
