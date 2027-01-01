/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TotalDegreeTwo
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-! # Removing the vertical part of a degree-one total primitive -/

public section
noncomputable section
open CategoryTheory Limits Preadditive

universe u

namespace Smoothability
variable {R : Type u} [CommRing R]
  (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  (M : ModuleCat.{u} R)

/-- If the first column has zero first cohomology, a degree-one primitive whose differential
has only horizontal degree two can be replaced by a vertical zero-cocycle. -/
theorem exists_vertical_cocycle_primitive
    (hH : IsZero ((ChainComplex.linearYonedaObj (B.X 0) R M).homology 1))
    (b : (B.total (ComplexShape.down ℕ)).X 1 ⟶ M)
    (h02 : B.ιTotal (ComplexShape.down ℕ) 0 2 2 rfl ≫
      (B.total (ComplexShape.down ℕ)).d 2 1 ≫ b = 0)
    (h11 : B.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl ≫
      (B.total (ComplexShape.down ℕ)).d 2 1 ≫ b = 0) :
    ∃ a : (B.X 1).X 0 ⟶ M, (B.X 1).d 1 0 ≫ a = 0 ∧
      (B.d 2 1).f 0 ≫ a = B.ιTotal (ComplexShape.down ℕ) 2 0 2 rfl ≫
        (B.total (ComplexShape.down ℕ)).d 2 1 ≫ b := by
  let b01 := B.ιTotal (ComplexShape.down ℕ) 0 1 1 rfl ≫ b
  let b10 := B.ιTotal (ComplexShape.down ℕ) 1 0 1 rfl ≫ b
  have hv : (B.X 0).d 2 1 ≫ b01 = 0 := (totalBoundary_zero_two B M b).symm.trans h02
  have hm : (B.d 1 0).f 1 ≫ b01 = (B.X 1).d 1 0 ≫ b10 :=
    sub_eq_zero.mp ((totalBoundary_one_one B M b).symm.trans h11)
  let C := ChainComplex.linearYonedaObj (B.X 0) R M
  have he : C.ExactAt 1 := (C.exactAt_iff_isZero_homology 1).mpr hH
  have hex := (C.exactAt_iff' 0 1 2 (by simp) (by simp)).mp he
  obtain ⟨a00, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex b01 hv
  change (B.X 0).X 0 ⟶ M at a00
  change (B.X 0).d 1 0 ≫ a00 = b01 at ha
  refine ⟨b10 - (B.d 1 0).f 0 ≫ a00, ?_, ?_⟩
  · rw [comp_sub, ← Category.assoc _ _ a00, ← (B.d 1 0).comm 1 0, Category.assoc, ha, hm, sub_self]
  · rw [comp_sub, ← Category.assoc _ _ a00, ← HomologicalComplex.comp_f,
      HomologicalComplex.d_comp_d, HomologicalComplex.zero_f, zero_comp, sub_zero]
    exact (totalBoundary_two_zero B M b).symm

end Smoothability
