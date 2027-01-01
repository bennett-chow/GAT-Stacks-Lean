/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LocalHomeomorphProduct
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real

/-! # The actual square complex two-torus -/

public section
noncomputable section

open Topology

namespace Smoothability.Kummer

/-- A real circle with period one and its original quotient topology. -/
abbrev PeriodCircle := AddCircle (1 : ℝ)

/-- The complex torus with lattice `(ℤ + iℤ)²`, represented by its four real
circle coordinates. No manifold or homology property is built into the carrier. -/
abbrev Torus := (PeriodCircle × PeriodCircle) × (PeriodCircle × PeriodCircle)

/-- Quotient of one complex coordinate by its integer real and imaginary periods. -/
@[expose] def complexPeriodMap : ℂ →+ PeriodCircle × PeriodCircle where
  toFun z := (z.re, z.im)
  map_zero' := by simp
  map_add' z w := by simp [Complex.add_re, Complex.add_im]

theorem complexPeriodMap_surjective : Function.Surjective complexPeriodMap := by
  rintro ⟨x, y⟩
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    induction y using QuotientAddGroup.induction_on with
    | H y => exact ⟨⟨x, y⟩, rfl⟩

theorem isLocalHomeomorph_complexPeriodMap : IsLocalHomeomorph complexPeriodMap :=
  (isLocalHomeomorph_prodMap (AddCircle.isLocalHomeomorph_coe (1 : ℝ))
    (AddCircle.isLocalHomeomorph_coe (1 : ℝ))).comp
      Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding.isLocalHomeomorph

/-- The original lattice quotient map from complex affine two-space. -/
@[expose] def torusProjection : (ℂ × ℂ) →+ Torus :=
  complexPeriodMap.prodMap complexPeriodMap

theorem torusProjection_surjective : Function.Surjective torusProjection :=
  complexPeriodMap_surjective.prodMap complexPeriodMap_surjective

theorem isLocalHomeomorph_torusProjection : IsLocalHomeomorph torusProjection :=
  isLocalHomeomorph_prodMap isLocalHomeomorph_complexPeriodMap
    isLocalHomeomorph_complexPeriodMap

@[fun_prop]
theorem continuous_torusProjection : Continuous torusProjection :=
  isLocalHomeomorph_torusProjection.continuous

end Smoothability.Kummer
