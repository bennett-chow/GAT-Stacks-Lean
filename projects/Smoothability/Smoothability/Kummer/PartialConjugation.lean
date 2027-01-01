/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Gluing
public import Mathlib.Topology.Homeomorph.Quotient

/-! # Partial complex conjugation on the actual regular Kummer piece -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- Conjugation of the first complex coordinate only, on the original vector space. -/
@[expose] def vectorPartialConjugation : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun z := (star z.1, z.2)
  invFun z := (star z.1, z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.star.prodMk continuous_snd
  continuous_invFun := continuous_fst.star.prodMk continuous_snd

@[simp] theorem vectorPartialConjugation_neg (z : ℂ × ℂ) :
    vectorPartialConjugation (-z) = -vectorPartialConjugation z := by
  ext <;> simp [vectorPartialConjugation]

@[simp] theorem vectorPartialConjugation_norm (z : ℂ × ℂ) :
    ‖vectorPartialConjugation z‖ = ‖z‖ := by
  simp [vectorPartialConjugation, Prod.norm_def]

/-- The same reflection on the four original circle coordinates of the square torus. -/
@[expose] def torusPartialConjugation : Torus ≃ₜ Torus where
  toFun x := ((x.1.1, -x.1.2), x.2)
  invFun x := ((x.1.1, -x.1.2), x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := (continuous_fst.fst.prodMk continuous_fst.snd.neg).prodMk continuous_snd
  continuous_invFun := (continuous_fst.fst.prodMk continuous_fst.snd.neg).prodMk continuous_snd

@[simp] theorem torusPartialConjugation_add (x y : Torus) :
    torusPartialConjugation (x + y) = torusPartialConjugation x + torusPartialConjugation y := by
  ext <;> simp [torusPartialConjugation, add_comm]

@[simp] theorem torusPartialConjugation_neg (x : Torus) :
    torusPartialConjugation (-x) = -torusPartialConjugation x := by
  ext <;> simp [torusPartialConjugation]

/-- Partial conjugation descends through the actual lattice quotient. -/
theorem torusPartialConjugation_projection (z : ℂ × ℂ) :
    torusPartialConjugation (torusProjection z) =
      torusProjection (vectorPartialConjugation z) := by
  ext <;> simp [torusPartialConjugation, torusProjection, complexPeriodMap,
    vectorPartialConjugation]

/-- Every one of the sixteen original singular centres is fixed individually. -/
@[simp] theorem torusPartialConjugation_fixedPoint (i : TorusFixedIndex) :
    torusPartialConjugation (torusFixedPoint i) = torusFixedPoint i := by
  change ((periodFixedPoint i.1.1, -periodFixedPoint i.1.2), _) = _
  rw [periodFixedPoint_fixed]
  rfl

/-- The induced homeomorphism of the actual singular torus quotient. -/
@[expose] def quotientPartialConjugation : TorusQuotient ≃ₜ TorusQuotient :=
  Homeomorph.Quotient.congr torusPartialConjugation fun x y => by
    rw [torus_orbitRel_iff, torus_orbitRel_iff, ← torusPartialConjugation_neg]
    exact or_congr torusPartialConjugation.injective.eq_iff.symm
      torusPartialConjugation.injective.eq_iff.symm

@[simp] theorem quotientPartialConjugation_mk (x : Torus) :
    quotientPartialConjugation (torusQuotientMk x) =
      torusQuotientMk (torusPartialConjugation x) := rfl

@[simp] theorem quotientPartialConjugation_singular (i : TorusFixedIndex) :
    quotientPartialConjugation (torusSingularPoint i) = torusSingularPoint i := by
  change torusQuotientMk (torusPartialConjugation (torusFixedPoint i)) = _
  rw [torusPartialConjugation_fixedPoint]
  rfl

/-- The induced homeomorphism of the original antipodal vector quotient. -/
@[expose] def antipodalPartialConjugation : AntipodalQuotient ≃ₜ AntipodalQuotient :=
  Homeomorph.Quotient.congr vectorPartialConjugation fun x y => by
    rw [antipodal_orbitRel_iff, antipodal_orbitRel_iff, ← vectorPartialConjugation_neg]
    exact or_congr vectorPartialConjugation.injective.eq_iff.symm
      vectorPartialConjugation.injective.eq_iff.symm

@[simp] theorem antipodalPartialConjugation_norm (x : AntipodalQuotient) :
    antipodalNorm (antipodalPartialConjugation x) = antipodalNorm x := by
  induction x using Quotient.inductionOn with
  | h z => exact vectorPartialConjugation_norm z

/-- The actual singular neighbourhood maps commute with partial conjugation. -/
theorem quotientPartialConjugation_localChart (i : TorusFixedIndex) (x : AntipodalQuotient) :
    quotientPartialConjugation (localTorusQuotientMap i x) =
      localTorusQuotientMap i (antipodalPartialConjugation x) := by
  induction x using Quotient.inductionOn with
  | h z =>
    change torusQuotientMk (torusPartialConjugation (torusFixedPoint i + torusProjection z)) = _
    rw [torusPartialConjugation_add, torusPartialConjugation_fixedPoint,
      torusPartialConjugation_projection]
    rfl

@[simp] theorem antipodalPartialConjugation_vertex :
    antipodalPartialConjugation antipodalVertex = antipodalVertex := by
  change Quotient.mk _ (vectorPartialConjugation 0) = Quotient.mk _ 0
  congr 1
  ext <;> simp [vectorPartialConjugation]

/-- Partial conjugation preserves the actual quarter-unit punctured model ball. -/
@[expose] def singularModelPartialConjugation : singularModelRegular ≃ₜ singularModelRegular :=
  (antipodalPartialConjugation.subtype (fun x => by
    change antipodalNorm x < 1 / 4 ↔ antipodalNorm (antipodalPartialConjugation x) < 1 / 4
    rw [antipodalPartialConjugation_norm])).subtype fun x => by
      change x.1 ≠ antipodalVertex ↔ antipodalPartialConjugation x.1 ≠ antipodalVertex
      constructor
      · intro hx h
        exact hx (antipodalPartialConjugation.injective
          (h.trans antipodalPartialConjugation_vertex.symm))
      · intro hx h
        exact hx ((congrArg antipodalPartialConjugation h).trans
          antipodalPartialConjugation_vertex)

/-- Partial conjugation of the regular quotient, preserving its actual subspace topology. -/
@[expose] def regularPartialConjugation : FreeTorusQuotient ≃ₜ FreeTorusQuotient :=
  freeTorusQuotientHomeomorph.trans
    ((quotientPartialConjugation.subtype (fun x => by
      change x ∉ range torusSingularPoint ↔ quotientPartialConjugation x ∉ range torusSingularPoint
      constructor
      · intro hx ⟨i, hi⟩
        exact hx ⟨i, quotientPartialConjugation.injective
          ((quotientPartialConjugation_singular i).trans hi)⟩
      · intro hx ⟨i, hi⟩
        exact hx ⟨i, (quotientPartialConjugation_singular i).symm.trans
          (congrArg quotientPartialConjugation hi)⟩)).trans freeTorusQuotientHomeomorph.symm)

/-- The new symmetry is induced by the original quotient map. -/
theorem regularPartialConjugation_inclusion (x : FreeTorusQuotient) :
    freeTorusQuotientInclusion (regularPartialConjugation x) =
      quotientPartialConjugation (freeTorusQuotientInclusion x) :=
  congrArg Subtype.val (freeTorusQuotientHomeomorph.apply_symm_apply _)

/-- Partial conjugation is compatible with every actual punctured singular chart. -/
theorem regularPartialConjugation_singularRegularChart (i : TorusFixedIndex)
    (x : singularModelRegular) :
    regularPartialConjugation (singularRegularChart i x) =
      singularRegularChart i (singularModelPartialConjugation x) := by
  apply freeTorusQuotientInclusion_injective
  rw [regularPartialConjugation_inclusion, freeTorusQuotientInclusion_singularRegularChart,
    freeTorusQuotientInclusion_singularRegularChart]
  exact quotientPartialConjugation_localChart i x.1.1

/-- The original attachment open set consists exactly of the punctured singular charts. -/
theorem mem_freeAttachmentOpen_iff (x : FreeTorusQuotient) :
    x ∈ freeAttachmentOpen ↔ ∃ (i : TorusFixedIndex) (y : singularModelRegular),
      singularRegularChart i y = x := by
  constructor
  · rintro ⟨⟨i, a⟩, ha⟩
    exact ⟨i, resolutionBallRegularHomeomorph a, ha⟩
  · rintro ⟨i, y, rfl⟩
    refine ⟨⟨i, resolutionBallRegularHomeomorph.symm y⟩, ?_⟩
    change singularRegularChart i (resolutionBallRegularHomeomorph
      (resolutionBallRegularHomeomorph.symm y)) = _
    rw [resolutionBallRegularHomeomorph.apply_symm_apply]

/-- The actual regular symmetry preserves the original overlap, so it acts on the relative pair. -/
theorem regularPartialConjugation_mem_overlap_iff (x : FreeTorusQuotient) :
    regularPartialConjugation x ∈ freeAttachmentOpen ↔ x ∈ freeAttachmentOpen := by
  rw [mem_freeAttachmentOpen_iff, mem_freeAttachmentOpen_iff]
  constructor
  · rintro ⟨i, y, hy⟩
    refine ⟨i, singularModelPartialConjugation.symm y, regularPartialConjugation.injective ?_⟩
    rw [regularPartialConjugation_singularRegularChart,
      singularModelPartialConjugation.apply_symm_apply, hy]
  · rintro ⟨i, y, rfl⟩
    exact ⟨i, singularModelPartialConjugation y,
      (regularPartialConjugation_singularRegularChart i y).symm⟩

end Smoothability.Kummer
