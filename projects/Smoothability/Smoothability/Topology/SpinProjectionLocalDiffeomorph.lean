/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.Differential
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-! # The actual compact real Spin projection is locally diffeomorphic

The derivative is the established exterior-bivector equivalence. The inverse
function theorem supplies a local diffeomorphism at the identity, and actual
translations give the same conclusion everywhere. Continuous local lifts of
smooth projected maps are consequently smooth in the canonical range model.
-/

public section
noncomputable section
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace Smoothability
open TauCeti TauCeti.CliffordAlgebra CliffordAlgebra

attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "SpinRange(" n ")" =>
  MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm n 0))
local notation "SORange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ)))
local notation "SpinModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, CliffordAlgebra (realCliffordForm n 0))) (SpinRange(n)))
local notation "SOModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (SORange(n)))

/-- The original compact real Spin projection has bijective coordinate differential. -/
theorem spinProjection_coordinateLieHom_bijective (n : ℕ) :
    Function.Bijective (realCliffordSpinToSpecialOrthogonalCoordinateLieHom n) := by
  let := bivectorLieRing (QuadraticMap.weightedSumSquares ℝ (1 : Fin n → ℝ))
  let := bivectorLieAlgebra (QuadraticMap.weightedSumSquares ℝ (1 : Fin n → ℝ))
  let e := bivectorExteriorEquivQuadraticLieSubalgebra (realCliffordForm n 0)
  have h : Function.Bijective
      (realCliffordSpinToSpecialOrthogonalCoordinateLieHom n ∘ e) := by
    have heq : realCliffordSpinToSpecialOrthogonalCoordinateLieHom n ∘ e =
        bivectorEquivSo n ℝ := by
      funext z
      exact realCliffordSpinToSpecialOrthogonalCoordinateLieHom_eq_bivectorEquivSo n z
    rw [heq]
    exact (bivectorEquivSo n ℝ).toLinearEquiv.bijective
  exact (Function.Bijective.of_comp_iff _ e.bijective).mp h

private theorem spinProjection_rangeLieMap_bijective (n : ℕ) :
    Function.Bijective (realCliffordSpinToSpecialOrthogonalRangeLieMap n) := by
  let e := realCliffordSpinLieEquivQuadratic n
  let f := realCliffordSpecialOrthogonalLieEquivSo n
  let L := realCliffordSpinToSpecialOrthogonalRangeLieMap n
  have he : Function.Bijective (fun x => e.symm x) := by
    simpa only [LieEquiv.coe_toLieHom] using e.symm.bijective
  have hf : Function.Bijective (fun x => f x) := by
    simpa only [LieEquiv.coe_toLieHom] using f.bijective
  have h := spinProjection_coordinateLieHom_bijective n
  have heq : (realCliffordSpinToSpecialOrthogonalCoordinateLieHom n : _ → _) =
      f ∘ L ∘ e.symm := by
    funext x
    exact realCliffordSpinToSpecialOrthogonalCoordinateLieHom_apply n x
  rw [heq] at h
  have h' : Function.Bijective ((f : _ → _) ∘ L) :=
    (Function.Bijective.of_comp_iff ((f : _ → _) ∘ L) he).mp h
  have h'' : Function.Bijective L :=
    (Function.Bijective.of_comp_iff' hf (L : _ → _)).mp h'
  exact h''

/-- The same bijectivity holds for the actual Lie map before coordinate identification. -/
theorem spinProjection_lieMap_bijective (n : ℕ) :
    Function.Bijective (lieMap (realCliffordSpinToSpecialOrthogonalSmoothRange n)) := by
  have h := congrArg DFunLike.coe
    (realCliffordSpinToSpecialOrthogonalRangeLieMap_eq_lieMap n)
  exact Eq.mp (congrArg Function.Bijective h) (spinProjection_rangeLieMap_bijective n)

/-- The actual Spin projection is locally diffeomorphic at the identity. -/
theorem spinProjection_isLocalDiffeomorphAt_one (n : ℕ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, SpinModel(n)) 𝓘(ℝ, SOModel(n)) ∞
      (realCliffordSpinToSpecialOrthogonalSmoothRange n) 1 :=
  (realCliffordSpinToSpecialOrthogonalSmoothRange n).isLocalDiffeomorphAt_of_lieMap_bijective
    (spinProjection_lieMap_bijective n)

private def leftTranslationDiffeomorph
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
    {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (a : G) : Diffeomorph I I G G ∞ where
  toEquiv := Equiv.mulLeft a
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

private theorem monoidHom_isLocalDiffeomorph_of_at_one
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : Type} [TopologicalSpace H] {K : Type} [TopologicalSpace K]
    {I : ModelWithCorners ℝ V H} {J : ModelWithCorners ℝ W K}
    {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {G' : Type} [TopologicalSpace G'] [ChartedSpace K G'] [Group G'] [LieGroup J ∞ G']
    (φ : ContMDiffMonoidMorphism I J ∞ G G')
    (h : IsLocalDiffeomorphAt I J ∞ φ 1) : IsLocalDiffeomorph I J ∞ φ := by
  intro a
  let A := leftTranslationDiffeomorph I a
  let B := leftTranslationDiffeomorph J (φ a)
  have h0 : IsLocalDiffeomorphAt I J ∞ φ (A.symm a) := by
    change IsLocalDiffeomorphAt I J ∞ φ (a⁻¹ * a)
    rw [inv_mul_cancel]
    exact h
  have hA := IsLocalDiffeomorphAt.comp (K := J) (P := G')
    (A.symm.isLocalDiffeomorph a) h0
  have hB := IsLocalDiffeomorphAt.comp (K := J) (P := G') hA
    (B.isLocalDiffeomorph (φ (A.symm a)))
  have heq : (B : G' → G') ∘ ((φ : G → G') ∘ A.symm) = φ := by
    funext x
    change φ a * φ (a⁻¹ * x) = φ x
    rw [map_mul, map_inv, mul_inv_cancel_left]
  rw [heq] at hB
  exact hB

/-- The actual compact Spin projection is a local diffeomorphism at every point. -/
theorem spinProjection_isLocalDiffeomorph (n : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, SpinModel(n)) 𝓘(ℝ, SOModel(n)) ∞
      (realCliffordSpinToSpecialOrthogonalSmoothRange n) :=
  monoidHom_isLocalDiffeomorph_of_at_one _ (spinProjection_isLocalDiffeomorphAt_one n)

/-- A continuous lift with smooth actual projection is smooth in the canonical Spin model. -/
theorem contMDiffOn_spinLift (n : ℕ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {U : Set M} {f : M → SpinRange(n)} (hf : ContinuousOn f U)
    (hp : ContMDiffOn I 𝓘(ℝ, SOModel(n)) ∞
      (realCliffordSpinToSpecialOrthogonalSmoothRange n ∘ f) U) :
    ContMDiffOn I 𝓘(ℝ, SpinModel(n)) ∞ f U :=
  hp.of_comp_isLocalDiffeomorph (spinProjection_isLocalDiffeomorph n) hf

/-- The canonical smooth range projection is exactly the original positive double cover. -/
theorem spinProjection_originalDoubleCover (n : ℕ) [NeZero n]
    (a : spinGroup (realCliffordForm n 0)) :
    realCliffordSpinToSpecialOrthogonalSmoothRange n
        (realCliffordSpinContinuousMulEquivUnitsRange n a) =
      (QuadraticMap.specialOrthogonalToGeneralLinear
        (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ))).rangeRestrict
          ((_root_.CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom a) := by
  rw [realCliffordSpinToSpecialOrthogonalSmoothRange_apply,
    realCliffordSpinContinuousMulEquivUnitsRange_apply,
    realCliffordSpinToSpecialOrthogonalRange_apply_toUnits,
    _root_.CliffordAlgebra.realCliffordSpinDoubleCoverZero_rightHom]
  rfl

/-- Smoothness of the actual projected transitions makes their original continuous Spin lifts
smooth after the fixed canonical carrier identification. No smoothness of an arbitrary stored
frame family is assumed or inferred. -/
theorem contMDiffOn_originalSpinLift (n : ℕ) [NeZero n]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {U : Set M} {f : M → spinGroup (realCliffordForm n 0)} (hf : ContinuousOn f U)
    (hp : ContMDiffOn I 𝓘(ℝ, SOModel(n)) ∞
      (fun x => (QuadraticMap.specialOrthogonalToGeneralLinear
        (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ))).rangeRestrict
          ((_root_.CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (f x))) U) :
    ContMDiffOn I 𝓘(ℝ, SpinModel(n)) ∞
      (fun x => realCliffordSpinContinuousMulEquivUnitsRange n (f x)) U := by
  apply contMDiffOn_spinLift n
    ((realCliffordSpinContinuousMulEquivUnitsRange n).continuous.comp_continuousOn hf)
  apply hp.congr
  intro x _
  exact spinProjection_originalDoubleCover n (f x)

end Smoothability
