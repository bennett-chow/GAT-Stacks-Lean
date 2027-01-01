/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularZeroCochain
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Actual singular zero-cocycles are locally constant on locally path connected spaces -/

public section
noncomputable section
open CategoryTheory Limits
open scoped Simplicial

universe u

namespace Smoothability
variable {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  (X : TopCat.{u})

/-- The actual vertex values of a singular zero-cochain. -/
@[expose] def singularZeroCochainValues
    (c : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X 0 ⟶ ModuleCat.of R A)
    (x : X) : A :=
  TauCeti.cochainValuesEquiv R (ModuleCat.of R A) (TopCat.toSSet.obj X) 0 c
    (TopCat.toSSetObj₀Equiv.symm x)

/-- Reconstructing a singular zero-cochain from its original vertex values gives that cochain. -/
theorem singularZeroCochain_values
    (c : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X 0 ⟶ ModuleCat.of R A) :
    singularZeroCochain X (singularZeroCochainValues X c) = c := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [ι_singularZeroCochain]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (1 : R) • singularZeroCochainValues X c (TopCat.toSSetObj₀Equiv σ) = _
  rw [one_smul, singularZeroCochainValues, Equiv.symm_apply_apply]
  exact TauCeti.cochainValuesEquiv_apply R (ModuleCat.of R A) (TopCat.toSSet.obj X) 0 c σ

/-- A singular zero-cocycle takes equal values at the endpoints of every original edge. -/
theorem singularZeroCochainValues_edge
    (c : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X 0 ⟶ ModuleCat.of R A)
    (hc : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).d 1 0 ≫ c = 0)
    (s : (TopCat.toSSet.obj X) _⦋1⦌) :
    singularZeroCochainValues X c (TauCeti.TopCat.target₁ s) =
      singularZeroCochainValues X c (TauCeti.TopCat.source₁ s) := by
  have h := TauCeti.cochainValuesEquiv_d R (ModuleCat.of R A) (TopCat.toSSet.obj X) 0 c s
  rw [hc, map_zero] at h
  have h0 : (0 : A) =
      TauCeti.cochainValuesEquiv R (ModuleCat.of R A) (TopCat.toSSet.obj X) 0 c
        ((TopCat.toSSet.obj X).δ 0 s) -
      TauCeti.cochainValuesEquiv R (ModuleCat.of R A) (TopCat.toSSet.obj X) 0 c
        ((TopCat.toSSet.obj X).δ 1 s) := by
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using h
  have ht := TauCeti.TopCat.toSSetObj₀Equiv_δ_zero s
  have hs := TauCeti.TopCat.toSSetObj₀Equiv_δ_one s
  have he := sub_eq_zero.mp h0.symm
  rw [singularZeroCochainValues, singularZeroCochainValues, ← ht, ← hs,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact he

/-- A genuine zero-cocycle is constant along every path in the original space. -/
theorem singularZeroCochainValues_path
    (c : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X 0 ⟶ ModuleCat.of R A)
    (hc : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).d 1 0 ≫ c = 0)
    {x y : X} (p : Path x y) : singularZeroCochainValues X c x =
      singularZeroCochainValues X c y := by
  have h := singularZeroCochainValues_edge X c hc (TauCeti.TopCat.simplex₁ p.toContinuousMap)
  rw [TauCeti.TopCat.source₁_simplex₁, TauCeti.TopCat.target₁_simplex₁] at h
  change singularZeroCochainValues X c (p 1) = singularZeroCochainValues X c (p 0) at h
  simpa only [Path.source, Path.target] using h.symm

/-- On a locally path connected space, every actual singular zero-cocycle has locally constant
vertex values. No choice of a replacement topology or cohomology theory is involved. -/
theorem singularZeroCochainValues_isLocallyConstant [LocallyPathConnectedSpace X]
    (c : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X 0 ⟶ ModuleCat.of R A)
    (hc : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).d 1 0 ≫ c = 0) :
    IsLocallyConstant (singularZeroCochainValues X c) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  refine ⟨pathComponent x, IsOpen.pathComponent x, Joined.refl x, ?_⟩
  intro y hy
  exact (singularZeroCochainValues_path X c hc hy.somePath).symm

end Smoothability
