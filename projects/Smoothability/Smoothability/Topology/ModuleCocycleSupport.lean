/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomology
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
public import TauCeti.AlgebraicTopology.Cohomology.Cup

/-! # Relative representatives of actual singular cocycles -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial
open scoped ContinuousMap

namespace Smoothability

variable (k : Type) [CommRing k] {X : Type} [TopologicalSpace X]

/-- An actual cohomology class restricting to zero has a cocycle representative that
vanishes on every chain in that subspace. -/
theorem singularModuleCocycle_vanishing_on (n : ℕ) (A : Set X)
    (a : singularModuleCohomology k n X)
    (ha : singularModuleCohomologyMap k n (ContinuousMap.subtypeVal A) a = 0) :
    ∃ φ : ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).cycles n,
      ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
        (ModuleCat.of k k)).homologyπ n φ = a ∧
      (TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.ofHom (ContinuousMap.subtypeVal A))).f n
          (((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
            (ModuleCat.of k k)).iCycles n φ) = 0 := by
  let P := TopPair.ofSubset (X := TopCat.of X) A
  let R := ModuleCat.of k k
  let F := (P.singularCochainComplexShortComplex R k R).f
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (P.singularCohomology_exact_space R k R n) a ha
  obtain ⟨β, rfl⟩ := (P.singularCochainComplex R k R).moduleCat_homologyπ_surjective n b
  refine ⟨HomologicalComplex.cyclesMap F n β, ?_, ?_⟩
  · have h := congrArg (fun f => f β) (HomologicalComplex.homologyπ_naturality F n)
    simp only [ModuleCat.comp_apply] at h
    exact h.symm.trans hb
  · have hz := congrArg (fun f : P.singularCochainComplex R k R ⟶
        P.snd.singularCochainComplex R k R => f.f n
          ((P.singularCochainComplex R k R).iCycles n β))
        (P.singularCochainComplexShortComplex R k R).zero
    have hi := congrArg (fun f => f β) (HomologicalComplex.cyclesMap_i F n)
    simp only [ModuleCat.comp_apply] at hi
    change (P.singularCochainComplexShortComplex R k R).g.f n
      ((P.fst.singularCochainComplex R k R).iCycles n
        (HomologicalComplex.cyclesMap F n β)) = 0
    rw [hi]
    exact hz

/-- If a cochain vanishes on a subspace, it vanishes on every simplex whose image
is contained in that subspace. -/
theorem singularCochain_simplex_eq_zero_of_restriction (n : ℕ) (A : Set X)
    (φ : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).X n ⟶
      ModuleCat.of k k)
    (hφ : (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))) (ModuleCat.of k k)).f n ≫
        φ = 0)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hσ : Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) ⊆ A) :
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ φ = 0 := by
  let τ : (TopCat.toSSet.obj (TopCat.of A)) _⦋n⦌ :=
    (TopCat.of A).toSSetObjEquiv (op ⦋n⦌) |>.symm
      ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) t, hσ ⟨t, rfl⟩⟩,
        Continuous.subtype_mk (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ).continuous) _⟩
  have he : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app
      (op ⦋n⦌) τ = σ := by
    apply ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
    ext t
    rfl
  rw [← he, ← SSet.ι_chainComplexMap_f_assoc, hφ, comp_zero]

/-- Faces of a simplex contained in a subset remain in that subset. -/
theorem singularSimplex_face_range_subset {m n : ℕ} (A : Set X)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hσ : Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) ⊆ A)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋m⦌)
      ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ)) ⊆ A := by
  rintro _ ⟨t, rfl⟩
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  exact hσ ⟨_, rfl⟩

/-- A cochain map sending a cocycle itself to zero sends its class to zero. -/
theorem cohomologyMap_class_eq_zero_of_cochain_eq_zero
    {C D : CochainComplex (ModuleCat.{0} k) ℕ} (f : C ⟶ D) (n : ℕ) (φ : C.cycles n)
    (hφ : f.f n (C.iCycles n φ) = 0) :
    HomologicalComplex.homologyMap f n (C.homologyπ n φ) = 0 := by
  have hc : HomologicalComplex.cyclesMap f n φ = 0 := by
    apply D.moduleCat_iCycles_injective n
    have h := congrArg (fun g => g φ) (HomologicalComplex.cyclesMap_i f n)
    simp only [ModuleCat.comp_apply] at h
    rw [map_zero]
    exact h.trans hφ
  have h := congrArg (fun g => g φ) (HomologicalComplex.homologyπ_naturality f n)
  simp only [ModuleCat.comp_apply, hc, map_zero] at h
  exact h

end Smoothability
