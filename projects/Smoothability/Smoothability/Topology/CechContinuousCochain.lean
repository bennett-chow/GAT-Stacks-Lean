/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-! # Continuous Čech cochains of a family of subspaces

These are the usual tuple-indexed Čech cochains, with continuous coefficient functions on every
finite intersection. The differential is the alternating sum of restrictions, implemented by
Mathlib's alternating coface complex. No assumption that intersections are connected or
contractible is made. Openness and covering hypotheses enter the subsequent comparison with
singular cohomology, not this cochain construction.
-/

public section
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial

namespace Smoothability
variable {X ι R A : Type*} [TopologicalSpace X]
  [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]
  (U : ι → Set X)

/-- The subspace on which every member of the indicated tuple is defined. -/
@[expose] def cechOverlap {n : ℕ} (a : Fin (n + 1) → ι) : Set X :=
  {x | ∀ i, x ∈ U (a i)}

/-- Continuous degree-`n` cochains on all ordered intersections of a family of subspaces. -/
abbrev CechContinuousCochain (A : Type*) [TopologicalSpace A] (n : ℕ) :=
  ∀ a : Fin (n + 1) → ι, C(cechOverlap U a, A)

/-- Forgetting tuple positions includes the original intersection into the smaller one. -/
@[expose] def cechOverlapMap {n m : ℕ} (θ : Fin (n + 1) → Fin (m + 1))
    (a : Fin (m + 1) → ι) : C(cechOverlap U a, cechOverlap U (a ∘ θ)) :=
  ⟨fun x => ⟨x.1, fun i => x.2 (θ i)⟩, continuous_subtype_val.subtype_mk _⟩

/-- Reindex continuous cochains with any topological target, including nonabelian groups. -/
@[expose] def cechContinuousPullback {Y : Type*} [TopologicalSpace Y] {n m : ℕ}
    (θ : Fin (n + 1) → Fin (m + 1)) (c : CechContinuousCochain U Y n) :
    CechContinuousCochain U Y m :=
  fun a => ⟨fun x => c (a ∘ θ) (cechOverlapMap U θ a x),
    (c (a ∘ θ)).continuous.comp (cechOverlapMap U θ a).continuous⟩

/-- Pull back a cochain along a map of tuple positions, restricting its coefficient function. -/
@[expose] def cechContinuousCochainMap {n m : ℕ}
    (θ : Fin (n + 1) → Fin (m + 1)) :
    CechContinuousCochain U A n →ₗ[R] CechContinuousCochain U A m where
  toFun := cechContinuousPullback U θ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reindexing by the identity leaves every continuous cochain unchanged. -/
theorem cechContinuousCochainMap_id (n : ℕ) :
    cechContinuousCochainMap (R := R) (A := A) U (id : Fin (n + 1) → _) = LinearMap.id := by
  rfl

/-- Reindexing and restriction compose in the same order as the tuple maps. -/
theorem cechContinuousCochainMap_comp {n m k : ℕ}
    (θ : Fin (n + 1) → Fin (m + 1)) (φ : Fin (m + 1) → Fin (k + 1)) :
    (cechContinuousCochainMap (R := R) (A := A) U φ).comp
      (cechContinuousCochainMap U θ) = cechContinuousCochainMap U (φ ∘ θ) := by
  rfl

/-- The cosimplicial module of continuous functions on the original cover intersections. -/
@[expose] def cechContinuousCosimplicial : CosimplicialObject (ModuleCat R) where
  obj n := ModuleCat.of R (CechContinuousCochain U A n.len)
  map f := ModuleCat.ofHom (cechContinuousCochainMap U f.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The ordinary continuous Čech cochain complex, with the alternating restriction differential. -/
@[expose] def cechContinuousComplex : CochainComplex (ModuleCat R) ℕ :=
  AlternatingCofaceMapComplex.obj (cechContinuousCosimplicial (R := R) (A := A) U)

/-- The actual complex differential as a linear map between its explicit cochain modules. -/
@[expose] def cechContinuousDifferential (n : ℕ) :
    CechContinuousCochain U A n →ₗ[R] CechContinuousCochain U A (n + 1) :=
  ((cechContinuousComplex (R := R) (A := A) U).d n (n + 1)).hom

/-- The actual degree term of the complex consists of continuous functions on intersections. -/
theorem cechContinuousComplex_X (n : ℕ) :
    (cechContinuousComplex (R := R) (A := A) U).X n =
      ModuleCat.of R (CechContinuousCochain U A n) := rfl

/-- The Čech differential evaluated on an actual intersection is the alternating restriction sum. -/
theorem cechContinuousComplex_d_apply (n : ℕ) (c : CechContinuousCochain U A n)
    (a : Fin (n + 2) → ι) (x : cechOverlap U a) :
    (cechContinuousComplex (R := R) (A := A) U).d n (n + 1) c a x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        c (a ∘ i.succAbove) ⟨x.1, fun j => x.2 (i.succAbove j)⟩ := by
  have hd : (cechContinuousComplex (R := R) (A := A) U).d n (n + 1) =
      AlternatingCofaceMapComplex.objD
        (cechContinuousCosimplicial (R := R) (A := A) U) n :=
    CochainComplex.of_d (fun k => ModuleCat.of R (CechContinuousCochain U A k))
      (AlternatingCofaceMapComplex.objD
        (cechContinuousCosimplicial (R := R) (A := A) U)) n
  rw [hd]
  change ((∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    (cechContinuousCosimplicial (R := R) (A := A) U).δ i).hom c) a x = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  change ((∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    cechContinuousCochainMap (R := R) (A := A) U i.succAbove) c) a x = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
  rfl

/-- The explicit differential is the alternating sum of the actual restriction operators. -/
theorem cechContinuousDifferential_eq_sum (n : ℕ) (c : CechContinuousCochain U A n) :
    cechContinuousDifferential (R := R) U n c =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cechContinuousPullback U i.succAbove c := by
  funext a
  apply ContinuousMap.ext
  intro x
  change (cechContinuousComplex (R := R) (A := A) U).d n (n + 1) c a x = _
  rw [cechContinuousComplex_d_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
  rfl

end Smoothability
