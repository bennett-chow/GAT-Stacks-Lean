import Continuation.KirbySiebenmannCosetKan.Endpoints
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-! The native simplicial interval exponential and its families over arbitrary parameters. -/
noncomputable section
open CategoryTheory MonoidalCategory SSet
open scoped Simplicial
namespace Smoothability.SimplicialPathFiber
universe u

/-- The native simplicial exponential of paths in B. -/
abbrev paths (B : SSet.{u}) := (ihom Δ[1]).obj B

/-- Regard a map into the native interval exponential as a parameterized path. -/
def pathFamily {A B : SSet.{u}} (c : A ⟶ paths B) : A ⊗ Δ[1] ⟶ B :=
  (β_ Δ[1] A).inv ≫ MonoidalClosed.uncurry c

/-- Regard a parameterized path as a map into the native interval exponential. -/
def pathMap {A B : SSet.{u}} (h : A ⊗ Δ[1] ⟶ B) : A ⟶ paths B :=
  MonoidalClosed.curry ((β_ Δ[1] A).hom ≫ h)

theorem pathFamily_map {A B : SSet.{u}} (h : A ⊗ Δ[1] ⟶ B) : pathFamily (pathMap h) = h := by
  simp [pathFamily, pathMap]

theorem pathMap_family {A B : SSet.{u}} (c : A ⟶ paths B) : pathMap (pathFamily c) = c := by
  simp [pathFamily, pathMap]

theorem pathFamily_pre {A C B : SSet.{u}} (f : C ⟶ A) (c : A ⟶ paths B) :
    pathFamily (f ≫ c) = f ▷ Δ[1] ≫ pathFamily c := by
  unfold pathFamily
  rw [MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Read the initial endpoint of a native simplicial path. -/
def pathStart (B : SSet.{u}) : paths B ⟶ B := ι₀ ≫ pathFamily (𝟙 (paths B))

/-- Read the final endpoint of a native simplicial path. -/
def pathEnd (B : SSet.{u}) : paths B ⟶ B := ι₁ ≫ pathFamily (𝟙 (paths B))

theorem start_pathFamily {A B : SSet.{u}} (c : A ⟶ paths B) :
    ι₀ ≫ pathFamily c = c ≫ pathStart B := by
  unfold pathStart
  rw [← Category.assoc, ← ι₀_comp, Category.assoc, ← pathFamily_pre, Category.comp_id]

theorem end_pathFamily {A B : SSet.{u}} (c : A ⟶ paths B) : ι₁ ≫ pathFamily c = c ≫ pathEnd B := by
  unfold pathEnd
  rw [← Category.assoc, ← ι₁_comp, Category.assoc, ← pathFamily_pre, Category.comp_id]

end Smoothability.SimplicialPathFiber
