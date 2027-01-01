/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Isolated points of manifolds modelled on `ℝⁿ`

- `RicciFlow.Geometry.subsingleton_euclideanSpace_of_eq_zero`: `ℝ⁰` is a point.
- `RicciFlow.Geometry.isOpen_singleton_of_eq_zero`: in a manifold modelled on `ℝ⁰` every point
  is isolated.
- `RicciFlow.Geometry.not_isOpen_singleton_of_ne_zero`: in a manifold modelled on `ℝⁿ`, `n ≥ 1`,
  no point is isolated.

Moved without change of name or statement from `RicciFlow.Bamler.Spacetime.SliceTransition`,
which imports this module.
-/

open Set Filter Topology Manifold

noncomputable section

namespace RicciFlow.Geometry

section Isolated

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

/-- `ℝ⁰` is a point. -/
theorem subsingleton_euclideanSpace_of_eq_zero (hn : n = 0) :
    Subsingleton (EuclideanSpace ℝ (Fin n)) :=
  Module.finrank_zero_iff.1 (by rw [finrank_euclideanSpace_fin, hn])

/-- In a manifold modelled on `ℝ⁰` every point is isolated. -/
theorem isOpen_singleton_of_eq_zero (hn : n = 0) (x : X) : IsOpen ({x} : Set X) := by
  have := subsingleton_euclideanSpace_of_eq_zero hn
  convert (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source using 1
  ext y
  refine ⟨fun hy => by rw [mem_singleton_iff.1 hy]; exact mem_chart_source _ x, fun hy => ?_⟩
  exact (chartAt (EuclideanSpace ℝ (Fin n)) x).injOn hy (mem_chart_source _ x)
    (Subsingleton.elim _ _)

/-- In a manifold modelled on `ℝⁿ`, `n ≥ 1`, no point is isolated. -/
theorem not_isOpen_singleton_of_ne_zero (hn : n ≠ 0) (x : X) : ¬IsOpen ({x} : Set X) := by
  intro hx
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have himg := e.isOpen_image_of_subset_source hx (singleton_subset_iff.2 (mem_chart_source _ x))
  rw [image_singleton] at himg
  exact not_isOpen_singleton (e x) himg

end Isolated

end RicciFlow.Geometry
