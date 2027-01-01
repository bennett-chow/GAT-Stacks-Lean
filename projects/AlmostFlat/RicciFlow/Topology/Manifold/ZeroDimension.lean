/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Zero-dimensional manifolds are discrete

A zero-dimensional real model is a singleton, hence so is the model with
corners. Actual charts therefore make the original manifold topology discrete.
A preconnected such manifold has at most one point.
-/

noncomputable section
namespace ChartedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

include I in
/-- The original topology of a manifold with zero-dimensional model is discrete. -/
theorem discreteTopology_of_finrank_eq_zero (hdim : Module.finrank ℝ E = 0) :
    DiscreteTopology M := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hdim
  let : Subsingleton H := ⟨fun x y => I.injective (Subsingleton.elim (I x) (I y))⟩
  exact ChartedSpace.discreteTopology H M

include I in
/-- A preconnected zero-dimensional manifold has at most one point. -/
theorem subsingleton_of_finrank_eq_zero [PreconnectedSpace M]
    (hdim : Module.finrank ℝ E = 0) : Subsingleton M := by
  let := discreteTopology_of_finrank_eq_zero I M hdim
  exact subsingleton_of_preconnected_totallyDisconnected

end ChartedSpace
