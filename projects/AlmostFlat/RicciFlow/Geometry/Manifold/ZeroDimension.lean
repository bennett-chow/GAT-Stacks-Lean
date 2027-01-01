/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The connected zero-dimensional manifold case

The actual model has one point, hence its charts make the manifold discrete.
Connectedness gives the point classification and a genuine smooth equivalence.
No metric, curvature, or positive-dimensional estimate is needed.
-/

noncomputable section
open scoped Manifold ContDiff
namespace Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

include I in
/-- A preconnected manifold with a zero-dimensional model has at most one point. -/
theorem subsingleton_of_finrank_eq_zero [PreconnectedSpace M]
    (hdim : Module.finrank ℝ E = 0) : Subsingleton M := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hdim
  let : Subsingleton H := I.injective.subsingleton
  let : DiscreteTopology M := ChartedSpace.discreteTopology H M
  exact subsingleton_of_preconnected_totallyDisconnected

/-- A connected zero-dimensional manifold is smoothly equivalent to its
actual zero-dimensional vector model. This includes an actual inverse map. -/
theorem nonempty_diffeomorph_model_of_finrank_eq_zero [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 0) : Nonempty (M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E) := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hdim
  let : Subsingleton M := subsingleton_of_finrank_eq_zero I M hdim
  let m : M := Classical.choice (inferInstance : Nonempty M)
  exact ⟨{
    toEquiv := { toFun := fun _ => 0
                 invFun := fun _ => m
                 left_inv := fun _ => Subsingleton.elim _ _
                 right_inv := fun _ => Subsingleton.elim _ _ }
    contMDiff_toFun := contMDiff_const
    contMDiff_invFun := contMDiff_const }⟩

end Manifold
