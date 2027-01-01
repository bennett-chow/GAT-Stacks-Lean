/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Instances.Shrink
import Mathlib.Logic.Small.Basic
import DifferentialGeometry.Topology.Manifold.Homeomorph.Transport

/-! # A small-universe representative of a sigma-compact manifold -/
noncomputable section
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]

include I

/-- A Hausdorff sigma-compact finite-dimensional manifold has a small underlying type. -/
theorem small_manifold : Small.{0} M := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty M
  exact small_of_injective hf.injective

/-- Universe reduction preserves the actual smooth manifold through a diffeomorphism,
not merely through an unstructured equivalence of its points. -/
theorem exists_small_diffeomorphic_manifold [IsManifold I ∞ M] :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace H N)
      (_ : IsManifold I ∞ N) (_ : T2Space N) (_ : SigmaCompactSpace N),
      Nonempty (N ≃ₘ⟮I, I⟯ M) := by
  let : Small.{0} M := small_manifold I
  let h : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let : ChartedSpace H (Shrink.{0} M) :=
    DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace h
  let : IsManifold I ∞ (Shrink.{0} M) :=
    DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback h
  let : T2Space (Shrink.{0} M) := h.symm.t2Space
  let : SigmaCompactSpace (Shrink.{0} M) := h.isClosedEmbedding.sigmaCompactSpace
  exact ⟨Shrink.{0} M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph h⟩⟩
end RicciFlow.Geometry.Manifold
