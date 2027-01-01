/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the proper completion maps.
-/
import PrescribedHeat

/-! # The topology induced by the proper completion -/

noncomputable section
open Set UniformSpace Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ∞ Z]
    [T2Space Z] [ConnectedSpace Z]
    {Y N : Type} [TopologicalSpace Y] [TopologicalSpace N]

local notation "II" => 𝓘(ℝ, F)

/-- A proper completion identifies the original regular locus with
its ordinary subspace of the variety. -/
theorem source_embedding {T : ℝ} (hT : 0 < T) {g : ℝ → SmoothRiemannianMetric II Z}
    {p : Z → Y} {πC : Y → N} (h : nativeDiscPointSource g T p πC) :
    Topology.IsEmbedding p := by
  obtain ⟨s, hs⟩ := exists_between hT
  let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace Z := (g s).toPseudoMetricSpace
  obtain ⟨e, he, _⟩ := h s hs
  have heq : p = e ∘ (fun x : Z => (x : Completion Z)) :=
    funext fun x => (he x).symm
  rw [heq]
  exact e.isEmbedding.comp (Completion.isUniformEmbedding_coe Z).isEmbedding

end MMPCheck
end
