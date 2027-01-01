/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the terminal heat rows.
-/
import PrescribedHeat

/-! # Density of the regular source labels on the target -/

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

/-- At one interior time the continuous marking of the completion has
nonempty fibers. Its restriction to the regular locus has dense range. -/
theorem source_dense {T : ℝ} (hT : 0 < T) {g : ℝ → SmoothRiemannianMetric II Z}
    {p : Z → Y} {πC : Y → N} (h : nativeDiscPointSource g T p πC) :
    DenseRange (πC ∘ p) := by
  obtain ⟨s, hs⟩ := exists_between hT
  let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace Z := (g s).toPseudoMetricSpace
  obtain ⟨e, he, _, hc, _⟩ := h s hs
  have onto : Function.Surjective (πC ∘ e) := fun y => (hc.2 y).1
  have heq : πC ∘ p = (πC ∘ e) ∘ (fun x : Z => (x : Completion Z)) :=
    funext fun x => congrArg πC (he x).symm
  rw [heq]
  exact onto.denseRange.comp Completion.denseRange_coe hc.1

end MMPCheck
end
