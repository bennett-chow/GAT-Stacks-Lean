/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted transport of the proper markings to the given atlas.
-/
import AtlasMetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointsource

/-! # The completion and contraction in the given atlas

Extend the inverse change of coordinates to the completion before
using the identification with the original source. The map on the
completion is fixed by the labels of the regular points.
-/

noncomputable section
open Set UniformSpace Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
open private actual_contraction from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointsource

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z]
    [ChartedSpace F V] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ Z]
    [T2Space V] [T2Space Z] [ConnectedSpace V] [ConnectedSpace Z]
    {Y N : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace N] [T2Space N]

local notation "II" => 𝓘(ℝ, F)

/-- Each proper completion has the prescribed source labels and a unique
continuous contraction with connected fibers. -/
theorem given_source {T : ℝ} (b : V ≃ₘ⟮II, II⟯ Z)
    (gZ : ℝ → SmoothRiemannianMetric II Z) {p : V → Y} {lab : Z → Y} {π : Y → N}
    (hb : ∀ z, p (b.symm z) = lab z) (hπ : nativeDiscPointConnectedMap π)
    (hv : nativeDiscPointSource (fun s => Diffeomorph.pullbackMetricCross (gZ s) b) T p π) :
    nativeDiscPointSource gZ T lab π := by
  intro s hs
  let h := Diffeomorph.pullbackMetricCross (gZ s) b
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
  let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace V := h.toPseudoMetricSpace
  let : PseudoMetricSpace Z := (gZ s).toPseudoMetricSpace
  obtain ⟨c, hc, _⟩ := (atlas_completion b (gZ s)).2.1
  obtain ⟨a, ha, _⟩ := hv s hs
  let e := c.symm.toHomeomorph.trans a
  have he (x : Z) : e x = lab x := by
    have hh : c (b.symm x : Completion V) = (x : Completion Z) := by
      rw [hc, b.apply_symm_apply]
    change a (c.symm (x : Completion Z)) = lab x
    rw [← hh, c.symm_apply_apply, ha, hb]
  exact ⟨e, he, actual_contraction lab π hπ e he⟩

end MMPCheck
end
