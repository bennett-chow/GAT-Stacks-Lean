/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted passage to paths in the common label space.
-/
import IntrinsicCurves
import RegularOpenLength
import LiftRange

/-! # Short curves on the common open

Transport continuous paths through the inverse of the lift. The identity
of intrinsic distances is needed before the choice of a short path.
-/

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace MMPCheck

variable {E Z X S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z]
    [T2Space Z] [TopologicalSpace S] [MetricSpace X]

/-- The path in the open can be expressed in any system of labels that
maps homeomorphically onto that open. -/
theorem open_short_curves (g : SmoothRiemannianMetric 𝓘(ℝ, E) Z)
    (U : TopologicalSpace.Opens Z) [ConnectedSpace U]
    (he : ∀ x y : U, riemannianEDistOf (g.restrictOpen U) x y =
      riemannianEDistOf g x.val y.val)
    (k : S → Z) (hk : Topology.IsEmbedding k) (hr : range k = (U : Set Z))
    (a : S → X) (ha : ∀ x y, dist (a x) (a y) = (riemannianEDistOf g (k x) (k y)).toReal) :
    Metric.HasShortCurves a := by
  let e : S ≃ₜ U := hk.toHomeomorph.trans (Homeomorph.setCongr hr)
  have hi (x : U) : k (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have h : Metric.HasShortCurves (a ∘ e.symm) := by
    apply intrinsic_curves (g.restrictOpen U)
    intro x y
    rw [Function.comp_apply, Function.comp_apply, ha, hi, hi, he]
  intro x y ε hε
  obtain ⟨T, γ, hT, hl, hc, hp, hx, hy⟩ := h (e x) (e y) ε hε
  refine ⟨T, e.symm ∘ γ, hT, ?_, e.symm.continuous.comp hc, hp, ?_, ?_⟩
  · simpa only [Function.comp_apply, e.symm_apply_apply] using hl
  · rw [Function.comp_apply, hx, e.symm_apply_apply]
  · rw [Function.comp_apply, hy, e.symm_apply_apply]

/-- The map to the terminal completion admits short curves with the
intrinsic terminal length, without any statement about the restart. -/
theorem completion_short_curves [ConnectedSpace Z] (g : SmoothRiemannianMetric 𝓘(ℝ, E) Z) :
    let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
    let : PseudoMetricSpace Z := g.toPseudoMetricSpace
    Metric.HasShortCurves (fun x : Z => (x : UniformSpace.Completion Z)) := by
  let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  let : PseudoMetricSpace Z := g.toPseudoMetricSpace
  apply intrinsic_curves g
  intro x y
  rw [UniformSpace.Completion.dist_eq]
  exact dist_edist _ _

end MMPCheck
end
