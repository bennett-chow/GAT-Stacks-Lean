/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Actual intrinsic Lipschitz extensions of functions on realized source domains. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- Pull a real Lipschitz function back through an actual isometric realization
of any source subset and extend it to the entire manifold with the same constant.
No regularity, nonemptiness or compactness of the subset is assumed. -/
theorem exists_intrinsic_lipschitz_extension_of_realization
    (g : SmoothRiemannianMetric I M) {S : Set M}
    {Z : Type*} [PseudoMetricSpace Z] (e : S → Z)
    (he : ∀ x y : S, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M))
    {F : Z → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) :
    ∃ f : M → ℝ,
      (∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) ∧
      ∀ x : S, f x = F (e x) := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : RegularSpace M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let F₀ : M → ℝ := Function.extend Subtype.val (fun x : S => F (e x)) (fun _ => 0)
  have hF₀ (x : S) : F₀ x = F (e x) := Subtype.val_injective.extend_apply _ _ x
  have hlocal : LipschitzOnWith L F₀ S := by
    intro x hx y hy
    have hh := hF (e ⟨x, hx⟩) (e ⟨y, hy⟩)
    rw [he] at hh
    change edist (F₀ x) (F₀ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y
    simpa only [← hF₀ ⟨x, hx⟩, ← hF₀ ⟨y, hy⟩] using hh
  obtain ⟨f, hf, heq⟩ := hlocal.extend_real
  exact ⟨f, hf, fun x => (heq x.property).symm.trans (hF₀ x)⟩
end DifferentialGeometry
