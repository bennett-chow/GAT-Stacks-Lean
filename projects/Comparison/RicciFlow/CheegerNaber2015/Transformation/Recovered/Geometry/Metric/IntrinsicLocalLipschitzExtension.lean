/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Intrinsic extension preserves original gradients throughout an open domain. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- Intrinsic Lipschitz data on an open domain have a global real Lipschitz
extension with the same constant and the same actual gradient on that domain.
Neither completeness, compact support, nor differentiability of the data is assumed. -/
theorem exists_intrinsic_lipschitz_extension_eq_grad_on
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} {L : ℝ≥0}
    (hU : IsOpen U)
    (hf : ∀ x ∈ U, ∀ y ∈ U,
      edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    ∃ F : M → ℝ,
      (∀ x y, edist (F x) (F y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) ∧
      EqOn f F U ∧ ∀ x ∈ U, gradFun g f x = gradFun g F x := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : RegularSpace M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  obtain ⟨F, hF, heq⟩ := (show LipschitzOnWith L f U from hf).extend_real
  refine ⟨F, hF, heq, fun x hx => ?_⟩
  have he : f =ᶠ[𝓝 x] F := Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy => heq hy
  simp only [gradFun_def]
  rw [he.mfderiv_eq]
  rfl

end DifferentialGeometry
