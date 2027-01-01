/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Local intrinsic Lipschitz control bounds the actual gradient energy. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- A Lipschitz bound on any neighborhood controls the actual gradient energy
at its center. No global Lipschitz bound or differentiability assumption is
needed; locality of the canonical derivative and a real Lipschitz extension
reduce the assertion to the intrinsic gradient bound. -/
theorem normGradSqFun_le_of_local_intrinsic_lipschitz
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0} {x : M} {S : Set M}
    (hS : S ∈ 𝓝 x)
    (hu : ∀ y ∈ S, ∀ z ∈ S,
      edist (u y) (u z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g y z) :
    normGradSqFun g u x ≤ (L : ℝ) ^ 2 := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : RegularSpace M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hlip : LipschitzOnWith L u S := hu
  obtain ⟨v, hv, heq⟩ := hlip.extend_real
  have he : u =ᶠ[𝓝 x] v := Filter.eventually_of_mem hS fun _ hy => heq hy
  have hgrad : gradFun g u x = gradFun g v x := by
    simp only [gradFun_def]
    rw [he.mfderiv_eq]
    rfl
  have hb := grad_norm_le_lip_all g hv (x := x)
  change Real.sqrt (normGradSqFun g v x) ≤ L at hb
  have heqE : normGradSqFun g u x = normGradSqFun g v x := by
    simp only [normGradSqFun_def, hgrad]
  rw [heqE]
  nlinarith [Real.sq_sqrt (normGradSqFun_nonneg g v x),
    Real.sqrt_nonneg (normGradSqFun g v x), L.coe_nonneg]
end DifferentialGeometry
